import YesMetaZFC.SetTheory.Ideal.Nonstationary
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.CollectionChoice
import YesMetaZFC.SetTheory.Pmax.Closure.ClubMeasure
import YesMetaZFC.SetTheory.Pmax.Closure.CountableBound

/-! # 正规有界理想的实际 Ulam 调度 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal
universe u
variable {M : Structure.{u}}

section Rows
variable (K : M.Models KP)
local_alias "I" => kp_pair_l K

/-- 由 Hartogs 判据和原统一化收集各初段的实际计数图。 -/
theorem co_ulam_injections_l {ω Ω : M.Domain} (hΩ : M.IsHartogsNumber I Ω ω)
    (uniform : Sc_uniform_schema_d M Ω) :
    ∃ B E, Fn0_d Ω B E ∧ ∀ β f, Rd_entry_d β f E → M.IsSetInjectionFromTo I f β ω := by
  let φ : BinarySchema 1 := {code := closedₛ co_inj0_m (.bound 1) (.bound 2) .newest}
  let ρ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  have sat β f : φ.denote ρ β f ↔ M.IsSetInjectionFromTo I f β ω := by
    apply (BinarySchema.read_open _ _ ρ β f).trans
    exact (co_inj0_sat_l K.1 ..).trans (co_inj0_iff_l K)
  obtain_dep ⟨E,B,ef,read⟩ := uniform φ ρ Ω (fun _ h => h) (fun β bΩ => by
    obtain_dep ⟨f,ff⟩ := (hΩ.2 β (hΩ.1.mem bΩ)).mp bΩ
    exact ⟨f,(sat β f).mpr ff⟩)
  exact ⟨B,E,ef,fun β f edge => (sat β f).mp (read β f edge)⟩

private set_predicate Co_cell_entry_d / co_cell_entry_m (B E α β n) in M :=
  ⟪∃ f ∈ B, rd_entry0_sat_l(β,f,E) ∧ rd_entry0_sat_l(α,n,f)⟫

private theorem co_cell_entry_delta_l {n} (B E a b k : Term n) :
    (co_cell_entry_m B E a b k).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))

private set_predicate Co_cell_d / co_cell_m (Ω J B E α n S) in M :=
  ⟪Id_pos_d(Ω,J,S) ∧ ∀ β ∈ S, α ∈ β ∧ Co_cell_entry_d(B,E,α,β,n)⟫

include K in
private theorem co_tail_pos_l {Ω J a : M.Domain} (lim : M.IsLimitOrdinal Ω)
    (ideal : Id_ideal_d Ω J) (bounded : Id_bounded_d Ω J) (aΩ : M.mem a Ω) :
    ∃ T, Id_pos_d Ω J T ∧ ∀ β, M.mem β T ↔ M.mem β Ω ∧ M.mem a β := by
  obtain_dep ⟨T,club,read⟩ := oc_tail_club_l K lim aΩ
  refine ⟨T,⟨club.1.1,fun tJ => ?_⟩,read⟩
  obtain_dep ⟨s,sΩ,as⟩ := lim.2.2 a aΩ
  obtain_dep ⟨U,uJ,un⟩ := ideal.1.2.2.2 T s tJ (bounded s sΩ)
  apply ideal.2 (ideal.1.2.2.1 U Ω uJ _)
  intro b bΩ
  apply (un b).mpr
  rcases lim.1.wellOrder.linear.compare a aΩ b bΩ with eq | ab | ba
  · exact .inr ((K.1.eq_of_same_members a b eq) ▸ as)
  · exact .inl ((read b).mpr ⟨bΩ,ab⟩)
  · exact .inr ((lim.1.mem sΩ).transitive a as b ba)

private theorem co_cell_exists_l {ω Ω J B E α : M.Domain} (wΩ : M.mem ω Ω)
    (lim : M.IsLimitOrdinal Ω) (ideal : Id_ideal_d Ω J) (bounded : Id_bounded_d Ω J)
    (normal : Id_normal_d Ω J) (αΩ : M.mem α Ω)
    (ef : Fn0_d Ω B E) (rows : ∀ β f, Rd_entry_d β f E → M.IsSetInjectionFromTo I f β ω) :
    ∃ n S, M.mem n ω ∧ Co_cell_d Ω J B E α n S := by
  obtain_dep ⟨a,ma⟩ := Structure.IsOrdinalMaximum.exists_of_mem K.1 lim.1 αΩ wΩ
  obtain_dep ⟨T,tp,tt⟩ := co_tail_pos_l K lim ideal bounded (ma.mem αΩ wΩ)
  have above {β} (βT : M.mem β T) : M.mem α β ∧ M.MemberSubset ω β := by
    obtain ⟨βΩ,aβ⟩ := (tt β).mp βT
    have ob := lim.1.mem βΩ
    exact ⟨ma.left_mem_or_eq.elim (ob.transitive a aβ α) (fun e => e.symm ▸ aβ),
      fun n nw => ma.right_mem_or_eq.elim (fun w => ob.transitive ω (ob.transitive a aβ ω w) n nw)
        (fun e => ob.transitive a aβ n (e ▸ nw))⟩
  let ρ : Env M 3 := ⟨fun i => [B,E,α].get i,fun _ => E⟩
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ co_cell_entry_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ co_cell_entry_delta_l .. }
  have sat β n : φ.toBinarySchema.denote ρ β n ↔ Co_cell_entry_d B E α β n := readₛ co_cell_entry_sat_l K.1 ..
  obtain_dep ⟨r,rf,rr⟩ := co_bounded_graph_l K φ ρ (A := T) (B := ω)
    (fun β βT => by
      obtain_dep ⟨f,fB,bf⟩ := ef.2.1 β (tp.1 β βT)
      obtain_dep ⟨n,nw,an⟩ := (rows β f bf).1.2.2 α (above βT).1
      exact ⟨n,nw,(sat β n).mpr ⟨f,fB,bf,an⟩⟩)
    (fun β _ n m hn hm => by
      obtain_dep ⟨f,_,bf,an⟩ := (sat β n).mp hn
      obtain_dep ⟨g,_,bg,am⟩ := (sat β m).mp hm
      have eq := (fn0_function_l K ef).1.2 β f g bf bg
      exact (rows β f bf).1.1.2 α n m an (eq.symm ▸ am))
  obtain_dep ⟨n,S,_,sp,ss⟩ := normal T r tp (rf.mono_target_l (lim.1.transitive ω wΩ))
    (fun β n βT bn => (above βT).2 n (rf.bound_l bn).2)
  have nonempty : ∃ β, M.mem β S := by
    obtain_dep ⟨z,hz,zJ⟩ := ideal.1.2.1
    exact Classical.byContradiction (fun none => sp.2
      (K.1.eq_of_same_members z S (fun x => iff_of_false (hz x) (fun h => none ⟨x,h⟩)) ▸ zJ))
  obtain ⟨β,βS⟩ := nonempty
  refine ⟨n,S,(rf.bound_l ((ss β).mp βS).2).2,sp,fun b bS => ?_⟩
  obtain_dep ⟨bT,bn⟩ := (ss b).mp bS
  exact ⟨(above bT).1,(sat b n).mp ((rr b n).mp bn).2⟩

private set_predicate Co_cell_pack_d / co_cell_pack_m (ω Ω J B E α p) in M :=
  ⟪∃ n ∈ ω, ∃ S, kpair0_sat_l(p,n,S) ∧ Co_cell_d(Ω,J,B,E,α,n,S)⟫

private set_predicate Co_cell_num_d / co_cell_num_m (F D P α n) in M :=
  ⟪∃ p ∈ D, ∃ S ∈ P, rd_entry0_sat_l(α,p,F) ∧ kpair0_sat_l(p,n,S)⟫

private theorem co_cell_num_delta_l {d} (F D P α n : Term d) : (co_cell_num_m F D P α n).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (kpair0_delta_l ..)))

/-- 在一个正的行指标集上取同一列。此步只使用预条件自身的正规理想、幂集和统一化。 -/
theorem co_ulam_rows_l {ω Ω J P : M.Domain}
    (wΩ : M.mem ω Ω) (hΩ : M.IsHartogsNumber I Ω ω) (lim : M.IsLimitOrdinal Ω)
    (pow : M.IsPowerSetOf P Ω) (ideal : Id_ideal_d Ω J) (bounded : Id_bounded_d Ω J)
    (normal : Id_normal_d Ω J) (uniform : Sc_uniform_schema_d M Ω) :
    ∃ X G, Id_pos_d Ω J X ∧ Fn0_d X P G ∧
      (∀ α S, Rd_entry_d α S G → Id_pos_d Ω J S) ∧
      ∀ α β S T, Rd_entry_d α S G → Rd_entry_d β T G → α ≠ β →
        ∀ a, M.mem a S → ¬ M.mem a T := by
  obtain_dep ⟨B,E,ef,rows⟩ := co_ulam_injections_l K hΩ uniform
  let ρ : Env M 5 := ⟨fun i => [ω,Ω,J,B,E].get i,fun _ => ω⟩
  let φ : BinarySchema 5 := {
    code := closedₛ co_cell_pack_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest }
  have sat α p : φ.denote ρ α p ↔ Co_cell_pack_d ω Ω J B E α p := readₛ co_cell_pack_sat_l K.1 ..
  obtain_dep ⟨F,D,ff,read⟩ := uniform φ ρ Ω (fun _ h => h) (fun α αΩ => by
    obtain_dep ⟨n,S,nw,hs⟩ := co_cell_exists_l K wΩ lim ideal bounded normal αΩ ef rows
    obtain_dep ⟨p,pair⟩ := (I).total n S
    exact ⟨p,(sat α p).mpr ⟨n,nw,S,pair,hs⟩⟩)
  have values {α p} (edge : Rd_entry_d α p F) := (sat α p).mp (read α p edge)
  obtain_dep ⟨T,tp,tt⟩ := co_tail_pos_l K lim ideal bounded wΩ
  let σ : Env M 3 := ⟨fun i => [F,D,P].get i,fun _ => F⟩
  let ψ : Delta0BinarySchema 3 := {
    code := closedₛ co_cell_num_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ co_cell_num_delta_l .. }
  have val α n : ψ.toBinarySchema.denote σ α n ↔ Co_cell_num_d F D P α n := readₛ co_cell_num_sat_l K.1 ..
  obtain_dep ⟨r,rf,rr⟩ := co_bounded_graph_l K ψ σ (A := T) (B := ω)
    (fun α αT => by
      obtain_dep ⟨p,pD,ap⟩ := ff.2.1 α (tp.1 α αT)
      obtain_dep ⟨n,nw,S,pair,h⟩ := values ap
      exact ⟨n,nw,(val α n).mpr ⟨p,pD,S,(pow S).mpr h.1.1,ap,pair⟩⟩)
    (fun α _ n m hn hm => by
      obtain_dep ⟨p,_,S,_,ap,pair⟩ := (val α n).mp hn
      obtain_dep ⟨q,_,V,_,aq,code⟩ := (val α m).mp hm
      exact (kpair_injective_l M pair ((fn0_function_l K ff).1.2 α q p aq ap ▸ code)).1)
  obtain_dep ⟨n,X,_,xp,xr⟩ := normal T r tp (rf.mono_target_l (lim.1.transitive ω wΩ))
    (fun α m αT am => (lim.1.mem (tp.1 α αT)).transitive ω ((tt α).mp αT).2 m (rf.bound_l am).2)
  let η : Env M 3 := ⟨fun i => [F,D,n].get i,fun _ => F⟩
  let τ : Delta0BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 3) (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
      (kpair0_m .newest (.bound 5) (.bound 1)))
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (kpair0_delta_l ..)) }
  have read' α S : τ.toBinarySchema.denote η α S ↔ ∃ p, M.mem p D ∧ Rd_entry_d α p F ∧ KPair_d M p n S := by
    simp only [τ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l K.1,kpair0_sat_l K.1]
    rfl
  have cell {α S} (e : τ.toBinarySchema.denote η α S) : Co_cell_d Ω J B E α n S := by
    obtain_dep ⟨p,_,ap,pair⟩ := (read' α S).mp e
    obtain_dep ⟨m,_,U,code,hs⟩ := values ap
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair code
    exact hs
  obtain_dep ⟨G,gf,spec⟩ := co_bounded_graph_l K τ η (A := X) (B := P)
    (fun α αX => by
      obtain_dep ⟨p,pD,S,sP,ap,tag⟩ := (val α n).mp ((rr α n).mp ((xr α).mp αX).2).2
      exact ⟨S,sP,(read' α S).mpr ⟨p,pD,ap,tag⟩⟩)
    (fun α _ S U h g => by
      obtain_dep ⟨p,_,ap,ps⟩ := (read' α S).mp h
      obtain_dep ⟨q,_,aq,qu⟩ := (read' α U).mp g
      exact (kpair_injective_l M ps ((fn0_function_l K ff).1.2 α q p aq ap ▸ qu)).2)
  refine_pack ⟨X,G,xp,gf,fun α S e => (cell ((spec α S).mp e).2).1,?_⟩
  intro α β S T aS bT ne a as at₀
  obtain_dep ⟨_,f,_,af,an⟩ := (cell ((spec α S).mp aS).2).2 a as
  obtain_dep ⟨_,g,_,ag,bn⟩ := (cell ((spec β T).mp bT).2).2 a at₀
  exact ne ((rows a f af).2 α β n an ((fn0_function_l K ef).1.2 a g f ag af ▸ bn))

include K in
/-- 正集和任一 club 相遇，因为正规有界理想包含该 club 的补集。 -/
theorem co_ulam_pos_stationary_l {Ω J A : M.Domain} (lim : M.IsLimitOrdinal Ω)
    (ideal : Id_ideal_d Ω J) (bounded : Id_bounded_d Ω J) (normal : Id_normal_d Ω J)
    (pos : Id_pos_d Ω J A) : Oc_stationary_d Ω A := by
  classical
  refine ⟨pos.1,fun C club => Classical.byContradiction fun none => ?_⟩
  obtain_dep ⟨B,comp⟩ := KP.difference_exists_d K C Ω
  have bJ := cl_club_complement_ideal_l K lim ideal.1 bounded normal club comp
  exact pos.2 (ideal.1.2.2.1 B A bJ (fun a aA => (comp a).mpr ⟨pos.1 a aA,fun aC => none ⟨a,aA,aC⟩⟩))

/-- 将不交的正集重编号到实际任务积。序数值有界性保证正的行指标集的序数枚举
    至少有 Ω 项，故可直接限制该枚举并复合，无需选取最小基数代表。 -/
theorem co_ulam_schedule_core_l {ω Ω J L P : M.Domain}
    (wΩ : M.mem ω Ω) (hΩ : M.IsHartogsNumber I Ω ω) (lim : M.IsLimitOrdinal Ω)
    (size : M.CardinalLessOrEqual I L Ω)
    (pow : M.IsPowerSetOf P Ω) (ideal : Id_ideal_d Ω J) (bounded : Id_bounded_d Ω J)
    (normal : Id_normal_d Ω J) (uniform : Sc_uniform_schema_d M Ω)
    (choice : ∀ A, ∃ ν e, M.IsOrdinal ν ∧ M.IsSetBijectionFromTo I e ν A)
    (bound : ∀ {α f}, M.mem α Ω → Fn0_d α Ω f →
      ∃ β, M.mem β Ω ∧ ∀ x a, Rd_entry_d x a f → M.mem a β) :
    ∃ F, Fn0_d L P F ∧ (∀ p S, Rd_entry_d p S F → Id_pos_d Ω J S) ∧
      ∀ p q S T, Rd_entry_d p S F → Rd_entry_d q T F → p ≠ q →
        ∀ a, M.mem a S → ¬ M.mem a T := by
  obtain_dep ⟨X,G,xp,gf,positive,disjoint⟩ := co_ulam_rows_l K wΩ hΩ lim pow ideal bounded normal uniform
  obtain_dep ⟨ν,e,ord,bij⟩ := choice X
  have ef := fn0_of_function_l K bij.1.1
  have into : M.MemberSubset Ω ν := by
    rcases lim.1.trichotomy K.1 ord (KP.difference_exists_d K) (KP.intersection_exists_d K Ω ν) with eq | Ων | νΩ
    · exact fun a aΩ => (eq a).mp aΩ
    · exact ord.transitive Ω Ων
    · obtain_dep ⟨b,bΩ,cap⟩ := bound νΩ (ef.mono_target_l xp.1)
      have xJ := ideal.1.2.2.1 b X (bounded b bΩ) (fun y yX => by
        obtain_dep ⟨i,_,iy⟩ := bij.2 y yX
        exact cap i y iy)
      exact (xp.2 xJ).elim
  obtain_dep ⟨ι,id,read⟩ := fn0_identity_l K Ω
  obtain_dep ⟨d,pack⟩ := size
  have df := fn0_of_function_l K pack.1
  have inj := id.mono_target_l into
  obtain ⟨u,c₁⟩ := cp0_exists_l K df inj
  obtain ⟨v,c₂⟩ := cp0_exists_l K c₁.1 ef
  obtain ⟨F,c₃⟩ := cp0_exists_l K c₂.1 gf
  have source {p S : M.Domain} (ps : Rd_entry_d p S F) :
      ∃ i α, Rd_entry_d p i d ∧ Rd_entry_d i α e ∧ Rd_entry_d α S G := by
    have pL := (c₃.1.bound_l ps).1
    obtain_dep ⟨i,_,pi⟩ := df.2.1 p pL
    have ii := (read i i).mpr ⟨(df.bound_l pi).2,rfl⟩
    have pu := (c₁.value_l df inj pi).mpr ii
    obtain_dep ⟨α,_,ia⟩ := ef.2.1 i (into i (df.bound_l pi).2)
    have pa := (c₂.value_l c₁.1 ef pu).mpr ia
    exact ⟨i,α,pi,ia,(c₃.value_l c₂.1 gf pa).mp ps⟩
  refine ⟨F,c₃.1,fun p S ps => ?_,?_⟩
  · obtain_dep ⟨_,α,_,_,aS⟩ := source ps
    exact positive α S aS
  · intro p q S T ps qt ne
    obtain_dep ⟨i,α,pi,ia,aS⟩ := source ps
    obtain_dep ⟨j,β,qj,jb,bT⟩ := source qt
    exact disjoint α β S T aS bT (fun eq => ne (pack.2 p q i pi (bij.1.2 i j α ia (eq.symm ▸ jb) ▸ qj)))

end Rows

/-- 传递工作模型的任务积和配对由原序数编号构造。其余步骤都在工作模型中完成。 -/
theorem co_ulam_schedule_relative_l {N : Structure.{u}} (Z : N.Models ZF) (K : M.Models KP)
    (sep : Sep_schema_d M) (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (full : ∀ a b, N.mem b (e a) ↔ ∃ c, M.mem c a ∧ e c = b)
    {ω Ω J P : M.Domain} (hw : M.IsOmega ω) (nw : N.IsOmega (e ω))
    (hΩ : M.IsHartogsNumber (kp_pair_l K) Ω ω)
    (pow : M.IsPowerSetOf P Ω) (ideal : Id_ideal_d Ω J) (bounded : Id_bounded_d Ω J)
    (normal : Id_normal_d Ω J) (uniform : Sc_uniform_schema_d M Ω)
    (choice : ∀ A, ∃ ν f, M.IsOrdinal ν ∧ M.IsSetBijectionFromTo (kp_pair_l K) f ν A) :
    ∃ L F, M.IsCartesianProduct (kp_pair_l K) L Ω ω ∧ Fn0_d L P F ∧
      (∀ p S, Rd_entry_d p S F → Id_pos_d Ω J S ∧ Oc_stationary_d Ω S) ∧
      ∀ p q S T, Rd_entry_d p S F → Rd_entry_d q T F → p ≠ q →
        ∀ a, M.mem a S → ¬ M.mem a T := by
  let I := kp_pair_l K
  have lim := co_hartogs_omega_limit_l K hw hΩ
  obtain_dep ⟨i,id,read⟩ := fn0_identity_l K ω
  have inj : M.IsSetInjectionFromTo I i ω ω :=
    ⟨fn0_function_l K id,fun x y z xz yz => ((read x z).mp xz).2.trans ((read y z).mp yz).2.symm⟩
  have wΩ := (hΩ.2 ω (hw.isOrdinal K)).mpr ⟨i,inj⟩
  obtain_dep ⟨Q,q,grid,pack⟩ := co_ad_task_index_l Z K sep e ei full hw nw hΩ
  obtain_dep ⟨L,prod⟩ := KP.kprod_exists_l K Ω ω
  have sub : M.MemberSubset L Q := by
    intro p pL
    obtain_dep ⟨α,αΩ,n,nw,tag⟩ := (prod p).mp pL
    exact ((oc_grid_read_l K.1 (KP.exists_pair K)).mp grid p).mpr ⟨α,αΩ,n,lim.1.transitive ω wΩ n nw,tag⟩
  obtain_dep ⟨F,fn,pos,disjoint⟩ := co_ulam_schedule_core_l K wΩ hΩ lim (co_injection_restrict_l K sub pack)
    pow ideal bounded normal uniform choice (fun hx g =>
      cl_countable_bound_inside_l Z K sep choice e ei full hw nw hΩ hx g)
  exact_pack ⟨L,F,prod,fn,fun p S ps => ⟨pos p S ps,co_ulam_pos_stationary_l K lim ideal bounded normal (pos p S ps)⟩,disjoint⟩

/-- 在实际 ZFC° 模型中构造完整 Ulam 调度。全分离、序数选择、幂集与分支
    都取自条件公理，调度目标是该模型自己的正规有界理想。 -/
theorem co_ulam_schedule_circle_l {N : Structure.{u}} (Z : N.Models ZF) (K : M.Models KP)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (full : ∀ a b, N.mem b (e a) ↔ ∃ c, M.mem c a ∧ e c = b)
    {ω Ω J : M.Domain} (hw : M.IsOmega ω) (nw : N.IsOmega (e ω))
    (hΩ : M.IsHartogsNumber (kp_pair_l K) Ω ω) (circle : Co_zfc_circle_d (kp_pair_l K) Ω)
    (ideal : Id_ideal_d Ω J) (bounded : Id_bounded_d Ω J) (normal : Id_normal_d Ω J) :
    ∃ L P F, M.IsCartesianProduct (kp_pair_l K) L Ω ω ∧ M.IsPowerSetOf P Ω ∧ Fn0_d L P F ∧
      (∀ p S, Rd_entry_d p S F → Id_pos_d Ω J S ∧ Oc_stationary_d Ω S) ∧
      ∀ p q S T, Rd_entry_d p S F → Rd_entry_d q T F → p ≠ q →
        ∀ a, M.mem a S → ¬ M.mem a T := by
  obtain_dep ⟨P,_,pow,_⟩ := circle.double_power
  have lim := co_hartogs_omega_limit_l K hw hΩ
  obtain_dep ⟨L,F,prod,fn,pos,disjoint⟩ := co_ulam_schedule_relative_l Z K
    (Co_zf_core_d.separates_l circle.core) e ei full hw nw hΩ pow ideal bounded normal
    (co_branch_uniform_l K lim circle.branch) circle.choice
  exact_pack ⟨L,P,F,prod,pow,fn,pos,disjoint⟩

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 在 ZFC 背景中将同一定理应用到背景非平稳理想。 -/
theorem co_ulam_schedule_l {ω Ω J : M.Domain} (hw : M.IsOmega ω)
    (wΩ : M.mem ω Ω) (hΩ : M.IsHartogsNumber I Ω ω) (ns : Ns_ideal_d Ω J) :
    ∃ L P F, M.IsCartesianProduct I L Ω ω ∧ M.IsPowerSetOf P Ω ∧ Fn0_d L P F ∧
      (∀ p S, Rd_entry_d p S F → Oc_stationary_d Ω S) ∧
      ∀ p q S T, Rd_entry_d p S F → Rd_entry_d q T F → p ≠ q →
        ∀ a, M.mem a S → ¬ M.mem a T := by
  obtain_dep ⟨i,id⟩ := ZF.exists_identityBijection Z I ω
  have reg := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,i,id.1⟩ hΩ
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet Z Ω
  have uniform : Sc_uniform_schema_d M Ω := by
    intro n φ ρ A _ total
    obtain_dep ⟨Y,F,ff,read⟩ := ZFC.collect_choice_l I CM φ ρ A total
    exact ⟨F,Y,fn0_of_function_l kp ff,read⟩
  have choice (A : M.Domain) : ∃ ν e, M.IsOrdinal ν ∧ M.IsSetBijectionFromTo I e ν A := by
    obtain_dep ⟨ν,card,e,bj⟩ := ZFC.cardinal_rep_l I CM A
    exact ⟨ν,e,card.1,bj⟩
  have full a b : M.mem b a ↔ ∃ c, M.mem c a ∧ c = b :=
    ⟨fun h => ⟨b,h,rfl⟩,fun ⟨c,h,eq⟩ => eq ▸ h⟩
  obtain_dep ⟨L,F,prod,fn,pos,disjoint⟩ := co_ulam_schedule_relative_l Z kp (ZF.separates_l Z)
    (fun a => a) (fun _ _ h => h) full hw hw hΩ pow (ns_is_ideal_l I Z hw wΩ reg ns)
    (ns_bounded_l kp reg.isLimitOrdinal ns) (ns_normal_l I CM hw wΩ reg ns) uniform choice
  exact_pack ⟨L,P,F,prod,pow,fn,fun p S ps => (pos p S ps).2,disjoint⟩

end YesMetaZFC.SetTheory.Pmax

import YesMetaZFC.SetTheory.Pmax.Closure.CountableUnion
import YesMetaZFC.SetTheory.Pmax.Closure.LimitHereditary
import YesMetaZFC.SetTheory.Pmax.Condition.ScheduleSeed
import YesMetaZFC.SetTheory.Pmax.Parameter.HCCover
import YesMetaZFC.SetTheory.Pmax.Closure.NameScheduledLimit

section _merged_0_NativeHCFamily
/-! # 条件内部遗传可数对象的可数收集 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (K : M.Models KP)
local notation "I" => kp_pair_l K

/-- 可数满像延长一个值。利用原行中已存在的 ω+1 计数图，得到增广值域的计数图。 -/
private theorem cl_counted_adjoin_l {ω κ U b F S : M.Domain} (hw : M.IsOmega ω)
    (ht : M.IsHartogsNumber I κ ω) (fn : Fn0_d ω U F) (onto : M.IsSetSurjectiveOnto I F ω U)
    (insert : ∀ x, M.mem x S ↔ M.mem x U ∨ x = b) :
    M.CardinalLessOrEqual I S ω := by
  have ow := hw.isOrdinal K
  obtain_dep ⟨ν,on,succ⟩ := KP.ordinal_successor_l K ow
  have wκ := cl_omega_below_hartogs_l K hw ht
  obtain_dep ⟨η,hη,wη⟩ := (co_hartogs_omega_limit_l K hw ht).2.2 ω wκ
  have sub : M.MemberSubset ν η := fun x hx => ((succ x).mp hx).elim
    ((ht.1.mem hη).transitive ω wη x) (fun eq => (K.1.eq_of_same_members x ω eq).symm ▸ wη)
  obtain_dep ⟨g,gi⟩ := (ht.2 η (ht.1.mem hη)).mp hη
  have count := co_injection_restrict_l K sub gi
  let f := fn0_function_l K fn
  obtain_dep ⟨G,seq,read⟩ := Structure.IsSequenceOfLength.exists_append (value := b) K I
    ⟨ow,f.1,f.2.1⟩ on succ
  have source {x} (xu : M.mem x U) : ∃ i, M.mem i ν ∧ Rd_entry_d i x G := by
    obtain_dep ⟨i,iw,ix⟩ := onto x xu
    exact ⟨i,(succ i).mpr (.inl iw),(read i x).mpr (.inl ix)⟩
  exact co_relation_image_bound_l K ow count (fun x hx => ((insert x).mp hx).elim source
    (fun xb => ⟨ω,succ.predecessor_mem,(read ω x).mpr (.inr ⟨rfl,xb⟩)⟩))
    (fun i x y _ _ _ ix iy => seq.2.1.2 i x y ix iy)

private set_predicate Cl_hc_cover_choice_d / cl_hc_cover_choice_m (ω E i T) in M :=
  ⟪∃ x f, rd_entry0_sat_l(i,x,E) ∧ Kc_cover_d(ω,T,f,x)⟫

/-- 同一弱源内，可数集若逐点遗传可数，则全体也遗传可数。
    统一化仅用在 ω 上，各传递覆盖及计数图都在原模型内取得。 -/
theorem cl_native_hc_family_l {ω κ A D p : M.Domain}
    (hw : M.IsOmega ω) (ht : M.IsHartogsNumber I κ ω)
    (uniform : Sc_uniform_schema_d M ω)
    (choice : ∀ A, ∃ ν e, M.IsOrdinal ν ∧ M.IsSetBijectionFromTo I e ν A)
    (grid : M.IsCartesianProduct I D ω ω) (pack : M.IsSetInjectionFromTo I p D ω)
    (count : M.CardinalLessOrEqual I A ω)
    (small : ∀ x, M.mem x A → ∃ T f, Kc_cover_d ω T f x) :
    ∃ T f, Kc_cover_d ω T f A := by
  classical
  by_cases ne : ∃ a, M.mem a A
  · obtain_dep ⟨a,aA⟩ := ne
    obtain_dep ⟨E,ef,er⟩ := co_stage_enum_kp_l K count aA
    let φ : BinarySchema 2 := {code := closedₛ cl_hc_cover_choice_m (.bound 2) (.bound 3) (.bound 1) .newest}
    let ρ : Env M 2 := ⟨Fin.cases ω (fun _ => E),fun _ => E⟩
    have read i T : φ.denote ρ i T ↔ Cl_hc_cover_choice_d ω E i T := readₛ cl_hc_cover_choice_sat_l K.1 ..
    obtain_dep ⟨F,R,fn,valid⟩ := uniform φ ρ ω (fun _ h => h) (by
      intro i iw
      obtain_dep ⟨x,xA,ix⟩ := ef.2.1 i iw
      obtain_dep ⟨T,f,cert⟩ := small x xA
      exact ⟨T,(read i T).mpr ⟨x,f,ix,cert⟩⟩)
    have cert {i T} (iT : Rd_entry_d i T F) : ∃ x f, Rd_entry_d i x E ∧ Kc_cover_d ω T f x :=
      (read i T).mp (valid i T iT)
    obtain_dep ⟨Y,ran⟩ := rd_fun_exists_l K .range F F F
    obtain_dep ⟨U,un⟩ := KP.exists_union K Y
    have cover x : M.mem x U ↔ ∃ i T, Rd_entry_d i T F ∧ M.mem x T := (un x).trans
      ⟨fun ⟨T,tY,xt⟩ => by obtain_dep ⟨i,iT⟩ := (ran T).mp tY; exact ⟨i,T,iT,xt⟩,
        fun ⟨i,T,iT,xt⟩ => ⟨T,(ran T).mpr ⟨i,iT⟩,xt⟩⟩
    have tr : M.TransitiveSet U := by
      intro x xu y yx
      obtain_dep ⟨i,T,iT,xt⟩ := (cover x).mp xu
      obtain_dep ⟨_,_,_,c⟩ := cert iT
      exact (cover y).mpr ⟨i,T,iT,c.1 x xt y yx⟩
    have sub : M.MemberSubset A U := by
      intro x xA
      obtain_dep ⟨i,iw,ix⟩ := er x xA
      obtain_dep ⟨T,_,iT⟩ := fn.2.1 i iw
      obtain_dep ⟨y,_,iy,c⟩ := cert iT
      exact (cover x).mpr ⟨i,T,iT,(fn0_function_l K ef).1.2 i y x iy ix ▸ c.2.1⟩
    have rowCount i T (iT : Rd_entry_d i T F) : M.CardinalLessOrEqual I T ω := by
      obtain_dep ⟨_,f,_,c⟩ := cert iT
      exact ⟨f,(co_inj0_iff_l K).mp c.2.2⟩
    obtain_dep ⟨G,gf,onto⟩ := cl_countable_family_surjection_l K choice fn rowCount cover grid pack (sub a aA)
    obtain_dep ⟨S,ins⟩ := KP.exists_insert K U A
    obtain_dep ⟨g,gi⟩ := cl_counted_adjoin_l K hw ht gf onto ins
    have tS : M.TransitiveSet S := fun a ha b ba => (ins b).mpr (.inl
      (((ins a).mp ha).elim (fun au => tr a au b ba) (fun aa => sub b (aa ▸ ba))))
    exact ⟨S,g,tS,(ins A).mpr (.inr rfl),(co_inj0_iff_l K).mpr gi⟩
  · obtain_dep ⟨z,zero,zw⟩ := hw.1.1
    have eq : A = z := K.1.eq_of_same_members _ _ fun x =>
      iff_of_false (fun xA => ne ⟨x,xA⟩) (zero x)
    obtain_dep ⟨id,fn,read⟩ := fn0_identity_l K ω
    exact_pack ⟨ω,id,(hw.isOrdinal K).transitive,eq.symm ▸ zw,fn,fun a _ b _ n _ an bn =>
      ((read a n).mp an).2.trans ((read b n).mp bn).2.symm⟩

private set_predicate Cl_native_graph_pair_d / cl_native_graph_pair_m (i r) in M :=
  ⟪∃ w ∈ r, ∃ x ∈ w, kpair0_sat_l(r,i,x)⟫

/-- 短函数图的实际配对元逐个由其定义域编号。在 KP 中构造编号，无需替代公理。 -/
theorem cl_native_graph_count_l {ω A C : M.Domain} (ow : M.IsOrdinal ω)
    (count : M.CardinalLessOrEqual I A ω)
    (fn : M.IsSetFunction I C) (dom : M.IsDomainOf I A C) : M.CardinalLessOrEqual I C ω := by
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ .conj (.mem .newest (.bound 2)) (cl_native_graph_pair_m (.bound 1) .newest)
    delta0 := deltaₛ .conj (.mem ..) (.existsMem _ (.existsMem _ (kpair0_delta_l ..))) }
  let ρ : Env M 1 := ⟨fun _ => C,fun _ => C⟩
  have sat i r : φ.toBinarySchema.denote ρ i r ↔ M.mem r C ∧ Cl_native_graph_pair_d i r := by
    apply (BinarySchema.read_open _ _ ρ i r).trans
    apply (Formula.satisfies_conj_iff ..).trans
    exact and_congr Iff.rfl (cl_native_graph_pair_sat_l K.1 ..)
  have to {i r x} (tag : KPair_d M r i x) (rc : M.mem r C) : φ.toBinarySchema.denote ρ i r := by
    obtain_dep ⟨w,wr,xw⟩ := (kpair_union_l M tag x).mpr (.inr rfl)
    exact (sat i r).mpr ⟨rc,w,wr,x,xw,tag⟩
  obtain_dep ⟨G,gf,read⟩ := co_bounded_graph_l K φ ρ (A := A) (B := C) (by
    intro i ia
    obtain_dep ⟨x,r,tag,rc⟩ := (dom i).mp ia
    exact ⟨r,rc,to tag rc⟩) (by
    intro i _ r s hr hs
    obtain_dep ⟨rc,_,_,y,_,tr⟩ := (sat i r).mp hr
    obtain_dep ⟨sc,_,_,z,_,ts⟩ := (sat i s).mp hs
    have eq := fn.2 i y z ⟨r,tr,rc⟩ ⟨s,ts,sc⟩
    exact kpair_unique_l M K.1 (eq ▸ tr) ts)
  exact co_relation_image_bound_l K ow count (fun r rc => by
    obtain_dep ⟨i,x,tag⟩ := fn.1 r rc
    have ia := (dom i).mpr ⟨x,r,tag,rc⟩
    exact ⟨i,ia,(read i r).mpr ⟨ia,to tag rc⟩⟩)
    (fun i x y ia _ _ ix iy => gf.2.2 i ia x (gf.bound_l ix).2 y (gf.bound_l iy).2 ix iy)

end YesMetaZFC.SetTheory.Pmax
end _merged_0_NativeHCFamily

section _merged_1_NameRunCount
/-! # 准备行内短运行图的完整可数证书 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

private noncomputable def cl_name_pair_body_l : Formula 1 3 :=
  kpair0_m .newest (.bound 1) (.bound 2)

private theorem cl_name_pair_closed_l : cl_name_pair_body_l.FreeClosed :=
  kpair0_m_freeClosed _ _ _ rfl rfl rfl

private noncomputable def cl_name_pair_form_l : Kh_form_m 2 :=
  .existsE (Kh_form_m.of_formula_l cl_name_pair_body_l cl_name_pair_closed_l)

private theorem cl_name_pair_truth_l (ext : Extensional M) {P : M.Domain → Prop} (A : M.Domain)
    (tr : ∀ x, P x → ∀ y, M.mem y x → P y) {a b : M.Domain} (ah : P a) (bh : P b) :
    Kh_truth_d A P cl_name_pair_form_l (Fin.cases a (fun _ => b)) ↔
      ∃ r, P r ∧ KPair_d M r a b := by
  change (∃ r, P r ∧ Kh_truth_d A P (Kh_form_m.of_formula_l cl_name_pair_body_l cl_name_pair_closed_l)
    (Fin.cases r (Fin.cases a (fun _ => b)))) ↔ _
  refine exists_congr fun r => and_congr_right fun rh => ?_
  let v : Fin 3 → M.Domain := Fin.cases r (Fin.cases a (fun _ => b))
  let ρ : Env M 3 := ⟨v,fun _ => r⟩
  exact (kh_delta0_truth_l ext A tr cl_name_pair_body_l cl_name_pair_closed_l (kpair0_delta_l ..) v
    (Fin.cases rh (Fin.cases ah (fun _ => bh))) rh).trans (kpair0_sat_l ext ρ .newest (.bound 1) (.bound 2))

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "W[" src "," R₀ "]" => smdl_structure_l I (R := R₀) (And.left (And.right (And.left src)))

/-- 原准备行收回两个内部 HC 坐标的实际有序对及其内部计数证书。 -/
theorem Co_prepared_q_d.name_pair_counted_l {ω Ω A z X p₀ u x H a b r : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (hΩ : M.IsHartogsNumber I Ω ω) (hH : H_d I Ω H)
    (ah : Kh_counted_in_d Q.D ω a) (bh : Kh_counted_in_d Q.D ω b) (tag : KPair_d M r a b) :
    Kh_counted_in_d Q.D ω r := by
  have wΩ := cl_omega_below_hartogs_l K hw hΩ
  have lim := co_hartogs_omega_limit_l K hw hΩ
  obtain_dep ⟨o,o0,ow⟩ := hw.1.1
  have oz := Z.1.eq_of_same_members o z fun y => iff_of_false (o0 y) (zero y)
  subst o
  have hc {x} (h : Kh_counted_in_d Q.D ω x) : Hmem_d I Ω x := by
    obtain_dep ⟨T,_,f,_,cover⟩ := h
    exact (kc_cover_hmem_l Z hΩ wΩ).mp ⟨T,f,cover⟩
  have trH := ZF.h_transitive_l I Z hH
  have tr : ∀ a, Hmem_d I Ω a → ∀ b, M.mem b a → Hmem_d I Ω b :=
    fun a ha b hb => (hH b).mp (trH a ((hH a).mpr ha) b hb)
  have rh := (hH r).mp (ZF.h_kpair_limit_l Z hw lim wΩ hH ((hH a).mpr (hc ah)) ((hH b).mpr (hc bh)) tag)
  have sat := (cl_name_pair_truth_l Z.1 A tr (hc ah) (hc bh)).mpr ⟨r,rh,tag⟩
  have elem := Q.root_hc_l CM hw (hΩ.1.transitive ω wΩ z ow) zero
  obtain_dep ⟨r',rh',tag'⟩ := (cl_name_pair_truth_l Z.1 Q.A₀ (fun _ h _ m => h.transitive_l m) ah bh).mp
    ((elem 2 cl_name_pair_form_l (Fin.cases a (fun _ => b)) (Fin.cases ah (fun _ => bh))).mpr sat)
  exact kpair_unique_l M Z.1 tag' tag ▸ rh'

/-- 短运行图的值逐项有内部可数证书时，整张图在同一准备行内遗传可数。
    适用于极限初段及任意已登记的条件、正集枚举等函数列。 -/
theorem Co_prepared_q_d.name_run_seq_counted_l {ω Ω A z X p₀ u x H : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (hΩ : M.IsHartogsNumber I Ω ω) (hH : H_d I Ω H)
    {β C : W[Q.src,Q.R].Domain} (βκ : W[Q.src,Q.R].mem β Q.k)
    (seq : W[Q.src,Q.R].IsSequenceOfLength (kp_pair_l Q.kpD) C β)
    (values : ∀ i p : W[Q.src,Q.R].Domain, Rd_entry_d i p C → Kh_counted_in_d Q.D ω p.val) :
    Kh_counted_in_d Q.D ω C.val := by
  let W := W[Q.src,Q.R]
  let e : W.Domain → M.Domain := Subtype.val
  let k := Q.kpD
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I Q.src Q.transitive
  have nw : M.IsOmega (e Q.w) := by simpa only [e,Q.omega_eq] using hw
  have sep : Sep_schema_d W := Co_zf_core_d.separates_l Q.circle.core
  have lim := co_hartogs_omega_limit_l k Q.omega Q.height
  have wκ := cl_omega_below_hartogs_l k Q.omega Q.height
  have uω : Sc_uniform_schema_d W Q.w := fun φ ρ A sub all =>
    co_branch_uniform_l k lim Q.circle.branch φ ρ A (fun x hx => Q.height.1.transitive Q.w wκ x (sub x hx)) all
  obtain_dep ⟨D,j,grid,jinj⟩ := co_ad_nat_index_l Z k sep e ei full Q.omega nw
  have prod := (oc_grid_read_l k.1 (KP.exists_pair k)).mp grid
  have bcnt := (Q.height.2 β seq.1).mp βκ
  have cnt := cl_native_graph_count_l k (Q.omega.isOrdinal k) bcnt seq.2.1 seq.2.2
  obtain_dep ⟨q,code⟩ := Q.code
  let P := Q.condition_l CM (p := q) code
  have cover (r T f : W.Domain) : Kc_cover_d Q.w T f r ↔ Kc_cover_d ω T.val f.val r.val := by
    let ρ : Env W 4 := ⟨fun i => [Q.w,T,f,r].get i,fun _ => r⟩
    have read := (kc_cover_sat_l k.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
      ((smem_delta_image_l I Q.src Q.transitive (kc_cover_delta_l ..) ρ).trans
        (kc_cover_sat_l Z.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)))
    change Kc_cover_d Q.w T f r ↔ Kc_cover_d Q.w.val T.val f.val r.val at read
    simpa only [Q.omega_eq] using read
  obtain_dep ⟨T,f,tf⟩ := cl_native_hc_family_l k Q.omega Q.height uω Q.circle.choice prod jinj cnt (by
    intro r rc
    obtain_dep ⟨i,p,tag⟩ := seq.2.1.1 r rc
    have ip : Rd_entry_d i p C := ⟨r,tag,rc⟩
    have ib := (seq.2.2 i).mpr ⟨p,ip⟩
    have iκ := (smem_member_l I Q.src.1 Q.src.2 i Q.k).mp (Q.height.1.transitive β βκ i ib)
    have ih := co_below_height_counted_l CM P iκ
    obtain_dep ⟨T,tD,f,fD,cert⟩ := Q.name_pair_counted_l CM hw zero hΩ hH ih (values i p ip)
      (image_kpair_l e full tag)
    exact ⟨⟨T,tD⟩,⟨f,fD⟩,(cover r ⟨T,tD⟩ ⟨f,fD⟩).mpr cert⟩)
  exact ⟨T.val,T.property,f.val,f.property,(cover C T f).mp tf⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_NameRunCount

import YesMetaZFC.SetTheory.Pmax.Closure.CountableUnion
import YesMetaZFC.SetTheory.Pmax.Closure.LimitHereditary
import YesMetaZFC.SetTheory.Pmax.Condition.ScheduleSeed
import YesMetaZFC.SetTheory.Pmax.Parameter.HCCover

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
  obtain ⟨ν,on,succ⟩ := KP.ordinal_successor_l K ow
  have wκ := cl_omega_below_hartogs_l K hw ht
  obtain ⟨η,hη,wη⟩ := (co_hartogs_omega_limit_l K hw ht).2.2 ω wκ
  have sub : M.MemberSubset ν η := fun x hx => ((succ x).mp hx).elim
    ((ht.1.mem hη).transitive ω wη x) (fun eq => (K.1.eq_of_same_members x ω eq).symm ▸ wη)
  obtain ⟨g,gi⟩ := (ht.2 η (ht.1.mem hη)).mp hη
  have count := co_injection_restrict_l K sub gi
  let f := fn0_function_l K fn
  obtain ⟨G,seq,read⟩ := Structure.IsSequenceOfLength.exists_append (value := b) K I
    ⟨ow,f.1,f.2.1⟩ on succ
  have source {x} (xu : M.mem x U) : ∃ i, M.mem i ν ∧ Rd_entry_d i x G := by
    obtain ⟨i,iw,ix⟩ := onto x xu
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
  · obtain ⟨a,aA⟩ := ne
    obtain ⟨E,ef,er⟩ := co_stage_enum_kp_l K count aA
    let φ : BinarySchema 2 := {code := closedₛ cl_hc_cover_choice_m (.bound 2) (.bound 3) (.bound 1) .newest}
    let ρ : Env M 2 := ⟨Fin.cases ω (fun _ => E),fun _ => E⟩
    have read i T : φ.denote ρ i T ↔ Cl_hc_cover_choice_d ω E i T := readₛ cl_hc_cover_choice_sat_l K.1 ..
    obtain ⟨F,R,fn,valid⟩ := uniform φ ρ ω (fun _ h => h) (by
      intro i iw
      obtain ⟨x,xA,ix⟩ := ef.2.1 i iw
      obtain ⟨T,f,cert⟩ := small x xA
      exact ⟨T,(read i T).mpr ⟨x,f,ix,cert⟩⟩)
    have cert {i T} (iT : Rd_entry_d i T F) : ∃ x f, Rd_entry_d i x E ∧ Kc_cover_d ω T f x :=
      (read i T).mp (valid i T iT)
    obtain ⟨Y,ran⟩ := rd_fun_exists_l K .range F F F
    obtain ⟨U,un⟩ := KP.exists_union K Y
    have cover x : M.mem x U ↔ ∃ i T, Rd_entry_d i T F ∧ M.mem x T := (un x).trans
      ⟨fun ⟨T,tY,xt⟩ => by obtain ⟨i,iT⟩ := (ran T).mp tY; exact ⟨i,T,iT,xt⟩,
        fun ⟨i,T,iT,xt⟩ => ⟨T,(ran T).mpr ⟨i,iT⟩,xt⟩⟩
    have tr : M.TransitiveSet U := by
      intro x xu y yx
      obtain ⟨i,T,iT,xt⟩ := (cover x).mp xu
      obtain ⟨_,_,_,c⟩ := cert iT
      exact (cover y).mpr ⟨i,T,iT,c.1 x xt y yx⟩
    have sub : M.MemberSubset A U := by
      intro x xA
      obtain ⟨i,iw,ix⟩ := er x xA
      obtain ⟨T,_,iT⟩ := fn.2.1 i iw
      obtain ⟨y,_,iy,c⟩ := cert iT
      exact (cover x).mpr ⟨i,T,iT,(fn0_function_l K ef).1.2 i y x iy ix ▸ c.2.1⟩
    have rowCount i T (iT : Rd_entry_d i T F) : M.CardinalLessOrEqual I T ω := by
      obtain ⟨_,f,_,c⟩ := cert iT
      exact ⟨f,(co_inj0_iff_l K).mp c.2.2⟩
    obtain ⟨G,gf,onto⟩ := cl_countable_family_surjection_l K choice fn rowCount cover grid pack (sub a aA)
    obtain ⟨S,ins⟩ := KP.exists_insert K U A
    obtain ⟨g,gi⟩ := cl_counted_adjoin_l K hw ht gf onto ins
    have tS : M.TransitiveSet S := fun a ha b ba => (ins b).mpr (.inl
      (((ins a).mp ha).elim (fun au => tr a au b ba) (fun aa => sub b (aa ▸ ba))))
    exact ⟨S,g,tS,(ins A).mpr (.inr rfl),(co_inj0_iff_l K).mpr gi⟩
  · obtain ⟨z,zero,zw⟩ := hw.1.1
    have eq : A = z := K.1.eq_of_same_members _ _ fun x =>
      iff_of_false (fun xA => ne ⟨x,xA⟩) (zero x)
    obtain ⟨id,fn,read⟩ := fn0_identity_l K ω
    exact ⟨ω,id,(hw.isOrdinal K).transitive,eq.symm ▸ zw,fn,fun a _ b _ n _ an bn =>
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
    obtain ⟨w,wr,xw⟩ := (kpair_union_l M tag x).mpr (.inr rfl)
    exact (sat i r).mpr ⟨rc,w,wr,x,xw,tag⟩
  obtain ⟨G,gf,read⟩ := co_bounded_graph_l K φ ρ (A := A) (B := C) (by
    intro i ia
    obtain ⟨x,r,tag,rc⟩ := (dom i).mp ia
    exact ⟨r,rc,to tag rc⟩) (by
    intro i _ r s hr hs
    obtain ⟨rc,_,_,y,_,tr⟩ := (sat i r).mp hr
    obtain ⟨sc,_,_,z,_,ts⟩ := (sat i s).mp hs
    have eq := fn.2 i y z ⟨r,tr,rc⟩ ⟨s,ts,sc⟩
    exact kpair_unique_l M K.1 (eq ▸ tr) ts)
  exact co_relation_image_bound_l K ow count (fun r rc => by
    obtain ⟨i,x,tag⟩ := fn.1 r rc
    have ia := (dom i).mpr ⟨x,r,tag,rc⟩
    exact ⟨i,ia,(read i r).mpr ⟨ia,to tag rc⟩⟩)
    (fun i x y ia _ _ ix iy => gf.2.2 i ia x (gf.bound_l ix).2 y (gf.bound_l iy).2 ix iy)

end YesMetaZFC.SetTheory.Pmax

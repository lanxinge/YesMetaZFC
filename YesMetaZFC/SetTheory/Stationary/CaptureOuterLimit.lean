import YesMetaZFC.SetTheory.Stationary.CaptureOuterChain
import YesMetaZFC.SetTheory.Stationary.CaptureUnion

/-! # SH14 双层调度的最终并壳

外层每步冻结前一步完整低塔的任务域。最终壳中出现的旧塔任务已经属于其完成阶段，
而捕获支撑同处冻结范围，故整个内部 ω 塔列在同一最终壳中同时捕获。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem Co_run_d.index_l (hZF : M.Models ZF) {ω η T H g Q : M.Domain}
    (hω : M.IsOmega ω) (run : Co_run_d I ω η T H g Q)
    {i r : M.Domain} {v : Fin 3 → M.Domain} (hr : M.PairMember I i r g) (vr : Rt_tuple_d v r) : v 0 = i := by
  let ρ : Env M 1 := ⟨fun _ => g,fun _ => g⟩
  let φ : UnarySchema 1 := {
    body := .forallE (.imp (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 2))
      (rb_exists_m (n := 3) (.conj (rt_tuple_m (fun k : Fin 3 => .bound (k.castAdd 3)) (.bound 3))
        (Formula.extensionalEq (.bound 0) (.bound 4)))))
    freeClosed := by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,Internal.rt_tuple_closed_l] }
  let P j := ∀ s, M.PairMember I j s g → ∃ w : Fin 3 → M.Domain, Rt_tuple_d w s ∧ w 0 = j
  have sat j : φ.denote ρ j ↔ P j := by
    simp only [φ,P,UnarySchema.denote,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      Formula.satisfies_orderedPairMem_iff I,rb_exists_sat_l,Formula.satisfies_conj_iff,
      rt_tuple_sat_l hZF.1,Formula.satisfies_extensionalEq_iff_eq hZF.1,
      Definitional.Term.eval,Fin.addCases_left]
    rfl
  have index : ∀ j, M.mem j ω → P j := by
    apply hω.induction P
    · obtain ⟨S,sep⟩ := ZF.separation_exists_d hZF φ ρ ω
      exact ⟨S,fun j => (sep j).trans (and_congr_right fun _ => sat j)⟩
    · intro o empty s hs
      obtain ⟨w,ws,_⟩ := run.state o s hs
      exact ⟨w,ws,run.first o s w empty hs ws⟩
    · intro j hj ih k succ s hs
      obtain ⟨r,_,hr⟩ := run.function.2.2 j hj
      obtain ⟨v,vr,index⟩ := ih r hr
      obtain ⟨w,ws,_⟩ := run.state k s hs
      have step := (run.link j k r s v w succ hr hs vr ws).1
      change M.SuccessorOf (w 0) (v 0) at step
      rw [index] at step
      exact ⟨w,ws,step.eq hZF.1 succ⟩
  obtain ⟨w,wr,index⟩ := index i (run.function.input_mem_of_pairMember hr) r hr
  exact rt_tuple_inj_l wr vr ▸ index

private set_predicate Co_keep_d / co_keep_m (v:3 w:3) in M :=
  ⟪Formula.satisfies_subset_iff(v[1] , w[1]) ∧ Formula.satisfies_subset_iff(v[2] , w[2]) ∧
    (∀ x ∈ v[2] , x ∈ w[1] ↔ x ∈ v[1])⟫

@[simp] private theorem co_keep_closed_l {n} (v w : Fin 3 → Term n)
    (hv : ∀ i, (v i).freeSupport = []) (hw : ∀ i, (w i).freeSupport = []) : (co_keep_m v w).FreeClosed := by
  simp -implicitDefEqProofs [co_keep_m,Definitional.Formula.FreeClosed,hv,hw]

theorem Co_run_d.keep_l (hZF : M.Models ZF) {ω η T H g Q : M.Domain}
    (hω : M.IsOmega ω) (run : Co_run_d I ω η T H g Q) {i j r s : M.Domain}
    {v w : Fin 3 → M.Domain} (ij : M.mem i j) (hr : M.PairMember I i r g)
    (hs : M.PairMember I j s g) (vr : Rt_tuple_d v r) (ws : Rt_tuple_d w s) : Co_keep_d v w := by
  let a : Fin 3 → Term 8 := fun k => .bound (Fin.natAdd 3 (k.castAdd 2))
  let b : Fin 3 → Term 8 := fun k => .bound (k.castAdd 5)
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => ω⟩
  let φ : BinarySchema 0 := {
    body := rb_exists_m (n := 3) (rb_exists_m (n := 3)
      (.conj (rt_tuple_m a (.bound 7)) (.conj (rt_tuple_m b (.bound 6)) (co_keep_m a b))))
    freeClosed := by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,Internal.rt_tuple_closed_l,a,b] }
  have sat r s : φ.denote ρ r s ↔ ∃ v w : Fin 3 → M.Domain, Rt_tuple_d v r ∧ Rt_tuple_d w s ∧ Co_keep_d v w := by
    simp only [φ,BinarySchema.denote,rb_exists_sat_l,Formula.satisfies_conj_iff,rt_tuple_sat_l hZF.1,
      co_keep_sat_l,a,b,Definitional.Term.eval,Fin.addCases_left,Fin.addCases_right]
    rfl
  have trans r s t (_ : M.mem r Q) (_ : M.mem s Q) (_ : M.mem t Q)
      (rs : φ.denote ρ r s) (st : φ.denote ρ s t) : φ.denote ρ r t := by
    obtain ⟨v,w,vr,ws,X₁,a₁,trace₁⟩ := (sat r s).mp rs
    obtain ⟨w',u,ws',ut,X₂,a₂,trace₂⟩ := (sat s t).mp st
    obtain rfl := rt_tuple_inj_l ws' ws
    exact (sat r t).mpr ⟨v,u,vr,ut,fun x hx => X₂ x (X₁ x hx),
      fun x hx => a₂ x (a₁ x hx),fun x hx => (trace₂ x (a₁ x hx)).trans (trace₁ x hx)⟩
  have step i j r s (succ : M.SuccessorOf j i) (hr : M.PairMember I i r g) (hs : M.PairMember I j s g) :
      φ.denote ρ r s := by
    obtain ⟨v,vr,_⟩ := run.state i r hr
    obtain ⟨w,ws,_⟩ := run.state j s hs
    obtain ⟨_,sub,ap,trace,_⟩ := run.link i j r s v w succ hr hs vr ws
    exact (sat r s).mpr ⟨v,w,vr,ws,sub,ap,trace⟩
  obtain ⟨v',w',vr',ws',keep⟩ := (sat r s).mp (ZF.rel_chain_l I hZF φ ρ hω run.function trans step i j r s ij hr hs)
  obtain rfl := rt_tuple_inj_l vr' vr
  obtain rfl := rt_tuple_inj_l ws' ws
  exact keep

omit I in
/-- 实际外层图的壳坐标形成可数完整初等并，且保留每轮的整个保护交迹。 -/
theorem Co_run_d.union_l (hZFC : M.Models ZFC) {ω η T H g Q : M.Domain}
    (hω : M.IsOmega ω) (run : Co_run_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω η T H g Q) :
    ∃ A Y, M.IsUnionOf Y A ∧
      (∀ X, M.mem X A ↔ ∃ (i r : M.Domain) (v : Fin 3 → M.Domain), Rd_entry_d i r g ∧ Rt_tuple_d v r ∧ v 1 = X) ∧
      Bh_elem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω H Y ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) Y ω := by
  let Z := ZFC.models_zf_l hZFC
  let J := kp_pair_l (ZF.modelsKP Z)
  have state {i r} {v : Fin 3 → M.Domain} (hr : Rd_entry_d i r g) (tuple : Rt_tuple_d v r) : Co_state_d J ω η T H v := by
    obtain ⟨w,pack,data⟩ := run.state i r hr
    exact rt_tuple_inj_l pack tuple ▸ data
  obtain ⟨P,power⟩ := ZF.exists_powerSet Z H
  obtain ⟨E,fn₀,entry⟩ := rt_coordinate_l Z (1 : Fin 3) (fn0_of_function_l (ZF.modelsKP Z) run.function)
    (fun i r hr => (run.state i r hr).imp fun v h => h.1)
    (fun i r v hr tuple => (power (v 1)).mpr ((state hr tuple).2.1.subset_l J))
  have decode {i X} (edge : Rd_entry_d i X E) : ∃ r, ∃ v : Fin 3 → M.Domain,
      Rd_entry_d i r g ∧ Rt_tuple_d v r ∧ v 1 = X := by
    obtain ⟨r,hr,v,pack,eq⟩ := (entry i X).mp edge
    exact ⟨r,v,hr,pack,eq⟩
  obtain ⟨A,Y,range,union,elem,count⟩ := bh_chain_union_l J hZFC hω (fn0_function_l (ZF.modelsKP Z) fn₀) (by
    intro i X edge
    obtain ⟨r,v,hr,pack,rfl⟩ := decode edge
    exact ⟨(state hr pack).2.1,(state hr pack).2.2.1⟩) (by
      intro i j X W ij hi hj
      obtain ⟨r,v,hr,vr,rfl⟩ := decode hi
      obtain ⟨s,w,hs,ws,rfl⟩ := decode hj
      exact (run.keep_l J Z hω ij hr hs vr ws).1)
  refine ⟨A,Y,union,fun X => (range X).trans ?_,elem,count⟩
  constructor
  · rintro ⟨i,edge⟩
    obtain ⟨r,v,hr,vr,eq⟩ := decode edge
    exact ⟨i,r,v,hr,vr,eq⟩
  · rintro ⟨i,r,v,hr,vr,rfl⟩
    exact ⟨i,(entry i (v 1)).mpr ⟨r,hr,v,vr,rfl⟩⟩

theorem Co_run_d.protect_l (hZF : M.Models ZF) {ω η T H g Q A Y : M.Domain}
    (hω : M.IsOmega ω) (run : Co_run_d I ω η T H g Q) (union : M.IsUnionOf Y A)
    (read : ∀ X, M.mem X A ↔ ∃ (i r : M.Domain) (v : Fin 3 → M.Domain),
      M.PairMember I i r g ∧ Rt_tuple_d v r ∧ v 1 = X)
    {i r : M.Domain} {v : Fin 3 → M.Domain} (hr : M.PairMember I i r g) (vr : Rt_tuple_d v r) :
    M.MemberSubset (v 1) Y ∧ ∀ x, M.mem x (v 2) → (M.mem x Y ↔ M.mem x (v 1)) := by
  have into : M.MemberSubset (v 1) Y := fun x hx => (union x).mpr ⟨v 1,(read _).mpr ⟨i,r,v,hr,vr,rfl⟩,hx⟩
  refine ⟨into,fun x hx => ⟨fun hY => ?_,into x⟩⟩
  obtain ⟨X,hX,hxX⟩ := (union x).mp hY
  obtain ⟨j,s,w,hs,ws,rfl⟩ := (read X).mp hX
  rcases (hω.isOrdinal (ZF.modelsKP hZF)).wellOrder.linear.compare i (run.function.input_mem_of_pairMember hr)
    j (run.function.input_mem_of_pairMember hs) with eq | ij | ji
  · have eq := hZF.1.eq_of_same_members i j eq
    subst j
    obtain rfl := run.function.1.2 i r s hr hs
    exact rt_tuple_inj_l ws vr ▸ hxX
  · exact ((run.keep_l I hZF hω ij hr hs vr ws).2.2 x hx).mp hxX
  · exact (run.keep_l I hZF hω ji hs hr ws vr).1 x hxX

/-- 整段冻结同时排除后来新增的旧塔任务，并保持其见证的全部支撑迹。 -/
theorem Co_run_d.capture_l (hZF : M.Models ZF) {ω η T H g Q A Y : M.Domain}
    (hω : M.IsOmega ω) (run : Co_run_d I ω η T H g Q) (union : M.IsUnionOf Y A)
    (read : ∀ X, M.mem X A ↔ ∃ (i r : M.Domain) (v : Fin 3 → M.Domain),
      M.PairMember I i r g ∧ Rt_tuple_d v r ∧ v 1 = X)
    {L i δ V D : M.Domain} (fn : M.IsSetFunctionFromTo I η ω L) (eδ : M.PairMember I i δ η)
    (rank : V_d I δ V) (hD : M.mem D Y) (subD : M.MemberSubset D V) (dense : Ct_predense_d I ω V D) :
    Ch_capture_d D Y := by
  have hi := fn.input_mem_of_pairMember eδ
  obtain ⟨j,succ,hj⟩ := hω.1.2 i hi
  obtain ⟨r,_,hr⟩ := run.function.2.2 i hi
  obtain ⟨s,_,hs⟩ := run.function.2.2 j hj
  obtain ⟨v,vr,_⟩ := run.state i r hr
  obtain ⟨w,ws,_⟩ := run.state j s hs
  obtain ⟨_,_,_,_,δ',V',eδ',rank',power,capture⟩ := run.link i j r s v w succ hr hs vr ws
  change M.PairMember I (v 0) δ' η at eδ'
  rw [run.index_l I hZF hω hr vr] at eδ'
  obtain rfl := fn.1.2 i δ' δ eδ' eδ
  obtain rfl := ZF.v_unique_l I hZF rank' rank
  obtain ⟨into,trace⟩ := run.protect_l I hZF hω union read hs ws
  obtain ⟨b,hbD,hbX,t,ht,hit⟩ := capture D ((trace D ((power D).mpr subD)).mp hD) subD dense
  have vt := v_transitive_l I rank
  have low : ∀ z, M.mem z b → ∀ x, M.mem x z → M.mem x (w 2) := fun z hz x hx =>
    (power x).mpr (vt x (vt z (vt b (subD b hbD) z hz) x hx))
  exact ⟨b,hbD,into b hbX,t,ht,fun x hx => into x (hit.1 x hx),hit.2.1,
    fun z hz x hx hxY => hit.2.2 z hz x hx ((trace x (low z hz x hx)).mp hxY)⟩

end YesMetaZFC.SetTheory.Stationary

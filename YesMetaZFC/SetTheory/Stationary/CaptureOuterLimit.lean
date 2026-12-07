import YesMetaZFC.SetTheory.Stationary.CaptureOuterStep
import YesMetaZFC.SetTheory.Stationary.CaptureUnion

section _merged_0_CaptureOuterChain
/-! # SH14 外层的内部 ω 序列 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

structure Co_run_d (ω η T H g Q : M.Domain) : Prop where
  function : M.IsSetFunctionFromTo I g ω Q
  state : ∀ i r, M.PairMember I i r g → ∃ v : Fin 3 → M.Domain, Rt_tuple_d v r ∧ Co_state_d I ω η T H v
  link : ∀ i j r s (v w : Fin 3 → M.Domain), M.SuccessorOf j i →
    M.PairMember I i r g → M.PairMember I j s g → Rt_tuple_d v r → Rt_tuple_d w s → Co_link_d I ω η v w
  first : ∀ i r (v : Fin 3 → M.Domain), (∀ x, ¬ M.mem x i) →
    M.PairMember I i r g → Rt_tuple_d v r → v 0 = i

private set_predicate Co_code_d / co_code_m (ω η T H r) in M using I :=
  ⟪∃ v : 3, rt_tuple_sat_l(v, r) ∧ co_state_sat_l(ω, η, T, H, v)⟫

@[simp] private theorem co_code_closed_l {n} (ω η T H r : Term n)
    (hw : ω.freeSupport = []) (he : η.freeSupport = []) (ht : T.freeSupport = [])
    (hh : H.freeSupport = []) (hr : r.freeSupport = []) :
    (co_code_m (𝒞 := 𝒞) ω η T H r).FreeClosed :=
  co_code_m_freeClosed ω η T H r hw he ht hh hr

private set_predicate Co_edge_fields_d / co_edge_m (ω η r s) in M using I satisfies co_edge_read_l :=
  ⟪∃ v : 6, rt_tuple_sat_l(selectₛ(v, fun (i : Fin 3) => i.castAdd 3), r) ∧ rt_tuple_sat_l(selectₛ(v, fun (i : Fin 3) => Fin.natAdd 3 i), s) ∧
    co_link_sat_l(ω, η, selectₛ(v, fun (i : Fin 3) => i.castAdd 3), selectₛ(v, fun (i : Fin 3) => Fin.natAdd 3 i))⟫

@[simp] private theorem co_edge_closed_l {n} (ω η r s : Term n)
    (hw : ω.freeSupport = []) (he : η.freeSupport = [])
    (hr : r.freeSupport = []) (hs : s.freeSupport = []) :
    (co_edge_m (𝒞 := 𝒞) ω η r s).FreeClosed :=
  co_edge_m_freeClosed ω η r s hw he hr hs

private theorem co_edge_sat_l (hE : Extensional M) {n} (ρ : Env M n) (ω η r s : Term n) :
    Formula.satisfies ρ (co_edge_m (𝒞 := 𝒞) ω η r s) ↔
      ∃ v w : Fin 3 → M.Domain, Rt_tuple_d v (r.eval ρ) ∧ Rt_tuple_d w (s.eval ρ) ∧
        Co_link_d I (ω.eval ρ) (η.eval ρ) v w := by
  rw [co_edge_read_l I hE, Co_edge_fields_d]
  constructor
  · rintro ⟨v,left,right,link⟩
    exact ⟨(fun i => v (i.castAdd 3)),(fun i => v (i.natAdd 3)),left,right,link⟩
  · rintro ⟨v,w,left,right,link⟩
    refine ⟨Fin.addCases (m := 3) (n := 3) (motive := fun _ => M.Domain) v w,?_,?_,?_⟩
    · simpa only [Fin.addCases_left] using left
    · simpa only [Fin.addCases_right] using right
    · simpa only [Fin.addCases_left,Fin.addCases_right] using link

section Actual
variable (hZFC : M.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l hZFC
local_alias "𝕀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω χ H η L T B : M.Domain}
  (hω : M.IsOmega ω)
  (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ)
  (above : M.mem ω χ) (hH : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ H)
include hω regular above hH

theorem co_code_mem_l {v : Fin 3 → M.Domain} {r : M.Domain}
    (state : Co_state_d 𝕀 ω η T H v) (tuple : Rt_tuple_d v r) : M.mem r H := by
  obtain_dep ⟨hn,elementary,count,hw,_,_,ha,_⟩ := state
  have sub := elementary.subset_l 𝕀
  have hX := ZFC.h_small_closed_l 𝕀 hZFC hω regular above hH sub above count
  have hnH := ZF.h_transitive_l 𝕀 Z₀ hH ω (sub _ hw) _ hn
  obtain_dep ⟨q,pair,t,tail,last⟩ := tuple
  exact ZFC.h_kpair_l hZFC hω regular above hH pair hnH
    (ZFC.h_kpair_l hZFC hω regular above hH tail hX (last ▸ sub _ ha))

/-- 外层后继消费已经完成的内层定理，实际依赖选择构成第二条内部 ω 链。 -/
theorem co_sequence_l
    (fn : M.IsSetFunctionFromTo 𝕀 η ω L) (table : M.IsSetFunctionFromTo 𝕀 T ω B)
    (data : ∀ i δ r, Rd_entry_d i δ η → Rd_entry_d i r T → Co_package_d 𝕀 ω δ r)
    (increasing : ∀ i j δ ε, M.SuccessorOf j i → Rd_entry_d i δ η → Rd_entry_d j ε η → M.mem δ ε)
    {v₀ : Fin 3 → M.Domain} (initial : Co_state_d 𝕀 ω η T H v₀) (empty : ∀ x, ¬ M.mem x (v₀ 0)) :
    ∃ Q g r₀, Rt_tuple_d v₀ r₀ ∧ Co_run_d 𝕀 ω η T H g Q ∧ Rd_entry_d (v₀ 0) r₀ g := by
  let φ : UnarySchema 4 := { code := closedₛ co_code_m (𝒞 := kpair_convention_l) (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest }
  let ρ : Env M 4 := ⟨fun i => [ω,η,T,H].get i,fun _ => ω⟩
  have read r : φ.denote ρ r ↔ ∃ v : Fin 3 → M.Domain, Rt_tuple_d v r ∧ Co_state_d 𝕀 ω η T H v :=
    readₛ co_code_sat_l 𝕀 Z₀.1 ..
  obtain_dep ⟨Q,member⟩ := ZF.separation_exists_d Z₀ φ ρ H
  have code r : M.mem r Q ↔ ∃ v : Fin 3 → M.Domain, Rt_tuple_d v r ∧ Co_state_d 𝕀 ω η T H v := by
    refine (member r).trans ?_
    change M.mem r H ∧ φ.denote ρ r ↔ _
    rw [read]
    exact ⟨And.right,fun ⟨v,t,s⟩ => ⟨co_code_mem_l hZFC hω regular above hH s t,v,t,s⟩⟩
  let ψ : BinarySchema 2 := { code := closedₛ co_edge_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 3) (.bound 1) .newest }
  let ρ' : Env M 2 := ⟨fun i => [ω,η].get i,fun _ => ω⟩
  have edge r s : ψ.denote ρ' r s ↔ ∃ v w : Fin 3 → M.Domain,
      Rt_tuple_d v r ∧ Rt_tuple_d w s ∧ Co_link_d 𝕀 ω η v w := readₛ co_edge_sat_l 𝕀 Z₀.1 ..
  obtain_dep ⟨E,step,total⟩ := ZFC.uniformize_formula_l 𝕀 hZFC ψ ρ' (X := Q) (Y := Q) (by
    intro r hr
    obtain_dep ⟨v,tuple,state⟩ := (code r).mp hr
    obtain_dep ⟨w,state',link⟩ := co_advance_l hZFC hω regular above hH fn table data increasing state
    obtain_dep ⟨s,tuple'⟩ := rt_tuple_exists_l (ZF.modelsKP Z₀) w
    exact ⟨s,(code s).mpr ⟨w,tuple',state'⟩,(edge r s).mpr ⟨v,w,tuple,tuple',link⟩⟩)
  obtain ⟨r₀,tuple₀⟩ := rt_tuple_exists_l (ZF.modelsKP Z₀) v₀
  obtain_dep ⟨g,graph,zero,next⟩ := ZFC.iterate_l 𝕀 Z₀ hω step ((code r₀).mpr ⟨v₀,tuple₀,initial⟩)
  refine_pack ⟨Q,g,r₀,tuple₀,⟨graph,fun _ _ hr => (code _).mp (graph.output_mem_of_pairMember hr),?_,?_⟩,
    zero (v₀ 0) empty⟩
  · intro i j r s v w succ hr hs vr ws
    obtain_dep ⟨v',w',vr',ws',link⟩ := (edge r s).mp (total r s (next i j r s succ hr hs))
    obtain rfl := rt_tuple_inj_l vr' vr
    obtain rfl := rt_tuple_inj_l ws' ws
    exact link
  · intro i r v hi hr vr
    have eq := graph.1.2 i r r₀ hr (zero i hi)
    subst r
    obtain rfl := rt_tuple_inj_l tuple₀ vr
    exact Z₀.1.eq_of_same_members _ _ (fun x => ⟨fun h => (empty x h).elim,fun h => (hi x h).elim⟩)

end Actual
end YesMetaZFC.SetTheory.Stationary
end _merged_0_CaptureOuterChain

section _merged_1_CaptureOuterLimit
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
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,Internal.rt_tuple_closed_l]] .forallE (.imp (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 2))
      (rb_exists_m (n := 3) (.conj (rt_tuple_m (fun k : Fin 3 => .bound (k.castAdd 3)) (.bound 3))
        (Formula.extensionalEq (.bound 0) (.bound 4))))) }
  let P j := ∀ s, M.PairMember I j s g → ∃ w : Fin 3 → M.Domain, Rt_tuple_d w s ∧ w 0 = j
  have sat j : φ.denote ρ j ↔ P j := by
    simp only [φ,P,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      Formula.satisfies_orderedPairMem_iff I,rb_exists_sat_l,Formula.satisfies_conj_iff,
      rt_tuple_sat_l hZF.1,Formula.satisfies_extensionalEq_iff_eq hZF.1,
      Definitional.Term.eval,Fin.addCases_left]
    rfl
  have index : ∀ j, M.mem j ω → P j := by
    apply hω.induction P
    · obtain_dep ⟨S,sep⟩ := ZF.separation_exists_d hZF φ ρ ω
      exact ⟨S,fun j => (sep j).trans (and_congr_right fun _ => sat j)⟩
    · intro o empty s hs
      obtain_dep ⟨w,ws,_⟩ := run.state o s hs
      exact ⟨w,ws,run.first o s w empty hs ws⟩
    · intro j hj ih k succ s hs
      obtain_dep ⟨r,_,hr⟩ := run.function.2.2 j hj
      obtain_dep ⟨v,vr,index⟩ := ih r hr
      obtain_dep ⟨w,ws,_⟩ := run.state k s hs
      have step := (run.link j k r s v w succ hr hs vr ws).1
      change M.SuccessorOf (w 0) (v 0) at step
      rw [index] at step
      exact ⟨w,ws,step.eq hZF.1 succ⟩
  obtain_dep ⟨w,wr,index⟩ := index i (run.function.input_mem_of_pairMember hr) r hr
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
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,Internal.rt_tuple_closed_l,a,b]] rb_exists_m (n := 3) (rb_exists_m (n := 3)
      (.conj (rt_tuple_m a (.bound 7)) (.conj (rt_tuple_m b (.bound 6)) (co_keep_m a b)))) }
  have sat r s : φ.denote ρ r s ↔ ∃ v w : Fin 3 → M.Domain, Rt_tuple_d v r ∧ Rt_tuple_d w s ∧ Co_keep_d v w := by
    simp only [φ,schema_eval,rb_exists_sat_l,Formula.satisfies_conj_iff,rt_tuple_sat_l hZF.1,
      co_keep_sat_l,a,b,Definitional.Term.eval,Fin.addCases_left,Fin.addCases_right]
    rfl
  have trans r s t (_ : M.mem r Q) (_ : M.mem s Q) (_ : M.mem t Q)
      (rs : φ.denote ρ r s) (st : φ.denote ρ s t) : φ.denote ρ r t := by
    obtain_dep ⟨v,w,vr,ws,X₁,a₁,trace₁⟩ := (sat r s).mp rs
    obtain_dep ⟨w',u,ws',ut,X₂,a₂,trace₂⟩ := (sat s t).mp st
    obtain rfl := rt_tuple_inj_l ws' ws
    exact (sat r t).mpr ⟨v,u,vr,ut,fun x hx => X₂ x (X₁ x hx),
      fun x hx => a₂ x (a₁ x hx),fun x hx => (trace₂ x (a₁ x hx)).trans (trace₁ x hx)⟩
  have step i j r s (succ : M.SuccessorOf j i) (hr : M.PairMember I i r g) (hs : M.PairMember I j s g) :
      φ.denote ρ r s := by
    obtain_dep ⟨v,vr,_⟩ := run.state i r hr
    obtain_dep ⟨w,ws,_⟩ := run.state j s hs
    obtain_dep ⟨_,sub,ap,trace,_⟩ := run.link i j r s v w succ hr hs vr ws
    exact (sat r s).mpr ⟨v,w,vr,ws,sub,ap,trace⟩
  obtain_dep ⟨v',w',vr',ws',keep⟩ := (sat r s).mp (ZF.rel_chain_l I hZF φ ρ hω run.function trans step i j r s ij hr hs)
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
    obtain_dep ⟨w,pack,data⟩ := run.state i r hr
    exact rt_tuple_inj_l pack tuple ▸ data
  obtain_dep ⟨P,power⟩ := ZF.exists_powerSet Z H
  obtain_dep ⟨E,fn₀,entry⟩ := rt_coordinate_l Z (1 : Fin 3) (fn0_of_function_l (ZF.modelsKP Z) run.function)
    (fun i r hr => (run.state i r hr).imp fun v h => h.1)
    (fun i r v hr tuple => (power (v 1)).mpr ((state hr tuple).2.1.subset_l J))
  have decode {i X} (edge : Rd_entry_d i X E) : ∃ r, ∃ v : Fin 3 → M.Domain,
      Rd_entry_d i r g ∧ Rt_tuple_d v r ∧ v 1 = X := by
    obtain_dep ⟨r,hr,v,pack,eq⟩ := (entry i X).mp edge
    exact ⟨r,v,hr,pack,eq⟩
  obtain_dep ⟨A,Y,range,union,elem,count⟩ := bh_chain_union_l J hZFC hω (fn0_function_l (ZF.modelsKP Z) fn₀) (by
    intro i X edge
    obtain_dep ⟨r,v,hr,pack,rfl⟩ := decode edge
    exact ⟨(state hr pack).2.1,(state hr pack).2.2.1⟩) (by
      intro i j X W ij hi hj
      obtain_dep ⟨r,v,hr,vr,rfl⟩ := decode hi
      obtain_dep ⟨s,w,hs,ws,rfl⟩ := decode hj
      exact (run.keep_l J Z hω ij hr hs vr ws).1)
  refine_pack ⟨A,Y,union,fun X => (range X).trans ?_,elem,count⟩
  constructor
  · rintro ⟨i,edge⟩
    obtain_dep ⟨r,v,hr,vr,eq⟩ := decode edge
    exact_pack ⟨i,r,v,hr,vr,eq⟩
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
  obtain_dep ⟨X,hX,hxX⟩ := (union x).mp hY
  obtain_dep ⟨j,s,w,hs,ws,rfl⟩ := (read X).mp hX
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
  obtain_dep ⟨j,succ,hj⟩ := hω.1.2 i hi
  obtain_dep ⟨r,_,hr⟩ := run.function.2.2 i hi
  obtain_dep ⟨s,_,hs⟩ := run.function.2.2 j hj
  obtain_dep ⟨v,vr,_⟩ := run.state i r hr
  obtain_dep ⟨w,ws,_⟩ := run.state j s hs
  obtain_dep ⟨_,_,_,_,δ',V',eδ',rank',power,capture⟩ := run.link i j r s v w succ hr hs vr ws
  change M.PairMember I (v 0) δ' η at eδ'
  rw [run.index_l I hZF hω hr vr] at eδ'
  obtain rfl := fn.1.2 i δ' δ eδ' eδ
  obtain rfl := ZF.v_unique_l I hZF rank' rank
  obtain_dep ⟨into,trace⟩ := run.protect_l I hZF hω union read hs ws
  obtain_dep ⟨b,hbD,hbX,t,ht,hit⟩ := capture D ((trace D ((power D).mpr subD)).mp hD) subD dense
  have vt := v_transitive_l I rank
  have low : ∀ z, M.mem z b → ∀ x, M.mem x z → M.mem x (w 2) := fun z hz x hx =>
    (power x).mpr (vt x (vt z (vt b (subD b hbD) z hz) x hx))
  exact_pack ⟨b,hbD,into b hbX,t,ht,fun x hx => into x (hit.1 x hx),hit.2.1,
    fun z hz x hx hxY => hit.2.2 z hz x hx ((trace x (low z hz x hx)).mp hxY)⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_1_CaptureOuterLimit

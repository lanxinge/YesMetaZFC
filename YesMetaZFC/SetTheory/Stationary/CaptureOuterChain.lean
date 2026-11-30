import YesMetaZFC.SetTheory.Stationary.CaptureOuterStep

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
local notation "Z₀" => ZFC.models_zf_l hZFC
local notation "𝕀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω χ H η L T B : M.Domain}
  (hω : M.IsOmega ω)
  (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ)
  (above : M.mem ω χ) (hH : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ H)
include hω regular above hH

theorem co_code_mem_l {v : Fin 3 → M.Domain} {r : M.Domain}
    (state : Co_state_d 𝕀 ω η T H v) (tuple : Rt_tuple_d v r) : M.mem r H := by
  obtain ⟨hn,elementary,count,hw,_,_,ha,_⟩ := state
  have sub := elementary.subset_l 𝕀
  have hX := ZFC.h_small_closed_l 𝕀 hZFC hω regular above hH sub above count
  have hnH := ZF.h_transitive_l 𝕀 Z₀ hH ω (sub _ hw) _ hn
  obtain ⟨q,pair,t,tail,last⟩ := tuple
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
  obtain ⟨Q,member⟩ := ZF.separation_exists_d Z₀ φ ρ H
  have code r : M.mem r Q ↔ ∃ v : Fin 3 → M.Domain, Rt_tuple_d v r ∧ Co_state_d 𝕀 ω η T H v := by
    refine (member r).trans ?_
    change M.mem r H ∧ φ.denote ρ r ↔ _
    rw [read]
    exact ⟨And.right,fun ⟨v,t,s⟩ => ⟨co_code_mem_l hZFC hω regular above hH s t,v,t,s⟩⟩
  let ψ : BinarySchema 2 := { code := closedₛ co_edge_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 3) (.bound 1) .newest }
  let ρ' : Env M 2 := ⟨fun i => [ω,η].get i,fun _ => ω⟩
  have edge r s : ψ.denote ρ' r s ↔ ∃ v w : Fin 3 → M.Domain,
      Rt_tuple_d v r ∧ Rt_tuple_d w s ∧ Co_link_d 𝕀 ω η v w := readₛ co_edge_sat_l 𝕀 Z₀.1 ..
  obtain ⟨E,step,total⟩ := ZFC.uniformize_formula_l 𝕀 hZFC ψ ρ' (X := Q) (Y := Q) (by
    intro r hr
    obtain ⟨v,tuple,state⟩ := (code r).mp hr
    obtain ⟨w,state',link⟩ := co_advance_l hZFC hω regular above hH fn table data increasing state
    obtain ⟨s,tuple'⟩ := rt_tuple_exists_l (ZF.modelsKP Z₀) w
    exact ⟨s,(code s).mpr ⟨w,tuple',state'⟩,(edge r s).mpr ⟨v,w,tuple,tuple',link⟩⟩)
  obtain ⟨r₀,tuple₀⟩ := rt_tuple_exists_l (ZF.modelsKP Z₀) v₀
  obtain ⟨g,graph,zero,next⟩ := ZFC.iterate_l 𝕀 Z₀ hω step ((code r₀).mpr ⟨v₀,tuple₀,initial⟩)
  refine ⟨Q,g,r₀,tuple₀,⟨graph,fun _ _ hr => (code _).mp (graph.output_mem_of_pairMember hr),?_,?_⟩,
    zero (v₀ 0) empty⟩
  · intro i j r s v w succ hr hs vr ws
    obtain ⟨v',w',vr',ws',link⟩ := (edge r s).mp (total r s (next i j r s succ hr hs))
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

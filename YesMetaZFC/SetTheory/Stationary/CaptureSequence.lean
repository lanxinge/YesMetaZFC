import YesMetaZFC.SetTheory.Stationary.CaptureState

/-! # 捕获状态的内部依赖选择序列

可数壳和可数枚举表实际属于正则 Hχ，故全部状态由 Hχ 分离成集合。
反射选择图给出的后继在这个集合上全定义；原 ZFC 的选择与内部递归产生整条 ω 链。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Cs_code_d / cs_code_m (ω V H F r) in M using I :=
  ⟪∃ v : 4, rt_tuple_sat_l(v, r) ∧ cs_state_sat_l(ω, V, H, F, v)⟫

@[simp] theorem cs_code_closed_l {n} (ω V H F r : Term n)
    (hw : ω.freeSupport = []) (hv : V.freeSupport = []) (hh : H.freeSupport = [])
    (hf : F.freeSupport = []) (hr : r.freeSupport = []) :
    (cs_code_m (𝒞 := 𝒞) ω V H F r).FreeClosed :=
  cs_code_m_freeClosed ω V H F r hw hv hh hf hr

set_predicate Cs_edge_fields_d / cs_edge_m (ω V r s) in M using I satisfies cs_edge_read_l :=
  ⟪∃ v : 8, rt_tuple_sat_l(selectₛ(v, fun (i : Fin 4) => i.castAdd 4), r) ∧ rt_tuple_sat_l(selectₛ(v, fun (i : Fin 4) => Fin.natAdd 4 i), s) ∧
    cs_link_sat_l(ω, V, selectₛ(v, fun (i : Fin 4) => i.castAdd 4), selectₛ(v, fun (i : Fin 4) => Fin.natAdd 4 i))⟫

@[simp] theorem cs_edge_closed_l {n} (ω V r s : Term n)
    (hw : ω.freeSupport = []) (hv : V.freeSupport = [])
    (hr : r.freeSupport = []) (hs : s.freeSupport = []) :
    (cs_edge_m (𝒞 := 𝒞) ω V r s).FreeClosed :=
  cs_edge_m_freeClosed ω V r s hw hv hr hs

theorem cs_edge_sat_l (hE : Extensional M) {n} (ρ : Env M n) (ω V r s : Term n) :
    Formula.satisfies ρ (cs_edge_m (𝒞 := 𝒞) ω V r s) ↔
      ∃ v w : Fin 4 → M.Domain, Rt_tuple_d v (r.eval ρ) ∧ Rt_tuple_d w (s.eval ρ) ∧
        Cs_link_d I (ω.eval ρ) (V.eval ρ) v w := by
  rw [cs_edge_read_l I hE, Cs_edge_fields_d]
  constructor
  · rintro ⟨v,left,right,link⟩
    exact ⟨(fun i => v (i.castAdd 4)),(fun i => v (i.natAdd 4)),left,right,link⟩
  · rintro ⟨v,w,left,right,link⟩
    refine ⟨Fin.addCases (m := 4) (n := 4) (motive := fun _ => M.Domain) v w,?_,?_,?_⟩
    · simpa only [Fin.addCases_left] using left
    · simpa only [Fin.addCases_right] using right
    · simpa only [Fin.addCases_left,Fin.addCases_right] using link

section Actual
variable (hZFC : M.Models ZFC)
local notation "Z₀" => ZFC.models_zf_l hZFC
local notation "𝕀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω χ H δ V A B F : M.Domain}
  (hω : M.IsOmega ω)
  (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ)
  (above : M.mem ω χ) (hH : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ H)

include hω regular above hH in
/-- 状态并非额外大类；每个四元组的真实集合码都属于同一个 Hχ。 -/
theorem cs_code_mem_l {v : Fin 4 → M.Domain} {r : M.Domain}
    (state : Cs_state_d 𝕀 ω V H F v) (tuple : Rt_tuple_d v r) : M.mem r H := by
  obtain ⟨elementary,count,hw,_,ha,_,table,_⟩ := state
  have sub := elementary.subset_l 𝕀
  have trans := ZF.h_transitive_l 𝕀 Z₀ hH
  have hX := ZFC.h_small_closed_l 𝕀 hZFC hω regular above hH sub above count
  have hωH := sub ω hw
  have hd := trans ω hωH (v 0) table.1
  obtain ⟨P,product,fn⟩ := table.2
  have hP := ZFC.h_product_l hZFC hω regular above hH hd hωH product
  have fnH : M.IsSetFunctionFromTo 𝕀 (v 3) P H :=
    ⟨fn.1,fn.2.1,fun p hp => (fn.2.2 p hp).imp fun y hy => ⟨sub y hy.1,hy.2⟩⟩
  have hJ := ZFC.h_function_l hZFC hω regular above hH hP fnH
  obtain ⟨q,pair₀,t,pair₁,u,pair₂,last⟩ := tuple
  have hu : M.mem u H := last ▸ hJ
  exact ZFC.h_kpair_l hZFC hω regular above hH pair₀ hd
    (ZFC.h_kpair_l hZFC hω regular above hH pair₁ hX
      (ZFC.h_kpair_l hZFC hω regular above hH pair₂ (sub _ ha) hu))

include hω regular above hH in
/-- 全部状态、全定义后继和初值都在背景内构造，输出沿内部 ω 的真实函数图。 -/
theorem cs_sequence_l
    (limit : M.IsLimitOrdinal δ) (rank : V_d 𝕀 δ V)
    (fn : M.IsSetFunctionFromTo 𝕀 F A B)
    (ready : ∀ D a p, M.MemberSubset D V → M.mem a V → Ct_predense_d 𝕀 ω V D → KPair_d M p D a → M.mem p A)
    (select : ∀ D a p r, KPair_d M p D a → Rd_entry_d p r F → Cp_reply_d 𝕀 ω δ D a r)
    {v₀ : Fin 4 → M.Domain} (initial : Cs_state_d 𝕀 ω V H F v₀) :
    ∃ Q g r₀, Rt_tuple_d v₀ r₀ ∧ M.IsSetFunctionFromTo 𝕀 g ω Q ∧
      (∀ i, (∀ x, ¬ M.mem x i) → Rd_entry_d i r₀ g) ∧
      (∀ i r, Rd_entry_d i r g → ∃ v : Fin 4 → M.Domain, Rt_tuple_d v r ∧ Cs_state_d 𝕀 ω V H F v) ∧
      ∀ i j r s (v w : Fin 4 → M.Domain), M.SuccessorOf j i → Rd_entry_d i r g → Rd_entry_d j s g →
        Rt_tuple_d v r → Rt_tuple_d w s → Cs_link_d 𝕀 ω V v w := by
  let φ : UnarySchema 4 := { code := closedₛ cs_code_m (𝒞 := kpair_convention_l) (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest }
  let ρ : Env M 4 := ⟨fun i => [ω,V,H,F].get i,fun _ => ω⟩
  have read r : φ.denote ρ r ↔ ∃ v : Fin 4 → M.Domain, Rt_tuple_d v r ∧ Cs_state_d 𝕀 ω V H F v :=
    readₛ cs_code_sat_l 𝕀 Z₀.1 ..
  obtain ⟨Q,member⟩ := ZF.separation_exists_d Z₀ φ ρ H
  have code r : M.mem r Q ↔ ∃ v : Fin 4 → M.Domain, Rt_tuple_d v r ∧ Cs_state_d 𝕀 ω V H F v := by
    refine (member r).trans ?_
    change M.mem r H ∧ φ.denote ρ r ↔ _
    rw [read]
    exact ⟨And.right,fun ⟨v,t,s⟩ => ⟨cs_code_mem_l hZFC hω regular above hH s t,v,t,s⟩⟩
  let ψ : BinarySchema 2 := { code := closedₛ cs_edge_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 3) (.bound 1) .newest }
  let η : Env M 2 := ⟨fun i => [ω,V].get i,fun _ => ω⟩
  have edge r s : ψ.denote η r s ↔ ∃ v w : Fin 4 → M.Domain,
      Rt_tuple_d v r ∧ Rt_tuple_d w s ∧ Cs_link_d 𝕀 ω V v w := readₛ cs_edge_sat_l 𝕀 Z₀.1 ..
  obtain ⟨T,step,total⟩ := ZFC.uniformize_formula_l 𝕀 hZFC ψ η (X := Q) (Y := Q) (by
    intro r hr
    obtain ⟨v,tuple,state⟩ := (code r).mp hr
    obtain ⟨w,state',link⟩ := cs_advance_l hZFC hω regular above hH limit rank fn ready select state
    obtain ⟨s,tuple'⟩ := rt_tuple_exists_l (ZF.modelsKP Z₀) w
    exact ⟨s,(code s).mpr ⟨w,tuple',state'⟩,(edge r s).mpr ⟨v,w,tuple,tuple',link⟩⟩)
  obtain ⟨r₀,tuple₀⟩ := rt_tuple_exists_l (ZF.modelsKP Z₀) v₀
  obtain ⟨g,graph,zero,next⟩ := ZFC.iterate_l 𝕀 Z₀ hω step ((code r₀).mpr ⟨v₀,tuple₀,initial⟩)
  refine ⟨Q,g,r₀,tuple₀,graph,zero,fun _ _ h => (code _).mp (graph.output_mem_of_pairMember h),?_⟩
  intro i j r s v w succ hr hs vr ws
  obtain ⟨v',w',vr',ws',link⟩ := (edge r s).mp (total r s (next i j r s succ hr hs))
  obtain rfl := rt_tuple_inj_l vr' vr
  obtain rfl := rt_tuple_inj_l ws' ws
  exact link

end Actual
end YesMetaZFC.SetTheory.Stationary

import YesMetaZFC.SetTheory.CumulativeFunction
import YesMetaZFC.SetTheory.Card.FiniteOrdinal

/-! # 极限秩层中的内部有限函数闭包

把实际函数值的秩组成有限序数集，再取严格公共界。长度取自模型自己的 ω，
因此非标准有限列同样封闭；不要求极限秩层具有不可数共尾度。
-/
namespace YesMetaZFC.SetTheory.ZF
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "Q" => kp_pair_l (modelsKP hZF)

theoremₛ v_finite_function_of_mem_l {ω η Y n F} (hω : M.IsOmega ω)
    (hη : M.IsLimitOrdinal η) (hY : V_d Q η Y) (hnY : M.mem n Y) (hn : M.mem n ω)
    (hf : M.IsSetFunctionFromTo Q F n Y) :
    ∃ C, M.mem C Y ∧ M.IsSetFunctionFromTo Q F n C ∧ M.mem F Y := by
  obtainₛ G, hg, graph := ⟪i ∈ n ↦ α ∈ η | ∃ x ∈ Y, Rd_entry_d(i, x, F) ∧ Rk_d(x, α)⟫ using Q
  case total =>
    intro i hi
    obtain_dep ⟨x, hx, hix⟩ := hf.2.2 i hi
    obtain ⟨α, hα⟩ := rk_exists_l Q hZF x
    exact ⟨α, ⟨x, hx, hix, hα⟩⟩
  case unique =>
    intro i _ α β ha hb
    obtain_dep ⟨x, _, hix, ha⟩ := ha
    obtain_dep ⟨y, _, hiy, hb⟩ := hb
    exact rk_unique_l Q hZF.1 ha (hf.1.2 i y x hiy hix ▸ hb)
  case bound =>
    intro i α _ h
    obtain_dep ⟨x, hx, _, hα⟩ := h
    balance [Iff.mp, rk_mem_l]
  obtainₛ S, range := ⟪ranₛ(G)⟫
  have gs : M.IsSetFunctionFromTo Q G n S := ⟨hg.1, hg.2.1,
    fun i hi => (hg.2.2 i hi).imp fun α ha => ⟨(range α).mpr ⟨i, ha.2⟩, ha.2⟩⟩
  have finite : Finite_d Q ω S := ⟨n, hn, ordinal_image_bound_l Q hZF (hω.members_areOrdinals (ZF.modelsKP hZF) n hn)
    (exists_inclusionInjection hZF Q (source := n) (fun _ h => h)) gs
    (fun α hα => ((range α).mp hα).imp fun i hi => ⟨hg.input_mem_of_pairMember hi, hi⟩)⟩
  have union : M.IsUnionOf η η := fun i => ⟨fun hi => (hη.2.2 i hi).imp fun j hj => ⟨hj.1, hj.2⟩,
    fun ⟨j, hj, hij⟩ => hη.1.transitive j hj i hij⟩
  obtain_dep ⟨ξ, hξ, bound⟩ := finite_union_bound_l Q hZF hω hη.1 union hη.2.1 finite
    (fun α hα => ((range α).mp hα).elim fun _ hi => hg.output_mem_of_pairMember hi)
  obtain_dep ⟨C, hc⟩ := v_exists_l Q hZF (hη.1.mem hξ)
  have hCY := v_mem_l Q hZF hc hY hξ
  have values i x (hx : M.PairMember Q i x F) : M.mem x C := by
    obtain_dep ⟨α, _, hα⟩ := hg.2.2 i (hf.input_mem_of_pairMember hx)
    obtain_dep ⟨y, _, hy, rank⟩ := ((graph i α).mp hα).2
    exact (rk_mem_l Q hZF (hf.1.2 i y x hy hx ▸ rank) hc).mpr (bound α ((range α).mpr ⟨i, hα⟩))
  have fc : M.IsSetFunctionFromTo Q F n C := ⟨hf.1, hf.2.1,
    fun i hi => (hf.2.2 i hi).imp fun x hx => ⟨values i x hx.2, hx.2⟩⟩
  obtain_dep ⟨B, hB, hnB, hcB⟩ := v_joint_bound_l Q hY hnY hCY
  exact ⟨C, hCY, fc, v_relation_mem_l Q hY hη hB fun p hp =>
    (fn0_of_function_l (modelsKP hZF) fc).1 p hp |>.elim fun i hi => hi.2.elim fun x hx =>
      ⟨i, hnB i hi.1, x, hcB x hx.1, hx.2⟩⟩

theoremₛ v_finite_function_l .. (hω hη hY) (hωY : M.mem ω Y) (hn hf) :
    ∃ C, M.mem C Y ∧ M.IsSetFunctionFromTo Q F n C ∧ M.mem F Y := by
  balance [v_finite_function_of_mem_l, v_transitive_l]

end YesMetaZFC.SetTheory.ZF

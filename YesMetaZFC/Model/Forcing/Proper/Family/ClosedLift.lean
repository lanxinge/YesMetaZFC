import YesMetaZFC.Model.Forcing.Proper.Family.Indexed
import YesMetaZFC.Model.Forcing.Proper.Family.ClosedSyntax
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Correspondence

section _merged_0_IndexedLift
/-! # 一个内部小模型在全部成员阶段的泛型提升

从两张共同图切出当前阶段的运算。阶段编号已在 N 中，故切片的闭性自动从
共同图继承；随后直接应用覆盖全部内部公式码的泛型初等性定理。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}} {B R b : M.Domain} {U : M.Domain → Prop}
variable (O : Cond_order_d M B R B) (hZF : M.Models ZF) (hU : Generic_d M B R B U)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))
local_alias "E" => extension_l M hZF B R B U
local_alias "J" => kpair_interpretation_l E (extension_ext_l O hZF hU) (internal_pair_l O hZF hU)

theorem ng_indexed_lift_l {ω δ F G X u w C T S D K L N i q}
    (hb : U b) (hω : M.IsOmega ω) (hu : Name_d M B u) (huN : M.mem u N) (hw : Check_d M b ω w)
    (hC : Scode_d I ω C) (hT : M.IsCartesianProduct I T C ω)
    (hS : Fseq_space_d I ω X S) (hD : M.IsCartesianProduct I D T S)
    (hK : M.IsSetFunctionFromTo I K D X) (hL : M.IsSetFunctionFromTo I L D X)
    (hF : M.IsSetFunction I F) (hG : M.IsSetFunction I G)
    (hk : ∀ p t, Entry_d M p t K → Ng_joint_d I false ω δ F G b X w u p t)
    (hl : ∀ p t, Entry_d M p t L → Ng_joint_d I true ω δ F G b X w u p t)
    (hNX : M.MemberSubset N X) (hKN : Fc_closed_d I ω T K N) (hLN : Fc_closed_d I ω T L N)
    (hi : M.mem i δ) (hiN : M.mem i N) (hB : Entry_d M i B F) (hR : Entry_d M i R G)
    (hm : Mstr_d M B R B N q) (hq : U q) :
    ∃ Y Z v c A d H : (E).Domain,
      (∀ x, x ∈ Y ↔ Ng_mem_d M B R B U X x) ∧ (∀ x, x ∈ Z ↔ Ng_mem_d M B R B U N x) ∧
      (E).IsOmega v ∧ Smem_d J c Y A ∧ Ssub_d J c d Y A Z H ∧ Selem_d J v c d := by
  obtain ⟨μ, hμ⟩ := ng_name_exists_l M hZF B X
  obtain_dep ⟨K', hK', hk', hcK⟩ := ng_joint_slice_l hZF hω hS hD hK hF hG hk hi (hNX i hiN) hB hR hμ
  obtain_dep ⟨L', hL', hl', hcL⟩ := ng_joint_slice_l hZF hω hS hD hL hF hG hl hi (hNX i hiN) hB hR hμ
  exact ng_elementary_l O hZF hU hb hω hu huN hw hμ hC hT hS hD hK' hL' hk' hl'
    hNX (hcK N hiN hKN) (hcL N hiN hLN) hm hq

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_IndexedLift

section _merged_1_ClosedLift
/-! # 对指定闭集 N 的 H(χ) 泛型提升

输入两张实际运算图的闭包证书。提升对这个确定的 N 逐点成立，因而可在整个
交集 club 上复用；不在每个泛型中重新选择地模型小模型。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}} {B R b : M.Domain} {U : M.Domain → Prop}
variable (O : Cond_order_d M B R B) (hZFC : M.Models ZFC) (hU : Generic_d M B R B U)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))
local_alias "E" => extension_l M hZF B R B U
local_alias "J" => kpair_interpretation_l E (extension_ext_l O hZF hU) (internal_pair_l O hZF hU)

theorem ng_closed_lift_l {ω χ H δ F G N w i q} (hb : U b) (hω : M.IsOmega ω)
    (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H) (hBH : M.mem B H)
    (hNX : M.MemberSubset N H) (hn : M.CardinalLessOrEqual I N ω) (hw : Check_d M b ω w)
    (hF : M.IsSetFunction I F) (hG : M.IsSetFunction I G) (hc : Ng_closed_d I ω δ F G b H N w)
    (hi : M.mem i δ) (hiN : M.mem i N) (hiB : Entry_d M i B F) (hiR : Entry_d M i R G)
    (hm : Mstr_d M B R B N q) (hq : U q) :
    ∃ (e : M.Domain → (E).Domain) (Y Z v c T d S : (E).Domain),
      (∀ a t, Check_d M b a t → Qval_d M B R B U t (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ s, M.mem s a ∧ e s = y) ∧ Function.Injective e ∧
      (E).IsRegularCardinal J (e χ) ∧ H_d J (e χ) Y ∧
      (∀ x, x ∈ Y ↔ Ng_mem_d M B R B U H x) ∧ (∀ x, x ∈ Z ↔ Ng_mem_d M B R B U N x) ∧
      (E).IsOmega v ∧ (E).TransitiveSet Y ∧ (E).CardinalLessOrEqual J Z v ∧
      Smem_d J c Y T ∧ Ssub_d J c d Y T Z S ∧ Selem_d J v c d := by
  obtain_dep ⟨u, C, S, T, D, P, Q, ⟨hu, hC, hS, hT, hD, hP, hQ, hp, hq'⟩, huN, hNP, hNQ⟩ := hc
  have hun := name_empty_l M (KP.exists_pair (ZF.modelsKP hZF)) B u hu
  obtain_dep ⟨Y, Z, v, c, T', d, S', hY, hZ, hv, hM', hS', hEl'⟩ :=
    ng_indexed_lift_l O hZF hU hb hω hun huN hw hC hT hS hD hP hQ hF hG hp hq'
      hNX hNP hNQ hi hiN hiB hiR hm hq
  obtain_dep ⟨e, hval, hmem, hinj⟩ := check_map_l O hZF hU hb
  obtain_dep ⟨hreg, hH'⟩ := h_generic_l O hZFC hU hω hχ hωχ hH hBH hb e hinj hmem hval hY
  obtain_dep ⟨Z', v', hZ', hv', hz'⟩ := ng_countable_l O hZF hU hω hn
  have heZ : Z' = Z := (extension_ext_l O hZF hU).eq_of_same_members _ _
    (fun x => (hZ' x).trans (hZ x).symm)
  have hev : v' = v := (extension_ext_l O hZF hU).eq_of_same_members _ _
    (fun x => ⟨hv'.2 v hv.1 x, hv.2 v' hv'.1 x⟩)
  subst Z' v'
  exact_pack ⟨e, Y, Z, v, c, T', d, S', hval, hmem, hinj, hreg, hH', hY, hZ, hv,
    ng_transitive_l O hZF hU (ZF.h_transitive_l I hZF hH) hY, hz', hM', hS', hEl'⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_ClosedLift

import YesMetaZFC.SetTheory.InnerModel.ClassComposition
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SourceProjection

/-! # 含可测基数的内模型

见证给出实际的传递类、所有序数、完整 ZFC 和类内的非主完备超滤。
内模型的内模型是同一背景的内模型。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project LargeCardinal
universe u
variable {M N : Structure.{u}}

def Im_measurable_d (Z : M.Models ZF) : Prop :=
  ∃ (P : Structure.{u}) (e : P.Domain → M.Domain) (C : P.Models ZFC),
    Im_class_d (N := P) Z e ∧ ∃ d, Measurable_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d

theoremₛ Im_measurable_d.up_l {Z : M.Models ZF} {W : N.Models ZF} {e : N.Domain → M.Domain}
    (h : Im_class_d (N := N) Z e) (m : Im_measurable_d W) : Im_measurable_d Z := by
  obtain_dep ⟨P, f, C, g, d, meas⟩ := m
  exact ⟨P, e ∘ f, C, h.comp_l g (ZFC.models_zf_l C), d, meas⟩

end YesMetaZFC.SetTheory.InnerModel

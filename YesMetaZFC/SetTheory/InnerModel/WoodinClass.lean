import YesMetaZFC.SetTheory.InnerModel.ClassComposition
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinInitial

/-! # 含 Woodin 基数的可定义内模型
-/

namespace YesMetaZFC.SetTheory.InnerModel
open LargeCardinal
universe u
variable {M N : Structure.{u}}

/-- 内模型包含全部序数并满足完整 ZFC。Woodin 性按其自身的秩段、
全体谓词与带谓词强嵌入计算。 -/
def Im_woodin_d (Z : M.Models ZF) : Prop :=
  ∃ (P : Structure.{u}) (e : P.Domain → M.Domain) (C : P.Models ZFC),
    Im_class_d (N := P) Z e ∧ ∃ d, Woodin_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d

theoremₛ Im_woodin_d.up_l {Z : M.Models ZF} {W : N.Models ZF} {e : N.Domain → M.Domain}
    (h : Im_class_d (N := N) Z e) (m : Im_woodin_d W) : Im_woodin_d Z := by
  haveₛ⟨P,f,C,g,d,wd⟩ := m
  exact ⟨P,e ∘ f,C,h.comp_l g (ZFC.models_zf_l C),d,wd⟩

end YesMetaZFC.SetTheory.InnerModel

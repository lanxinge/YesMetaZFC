import YesMetaZFC.Model.Arithmetic.RCA0.IdealModel

/-! # RCA₀ 的递归数集 ω 模型

集域的成员资格由正反可枚举的证书表述。其特征函数恰为全递归布尔函数，
所以该模型直接实现图灵理想的 Δ⁰₁ 理解定理。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0
open Logic FirstOrder Logic.Arithmetic.RCA0 Logic.Arithmetic.Recursive
set_option autoImplicit false

noncomputable def rec_model_l : Structure.{0,0,0,0} Logic.Arithmetic.Z2.signature_m :=
  Z2.set_structure_l standard_m RecSet_d RecSet_d.nonempty_m

theoremₛ rec_models_m : Theory.Models rec_model_l theory_m :=
  family_models_m Oracle.recursive_ideal_m Oracle.recursive_family_m

end YesMetaZFC.Model.Arithmetic.RCA0

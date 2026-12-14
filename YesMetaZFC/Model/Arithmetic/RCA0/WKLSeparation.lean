import YesMetaZFC.Model.Arithmetic.RCA0.RecursiveModel
import YesMetaZFC.Model.Arithmetic.ACA0.OmegaTree
import YesMetaZFC.Model.Arithmetic.ACA0.WeakKoenig
import YesMetaZFC.Logic.Arithmetic.Recursive.KleeneTree
import YesMetaZFC.Logic.Arithmetic.Recursive.Decision

/-! # 弱 König 引理独立于 RCA₀

递归 ω 模型包含对角树，其每个有限高度都有分支，但集域无法表示任何无限路径。
正侧取标准 PA 模型的算术可定义集扩张，两侧共用同一个双排序句子。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0
open Logic FirstOrder Logic.Arithmetic.RCA0 Logic.Arithmetic.ACA0.Tree
open Logic.Arithmetic.Recursive ACA0.Tree
set_option autoImplicit false
universe u

theoremₛ rec_not_wkl_m : ¬ wkl_m.TrueIn rec_model_l := by
  let T : Z2.set_l rec_model_l := ⟨KleeneTree.tree_d, KleeneTree.tree_rec_m⟩
  have ht := (omega_inf_m (C := RecSet_d) (hC := RecSet_d.nonempty_m) T).mpr KleeneTree.levels_m
  intro h
  obtain ⟨B, hb⟩ := wkl_iff_m.mp h T ht
  obtain_dep ⟨f, _, hf⟩ := B.property.characteristic_m
  exact KleeneTree.no_rec_path_m B.property hf
    ((omega_path_m (C := RecSet_d) (hC := RecSet_d.nonempty_m) T B f hf).mp hb)

theoremₛ aca_models_wkl0_m {𝒩 : Structure.{0,0,0,u} Logic.Arithmetic.Z2.signature_m}
    (h : Theory.Models 𝒩 Logic.Arithmetic.ACA0.theory_m) : Theory.Models 𝒩 Logic.Arithmetic.WKL0.theory_m :=
  Theory.models_insert.mpr ⟨wkl_models_m h, ACA0.models_rca_m h⟩

theoremₛ wkl_independent_m : (¬ Derives theory_m [] wkl_m) ∧ (¬ Derives theory_m [] (.neg wkl_m)) := by
  constructor
  · intro h
    exact rec_not_wkl_m (h.sound rec_models_m Env.empty (by intro φ hφ; cases hφ))
  · intro h
    have hW := aca_models_wkl0_m (ACA0.models_m pa_models_m)
    have hR : Theory.Models (ACA0.expansion_l standard_m) theory_m := fun φ hφ => hW φ (.inr hφ)
    exact h.sound hR Env.empty (by intro φ hφ; cases hφ) (hW wkl_m (.inl rfl))

end YesMetaZFC.Model.Arithmetic.RCA0

import YesMetaZFC.Logic.Shallow.Bridge

/-!
# 浅嵌入桥接可靠性
-/

namespace YesMetaZFC
namespace Logic
namespace Shallow
namespace FirstOrder

universe u v w x

open _root_.YesMetaZFC.Logic.FirstOrder

theoremₛ term_value_eval_m {σ : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} σ}
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (view : TermView M bound free sort) :
    ∀ env, view.value env = view.deep.eval env :=
  view.sound

theoremₛ formula_sat_iff_m {σ : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} σ}
    {bound free : SortContext σ} (view : FormulaView M bound free) :
    ∀ env, view.prop env ↔ Formula.satisfies env view.deep :=
  view.sound

theoremₛ bridge_sound_m {σ : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} σ} {free : SortContext σ}
    (result : BridgeResult M free) :
    ∀ env, result.prop env ↔ Formula.satisfies env result.deep :=
  result.sound

theoremₛ deep_valid_of_shallow_m ..
    (result)
    (hValid : ∀ env, result.prop env) :
    ∀ env : Env M [] free, Formula.satisfies env result.deep := by
  intro env
  balance [Iff.mp, result.sound, hValid]

theoremₛ shallow_valid_of_deep_m ..
    (result)
    (hValid : ∀ env : Env M [] free,
      Formula.satisfies env result.deep) :
    ∀ env : Env M [] free, result.prop env := by
  intro env
  balance [Iff.mpr, result.sound, hValid]

end FirstOrder
end Shallow
end Logic
end YesMetaZFC

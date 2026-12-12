import YesMetaZFC.Logic.FirstOrder.Metatheory.Quantifier
import YesMetaZFC.Logic.FirstOrder.Derivation.QuantifierBlock

/-!
# 内在类型自由上下文的全称闭包

将自由上下文的全部坐标同时改作绑定坐标，再按原顺序包上量词。
逐变量概括的证明使用 `forall_close_cons`。
-/

namespace YesMetaZFC
namespace Logic
namespace FirstOrder
namespace Metatheory

universe u v w

namespace Formula

variable {σ : Signature.{u,v,w}}

/-- 把参数坐标嵌入量词体，尾部上下文保留原排序。 -/
private noncomputable def block_index {α : Type u} {Γ Δ : List α} {s : α} :
    Variable Γ s → Variable (Γ ++ Δ) s
  | .here => .here
  | .there i => .there (block_index i)

/-- 第一个自由坐标成为最内层量词。 -/
private noncomputable def block_forall (Γ : SortContext σ) {b f : SortContext σ}
    (p : Formula σ (Γ ++ b) f) : Formula σ b f :=
  match Γ with
  | [] => p
  | s :: Γ => block_forall Γ (.forallE s p)

private noncomputable def block_close {Γ : SortContext σ} (p : OpenFormula σ Γ) : Sentence σ :=
  block_forall Γ (p.substituteMapped VariableSubstitution.empty (fun i => .bvar (block_index i)))

/-- 将自由坐标一次搬入绑定上下文，然后由内而外量化。 -/
noncomputable def forall_close : {Γ : SortContext σ} → OpenFormula σ Γ → Sentence σ
  | .nil, p => p
  | .cons _ _, p => block_close p

@[simp] theorem forall_close_nil (p : Sentence σ) : forall_close p = p := rfl

private theorem block_close_eq {Γ : SortContext σ} (p : OpenFormula σ Γ) :
    block_close p = forall_close p := by
  cases Γ with
  | nil =>
    calc
      _ = p.substituteMapped VariableSubstitution.boundId VariableSubstitution.freeId := by
        apply FirstOrder.Formula.substituteMapped_congr <;> intro _ i <;> cases i
      _ = p := FirstOrder.Formula.substituteMapped_id p
  | cons => rfl

@[simp] theorem forall_close_cons {free : SortContext σ} (sort : σ.SortSymbol)
    (body : OpenFormula σ (sort :: free)) :
    forall_close body = forall_close (body.forallFreeTop sort) := by
  refine Eq.trans ?_ (block_close_eq (body.forallFreeTop sort))
  apply congrArg (block_forall free)
  change FirstOrder.Formula.forallE sort _ = FirstOrder.Formula.forallE sort _
  apply congrArg (FirstOrder.Formula.forallE sort)
  simp only [FirstOrder.Formula.abstractFreeTop, Substitution.abstractFreeTop, FirstOrder.Formula.substitute]
  rw [FirstOrder.Formula.substituteMapped_comp]
  apply FirstOrder.Formula.substituteMapped_congr
  · intro _ i; cases i
  · intro _ i; cases i <;> rfl

end Formula

namespace Derives

/-- 空局部上下文中的开放证明可沿自由上下文逐层全称化为闭句。 -/
theorem forall_close_of_derives {σ : Signature.{u, v, w}}
    {T : Theory σ} {free : SortContext σ}
    {body : OpenFormula σ free}
    (hBody : Derives T ([] : Context σ free) body) :
    Derives T ([] : Context σ []) (Formula.forall_close body) := by
  induction free with
  | nil =>
      exact hBody
  | cons sort free ih =>
      simpa only [Formula.forall_close_cons] using
        ih (FirstOrder.Derives.forall_intro hBody)

/-- 纯逻辑中的开放定理闭包后，可嵌入任意理论、自由上下文与局部上下文。 -/
theorem forall_close_theorem {σ : Signature.{u, v, w}}
    {T : Theory σ} {sourceFree targetFree : SortContext σ}
    {Γ : Context σ targetFree}
    {body : OpenFormula σ sourceFree}
    (hBody : Derives (Theory.empty : Theory σ)
      ([] : Context σ sourceFree) body) :
    Derives T Γ
      (Formula.fromSentence (Formula.forall_close body)) := by
  have hClosed : Derives (Theory.empty : Theory σ)
      ([] : Context σ []) (Formula.forall_close body) :=
    forall_close_of_derives hBody
  have hEmbedded : Derives (Theory.empty : Theory σ)
      ([] : Context σ targetFree)
      (Formula.fromSentence (Formula.forall_close body)) := by
    cases targetFree with
    | nil =>
        simpa [Formula.fromSentence, Renaming.emptyFree] using hClosed
    | cons sort free =>
        simpa [Formula.fromSentence, Formula.renameFree,
          Renaming.emptyFree, Renaming.free] using
          (FirstOrder.Derives.free_renaming
            (VariableRenaming.empty :
              VariableRenaming [] (sort :: free))
            hClosed)
  exact FirstOrder.Derives.of_empty hEmbedded

/--
闭句形式的全称闭包可规范地重新打开为原开放公式。每一步都使用 free 上下文头部的
规范新变量，因此不需要变量编号、覆盖性或新鲜性旁证。
-/
theorem forall_close_open {σ : Signature.{u, v, w}}
    {T : Theory σ} {free : SortContext σ}
    (body : OpenFormula σ free)
    (hClosed : Derives T ([] : Context σ [])
      (Formula.fromSentence (Formula.forall_close body))) :
    Derives T ([] : Context σ free) body := by
  induction free with
  | nil =>
      simpa [Formula.forall_close_nil, Formula.fromSentence,
        Renaming.emptyFree] using hClosed
  | cons sort free ih =>
      have hUniversal : Derives T ([] : Context σ free)
          (body.forallFreeTop sort) := by
        apply ih (body := body.forallFreeTop sort)
        simpa only [Formula.forall_close_cons] using hClosed
      have hBody := FirstOrder.Derives.forall_elim_newest hUniversal
      simpa [FreshVariable.extendContext] using hBody

/--
全称闭包可一次性在任意目标 free 上下文中按类型化项替换实例化，并随后进入任意
局部上下文。该接口是所有闭 schema 公理的公共实例化入口。
-/
theorem forall_close_elim {σ : Signature.{u, v, w}}
    {T : Theory σ} {sourceFree targetFree : SortContext σ}
    {Γ : Context σ targetFree} (body : OpenFormula σ sourceFree)
    (substitution :
      VariableSubstitution σ sourceFree [] targetFree)
    (hClosed : Derives T ([] : Context σ [])
      (Formula.fromSentence (Formula.forall_close body))) :
    Derives T Γ (body.substituteFree substitution) := by
  have hOpen := forall_close_open body hClosed
  have hInstance := FirstOrder.Derives.free_substitution substitution hOpen
  exact FirstOrder.Derives.context_weaken
    (by
      intro candidate hMember
      cases hMember)
    hInstance

/-- 以异质参数列按槽位次序实例化全称闭包定理。 -/
theorem forall_close_elim_args_m {σ : Signature.{u, v, w}}
    {T : Theory σ} {slots free : SortContext σ} {Γ : Context σ free}
    (φ : OpenFormula σ slots) (args : Arguments σ [] free slots)
    (hClosed : Derives T ([] : Context σ []) (Formula.fromSentence (Formula.forall_close φ))) :
    Derives T Γ (φ.substituteFree args.substitution) := by balance [forall_close_elim]

/-- 以异质参数列直接从理论中的全称闭包公理实例化。 -/
theorem forall_close_ax_args_m {σ : Signature.{u, v, w}}
    {T : Theory σ} {slots free : SortContext σ} {Γ : Context σ free}
    (φ : OpenFormula σ slots) (args : Arguments σ [] free slots)
    (hAx : T (Formula.forall_close φ)) :
    Derives T Γ (φ.substituteFree args.substitution) :=
  forall_close_elim_args_m φ args (FirstOrder.Derives.theory_axiom hAx)

end Derives

@[subst_free] theorem _root_.YesMetaZFC.Logic.FirstOrder.FreshVariable.newest_substFree_m
    {σ : Signature.{u, v, w}} {free targetFree : SortContext σ} {sort : σ.SortSymbol}
    (τ : VariableSubstitution σ (sort :: free) [] targetFree) :
    (FreshVariable.newest (σ := σ) (free := free) sort).substituteFree τ = τ .here :=
  rfl

end Metatheory
end FirstOrder
end Logic
end YesMetaZFC

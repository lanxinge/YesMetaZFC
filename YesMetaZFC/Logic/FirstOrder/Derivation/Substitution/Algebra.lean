import YesMetaZFC.Logic.FirstOrder.Derivation.Substitution.Basic
import YesMetaZFC.Logic.FirstOrder.Derivation.Substitution.Attr

/-! # 类型化替换的槽位代数

替换组合只计算变量像；槽位扩展只处理首项与尾映射。具体模板不再按参数个数
重做语法归纳，也不需要展开函数、关系或 quotation 的定义。
-/
namespace YesMetaZFC.Logic.FirstOrder

universe u v w
variable {σ : Signature.{u, v, w}}

namespace VariableSubstitution

/-- 对槽位中的项做后续替换，显式保留组合边界供局部重写使用。 -/
noncomputable def postcompose
    {slots sourceBound sourceFree targetBound targetFree : SortContext σ}
    (b : VariableSubstitution σ sourceBound targetBound targetFree)
    (f : VariableSubstitution σ sourceFree targetBound targetFree)
    (substitution : VariableSubstitution σ slots sourceBound sourceFree) :
    VariableSubstitution σ slots targetBound targetFree :=
  fun entry => (substitution entry).substituteMapped b f

/-- 空槽位映射经任何项变换仍为空映射。 -/
theorem map_empty
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (b : VariableSubstitution σ sourceBound targetBound targetFree)
    (f : VariableSubstitution σ sourceFree targetBound targetFree) :
    (postcompose b f empty : VariableSubstitution σ [] targetBound targetFree) =
      (empty : VariableSubstitution σ [] targetBound targetFree) := by
  funext sort entry
  exact nomatch entry

/-- 替换复合沿类型化槽位列逐项分配，参数个数任意。 -/
theorem map_cons
    {slots sourceBound sourceFree targetBound targetFree : SortContext σ}
    {sort : σ.SortSymbol} (head : Term σ sourceBound sourceFree sort)
    (tail : VariableSubstitution σ slots sourceBound sourceFree)
    (b : VariableSubstitution σ sourceBound targetBound targetFree)
    (f : VariableSubstitution σ sourceFree targetBound targetFree) :
    (postcompose b f (cons head tail) : VariableSubstitution σ (sort :: slots) targetBound targetFree) =
      (cons (head.substituteMapped b f) (postcompose b f tail) :
          VariableSubstitution σ (sort :: slots) targetBound targetFree) := by
  funext resultSort entry
  cases entry <;> rfl

end VariableSubstitution

/-- 弱化后再替换，只读取替换映射的尾部，允许同时改变 bound 上下文。 -/
theorem Term.substituteMapped_weakenFree_tail
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (introduced : σ.SortSymbol)
    (b : VariableSubstitution σ sourceBound targetBound targetFree)
    (f : VariableSubstitution σ (introduced :: sourceFree) targetBound targetFree)
    {sort : σ.SortSymbol} (term : Term σ sourceBound sourceFree sort) :
    (term.weakenFree introduced).substituteMapped b f =
      term.substituteMapped b (fun entry => f (.there entry)) := by
  change (term.renameMapped VariableRenaming.id
    (VariableRenaming.weaken introduced)).substituteMapped b f = _
  rw [← Term.substituteMapped_of_renaming, Term.substituteMapped_comp]
  rfl

/-- 参数列弱化后再替换，同样只读取自由替换的尾部。 -/
theorem Arguments.substituteMapped_weakenFree_tail
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (introduced : σ.SortSymbol)
    (b : VariableSubstitution σ sourceBound targetBound targetFree)
    (f : VariableSubstitution σ (introduced :: sourceFree) targetBound targetFree)
    {sorts : List σ.SortSymbol} (arguments : Arguments σ sourceBound sourceFree sorts) :
    (arguments.weakenFree introduced).substituteMapped b f =
      arguments.substituteMapped b (fun entry => f (.there entry)) := by
  change (arguments.renameMapped VariableRenaming.id
    (VariableRenaming.weaken introduced)).substituteMapped b f = _
  rw [← Arguments.substituteMapped_of_renaming, Arguments.substituteMapped_comp]
  rfl

/-- 公式自由弱化后再替换，只保留自由映射的尾部；bound 映射任意。 -/
theorem Formula.substituteMapped_weakenFree_tail
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (introduced : σ.SortSymbol)
    (b : VariableSubstitution σ sourceBound targetBound targetFree)
    (f : VariableSubstitution σ (introduced :: sourceFree) targetBound targetFree)
    (body : Formula σ sourceBound sourceFree) :
    (body.weakenFree introduced).substituteMapped b f =
      body.substituteMapped b (fun entry => f (.there entry)) := by
  change (body.renameMapped _ _).substituteMapped _ _ = _
  rw [Formula.renameMapped_eq_substituteMapped, Formula.substituteMapped_comp]
  rfl

/-- bound 弱化与替换复合时忽略新槽，允许同时改变 free 上下文。 -/
theorem Term.substituteMapped_weakenBound_tail
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (introduced : σ.SortSymbol)
    (b : VariableSubstitution σ (introduced :: sourceBound) targetBound targetFree)
    (f : VariableSubstitution σ sourceFree targetBound targetFree)
    {sort : σ.SortSymbol} (term : Term σ sourceBound sourceFree sort) :
    (term.weakenBound introduced).substituteMapped b f =
      term.substituteMapped (fun entry => b (.there entry)) f := by
  change (term.renameMapped (VariableRenaming.weaken introduced)
    VariableRenaming.id).substituteMapped b f = _
  rw [← Term.substituteMapped_of_bound_renaming, Term.substituteMapped_comp]
  rfl

/-- 没有自由槽的项不受自由变量替换影响。 -/
theorem Term.substituteMapped_emptyFree
    {bound : SortContext σ} {sort : σ.SortSymbol}
    (f : VariableSubstitution σ [] bound []) (term : Term σ bound [] sort) :
    term.substituteMapped VariableSubstitution.boundId f = term := by
  refine Eq.trans ?_ (Term.substituteMapped_id term)
  apply Term.substituteMapped_congr (hBound := fun _ => rfl)
  intro resultSort entry
  exact nomatch entry

/-- 多次自由替换先复合槽位，公式结构只遍历一次。 -/
theorem Formula.substituteFree_comp
    {bound sourceFree middleFree targetFree : SortContext σ}
    (outer : VariableSubstitution σ middleFree bound targetFree)
    (inner : VariableSubstitution σ sourceFree bound middleFree)
    (body : Formula σ bound sourceFree) :
    (body.substituteFree inner).substituteFree outer =
      body.substituteFree (VariableSubstitution.postcompose
        VariableSubstitution.boundId outer inner) := by balance [Formula.substituteMapped_comp]

attribute [subst_free]
  Formula.substituteFree_weakenFree
  Formula.substituteFree_forallFreeTop
  Formula.substituteFree_existsFreeTop

namespace VariableSubstitution

section
open Lean Meta Simp

dsimproc [subst_free] substFreeCons (VariableSubstitution.cons _ _ _) := fun e => do
  let args := e.getAppArgs
  if h : args.size >= 9 then
    let entry ← whnf args[8]
    if entry.isAppOf ``Variable.here then
      return .visit (mkAppN args[5] (args.extract 9 args.size))
    else if entry.isAppOfArity ``Variable.there 5 then
      let prev := entry.appArg!
      return .visit (mkAppN args[6] (#[args[7], prev] ++ args.extract 9 args.size))
  return .continue

dsimproc [subst_free] substFreeLiftFree (VariableSubstitution.liftFree _ _ _) := fun e => do
  let args := e.getAppArgs
  if h : args.size >= 8 then
    let entry ← whnf args[7]
    let lvls := e.getAppFn.constLevels!
    let uLvl := lvls[0]!
    let sortSym := mkApp (mkConst ``YesMetaZFC.Logic.Signature.SortSymbol lvls) args[0]
    if entry.isAppOf ``Variable.here then
      let targetCtx := mkApp3 (mkConst ``List.cons [uLvl]) sortSym args[4] args[3]
      let vHere := mkApp3 (mkConst ``Variable.here [uLvl]) sortSym args[3] args[4]
      let res := mkApp5 (mkConst ``Term.fvar lvls) args[0] args[2] targetCtx args[4] vHere
      return .visit (mkAppN res (args.extract 8 args.size))
    else if entry.isAppOfArity ``Variable.there 5 then
      let prev := entry.appArg!
      let applied := mkApp2 args[5] args[6] prev
      let res := mkApp6 (mkConst ``Term.weakenFree lvls) args[0] args[2] args[3] args[4] args[6] applied
      return .visit (mkAppN res (args.extract 8 args.size))
  return .continue

dsimproc [subst_free] substFreeInstFreeTop (VariableSubstitution.instantiateFreeTop _ _) := fun e => do
  let args := e.getAppArgs
  if h : args.size >= 7 then
    let entry ← whnf args[6]
    let lvls := e.getAppFn.constLevels!
    if entry.isAppOf ``Variable.here then
      return .visit (mkAppN args[4] (args.extract 7 args.size))
    else if entry.isAppOfArity ``Variable.there 5 then
      let prev := entry.appArg!
      let res := mkApp5 (mkConst ``Term.fvar lvls) args[0] args[1] args[2] args[5] prev
      return .visit (mkAppN res (args.extract 7 args.size))
  return .continue

end

@[subst_free] theorem freeId_apply_m {bound free : SortContext σ} {sort : σ.SortSymbol}
    (entry : Variable free sort) :
    (freeId : VariableSubstitution σ free bound free) entry = .fvar entry := rfl

@[subst_free] theorem weakenBound_empty_m {bound free : SortContext σ}
    (introduced : σ.SortSymbol) :
    (weakenBound introduced (empty : VariableSubstitution σ [] bound free) :
      VariableSubstitution σ [] (introduced :: bound) free) =
      (empty : VariableSubstitution σ [] (introduced :: bound) free) := by
  funext sort entry
  exact nomatch entry

@[subst_free] theorem weakenBound_cons_m {source bound free : SortContext σ}
    {sort : σ.SortSymbol} (introduced : σ.SortSymbol)
    (head : Term σ bound free sort) (tail : VariableSubstitution σ source bound free) :
    (weakenBound introduced (cons head tail) :
      VariableSubstitution σ (sort :: source) (introduced :: bound) free) =
      (cons (head.weakenBound introduced) (weakenBound introduced tail) :
        VariableSubstitution σ (sort :: source) (introduced :: bound) free) := by
  funext resultSort entry
  cases entry <;> rfl

@[subst_free] theorem weakenBound_freeId_m {bound free : SortContext σ}
    (introduced : σ.SortSymbol) :
    (weakenBound introduced (freeId : VariableSubstitution σ free bound free) :
      VariableSubstitution σ free (introduced :: bound) free) =
      (freeId : VariableSubstitution σ free (introduced :: bound) free) := rfl

attribute [subst_free] weakenBound_liftFree

end VariableSubstitution

@[subst_free] theorem Term.substituteFree_bvar_m {bound sourceFree targetFree : SortContext σ}
    (τ : VariableSubstitution σ sourceFree bound targetFree) {sort : σ.SortSymbol}
    (entry : Variable bound sort) :
    (Term.bvar entry).substituteFree τ = .bvar entry := rfl

@[subst_free] theorem Term.substituteFree_fvar_m {bound sourceFree targetFree : SortContext σ}
    (τ : VariableSubstitution σ sourceFree bound targetFree) {sort : σ.SortSymbol}
    (entry : Variable sourceFree sort) :
    (Term.fvar entry).substituteFree τ = τ entry := rfl

@[subst_free] theorem Term.substituteFree_newestFree_m
    {bound sourceFree targetFree : SortContext σ} {sort : σ.SortSymbol}
    (τ : VariableSubstitution σ (sort :: sourceFree) bound targetFree) :
    (Term.newestFree sort).substituteFree τ = τ .here := rfl

@[subst_free] theorem Term.substituteFree_app_m {bound sourceFree targetFree : SortContext σ}
    (τ : VariableSubstitution σ sourceFree bound targetFree) (function : σ.FuncSymbol)
    (arguments : Arguments σ bound sourceFree (σ.funcDomain function)) :
    (Term.app function arguments).substituteFree τ =
      .app function (arguments.substituteFree τ) := rfl

@[subst_free] theorem Term.substituteFree_freeId_m {bound free : SortContext σ}
    {sort : σ.SortSymbol} (term : Term σ bound free sort) :
    term.substituteFree VariableSubstitution.freeId = term :=
  Term.substituteMapped_id term

@[subst_free] theorem Term.substituteFree_emptyFree_m {bound : SortContext σ}
    (τ : VariableSubstitution σ [] bound []) {sort : σ.SortSymbol}
    (term : Term σ bound [] sort) :
    term.substituteFree τ = term :=
  Term.substituteMapped_emptyFree τ term

@[subst_free] theorem Term.substituteFree_weakenFree_cons_m
    {bound sourceFree targetFree : SortContext σ} {introduced : σ.SortSymbol}
    (head : Term σ bound targetFree introduced)
    (tail : VariableSubstitution σ sourceFree bound targetFree)
    {sort : σ.SortSymbol} (term : Term σ bound sourceFree sort) :
    (term.weakenFree introduced).substituteFree (VariableSubstitution.cons head tail) =
      term.substituteFree tail :=
  Term.substituteMapped_weakenFree_tail introduced VariableSubstitution.boundId
    (VariableSubstitution.cons head tail) term

@[subst_free] theorem Term.substituteFree_weakenFree_lift_m
    {bound sourceFree targetFree : SortContext σ} (introduced : σ.SortSymbol)
    (τ : VariableSubstitution σ sourceFree bound targetFree)
    {sort : σ.SortSymbol} (term : Term σ bound sourceFree sort) :
    (term.weakenFree introduced).substituteFree (VariableSubstitution.liftFree introduced τ) =
      (term.substituteFree τ).weakenFree introduced :=
  Term.substituteMapped_weakenFree_boundId introduced τ term

@[subst_free] theorem Arguments.substituteFree_nil_m
    {bound sourceFree targetFree : SortContext σ}
    (τ : VariableSubstitution σ sourceFree bound targetFree) :
    (Arguments.nil : Arguments σ bound sourceFree []).substituteFree τ = .nil := rfl

@[subst_free] theorem Arguments.substituteFree_cons_m
    {bound sourceFree targetFree : SortContext σ}
    (τ : VariableSubstitution σ sourceFree bound targetFree) {sort : σ.SortSymbol}
    {sorts : List σ.SortSymbol} (head : Term σ bound sourceFree sort)
    (tail : Arguments σ bound sourceFree sorts) :
    (Arguments.cons head tail).substituteFree τ =
      .cons (head.substituteFree τ) (tail.substituteFree τ) := rfl

@[subst_free] theorem Arguments.substituteFree_freeId_m {bound free : SortContext σ}
    {sorts : List σ.SortSymbol} (arguments : Arguments σ bound free sorts) :
    arguments.substituteFree VariableSubstitution.freeId = arguments :=
  Arguments.substituteMapped_id arguments

@[subst_free] theorem Arguments.substituteFree_weakenFree_cons_m
    {bound sourceFree targetFree : SortContext σ} {introduced : σ.SortSymbol}
    (head : Term σ bound targetFree introduced)
    (tail : VariableSubstitution σ sourceFree bound targetFree)
    {sorts : List σ.SortSymbol} (arguments : Arguments σ bound sourceFree sorts) :
    (arguments.weakenFree introduced).substituteFree (VariableSubstitution.cons head tail) =
      arguments.substituteFree tail :=
  Arguments.substituteMapped_weakenFree_tail introduced VariableSubstitution.boundId
    (VariableSubstitution.cons head tail) arguments

@[subst_free] theorem Arguments.substituteFree_weakenFree_lift_m
    {bound sourceFree targetFree : SortContext σ} (introduced : σ.SortSymbol)
    (τ : VariableSubstitution σ sourceFree bound targetFree)
    {sorts : List σ.SortSymbol} (arguments : Arguments σ bound sourceFree sorts) :
    (arguments.weakenFree introduced).substituteFree (VariableSubstitution.liftFree introduced τ) =
      (arguments.substituteFree τ).weakenFree introduced := by
  balance [Arguments.substituteMapped_weakenFree_boundId]

@[subst_free] theorem Formula.substituteFree_falsum_m
    {bound sourceFree targetFree : SortContext σ}
    (τ : VariableSubstitution σ sourceFree bound targetFree) :
    (Formula.falsum : Formula σ bound sourceFree).substituteFree τ = .falsum := rfl

@[subst_free] theorem Formula.substituteFree_truth_m
    {bound sourceFree targetFree : SortContext σ}
    (τ : VariableSubstitution σ sourceFree bound targetFree) :
    (Formula.truth : Formula σ bound sourceFree).substituteFree τ = .truth := rfl

@[subst_free] theorem Formula.substituteFree_rel_m
    {bound sourceFree targetFree : SortContext σ}
    (τ : VariableSubstitution σ sourceFree bound targetFree) (relation : σ.RelSymbol)
    (arguments : Arguments σ bound sourceFree (σ.relDomain relation)) :
    (Formula.rel relation arguments).substituteFree τ =
      .rel relation (arguments.substituteFree τ) := rfl

@[subst_free] theorem Formula.substituteFree_equal_m
    {bound sourceFree targetFree : SortContext σ}
    (τ : VariableSubstitution σ sourceFree bound targetFree) {sort : σ.SortSymbol}
    (left right : Term σ bound sourceFree sort) :
    (Formula.equal left right).substituteFree τ =
      .equal (left.substituteFree τ) (right.substituteFree τ) := rfl

@[subst_free] theorem Formula.substituteFree_neg_m
    {bound sourceFree targetFree : SortContext σ}
    (τ : VariableSubstitution σ sourceFree bound targetFree)
    (body : Formula σ bound sourceFree) :
    (Formula.neg body).substituteFree τ = .neg (body.substituteFree τ) := rfl

@[subst_free] theorem Formula.substituteFree_conj_m
    {bound sourceFree targetFree : SortContext σ}
    (τ : VariableSubstitution σ sourceFree bound targetFree)
    (left right : Formula σ bound sourceFree) :
    (Formula.conj left right).substituteFree τ =
      .conj (left.substituteFree τ) (right.substituteFree τ) := rfl

@[subst_free] theorem Formula.substituteFree_disj_m
    {bound sourceFree targetFree : SortContext σ}
    (τ : VariableSubstitution σ sourceFree bound targetFree)
    (left right : Formula σ bound sourceFree) :
    (Formula.disj left right).substituteFree τ =
      .disj (left.substituteFree τ) (right.substituteFree τ) := rfl

@[subst_free] theorem Formula.substituteFree_imp_m
    {bound sourceFree targetFree : SortContext σ}
    (τ : VariableSubstitution σ sourceFree bound targetFree)
    (left right : Formula σ bound sourceFree) :
    (Formula.imp left right).substituteFree τ =
      .imp (left.substituteFree τ) (right.substituteFree τ) := rfl

@[subst_free] theorem Formula.substituteFree_iff_m
    {bound sourceFree targetFree : SortContext σ}
    (τ : VariableSubstitution σ sourceFree bound targetFree)
    (left right : Formula σ bound sourceFree) :
    (Formula.iff left right).substituteFree τ =
      .iff (left.substituteFree τ) (right.substituteFree τ) := rfl

@[subst_free] theorem Formula.substituteFree_forallE_m
    {bound sourceFree targetFree : SortContext σ}
    (τ : VariableSubstitution σ sourceFree bound targetFree) (sort : σ.SortSymbol)
    (body : Formula σ (sort :: bound) sourceFree) :
    (Formula.forallE sort body).substituteFree τ =
      .forallE sort (body.substituteFree (VariableSubstitution.weakenBound sort τ)) := by
  apply congrArg (Formula.forallE sort)
  apply Formula.substituteMapped_congr (hFree := fun _ => rfl)
  intro _ entry
  cases entry <;> rfl

@[subst_free] theorem Formula.substituteFree_existsE_m
    {bound sourceFree targetFree : SortContext σ}
    (τ : VariableSubstitution σ sourceFree bound targetFree) (sort : σ.SortSymbol)
    (body : Formula σ (sort :: bound) sourceFree) :
    (Formula.existsE sort body).substituteFree τ =
      .existsE sort (body.substituteFree (VariableSubstitution.weakenBound sort τ)) := by
  apply congrArg (Formula.existsE sort)
  apply Formula.substituteMapped_congr (hFree := fun _ => rfl)
  intro _ entry
  cases entry <;> rfl

@[subst_free] theorem Formula.substituteFree_freeId_m {bound free : SortContext σ}
    (body : Formula σ bound free) :
    body.substituteFree VariableSubstitution.freeId = body :=
  Formula.substituteMapped_id body

@[subst_free] theorem Formula.substituteFree_weakenFree_cons_m
    {bound sourceFree targetFree : SortContext σ} {introduced : σ.SortSymbol}
    (head : Term σ bound targetFree introduced)
    (tail : VariableSubstitution σ sourceFree bound targetFree)
    (body : Formula σ bound sourceFree) :
    (body.weakenFree introduced).substituteFree (VariableSubstitution.cons head tail) =
      body.substituteFree tail :=
  Formula.substituteMapped_weakenFree_tail introduced VariableSubstitution.boundId
    (VariableSubstitution.cons head tail) body

@[subst_free] theorem Term.instFreeTop_eq_substFree_m
    {bound free : SortContext σ} {sort resultSort : σ.SortSymbol}
    (body : Term σ bound (sort :: free) resultSort) (r : Term σ bound free sort) :
    body.instantiateFreeTop r = body.substituteFree (VariableSubstitution.instantiateFreeTop r) := rfl

@[subst_free] theorem Arguments.instFreeTop_eq_substFree_m
    {bound free : SortContext σ} {sort : σ.SortSymbol} {sorts : List σ.SortSymbol}
    (args : Arguments σ bound (sort :: free) sorts) (r : Term σ bound free sort) :
    args.instantiateFreeTop r = args.substituteFree (VariableSubstitution.instantiateFreeTop r) := rfl

@[subst_free] theorem Formula.instFreeTop_eq_substFree_m
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (r : Term σ bound free sort) (body : Formula σ bound (sort :: free)) :
    body.instantiateFreeTop r = body.substituteFree (VariableSubstitution.instantiateFreeTop r) := rfl

@[subst_free] theorem Term.substFree_weakenFree_inst_m
    {bound free : SortContext σ} {sort resultSort : σ.SortSymbol}
    (r : Term σ bound free sort) (t : Term σ bound free resultSort) :
    (t.weakenFree sort).substituteFree (VariableSubstitution.instantiateFreeTop r) = t :=
  Term.instantiateFreeTop_weakenFree r t

@[subst_free] theorem Arguments.substFree_weakenFree_inst_m
    {bound free : SortContext σ} {sort : σ.SortSymbol} {sorts : List σ.SortSymbol}
    (r : Term σ bound free sort) (args : Arguments σ bound free sorts) :
    (args.weakenFree sort).substituteFree (VariableSubstitution.instantiateFreeTop r) = args :=
  Arguments.substitute_weakenFree_instantiateFreeTop sort r args

@[subst_free] theorem Formula.substFree_weakenFree_inst_m
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (r : Term σ bound free sort) (body : Formula σ bound free) :
    (body.weakenFree sort).substituteFree (VariableSubstitution.instantiateFreeTop r) = body := by
  change (body.weakenFree sort).substituteMapped VariableSubstitution.boundId
    (VariableSubstitution.instantiateFreeTop r) = body
  rw [Formula.substituteMapped_weakenFree_tail]
  exact Formula.substituteMapped_id body

end YesMetaZFC.Logic.FirstOrder

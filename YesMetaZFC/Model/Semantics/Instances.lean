import YesMetaZFC.Logic.Syntax
import YesMetaZFC.Model.Values
import YesMetaZFC.Model.FirstOrder.Soundness

section _merged_0_Algebra
/-!
# 上下文索引的语义代数

`Tm b f s` 是背景中从变量上下文到排序 `s` 的映射，`Pr b f` 是该上下文的谓词。
它们不必是 Lean 对象及其函数空间：内部项、函数图和布尔值谓词均可作为解释对象。
等同与量词是显式操作；这里不要求宿主非空性、外部良基性或二阶封闭。
本模块只给解释运算，逻辑可靠性不作为任意代数的隐藏结论。
-/

namespace YesMetaZFC.Model
open Logic Logic.FirstOrder

universe u v w x y x' y'

-- 两个独立字段分别保留项与谓词的 universe。
set_option linter.checkUnivs false in
set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
/-- 排序上下文的背景操作，不包含任何函数或关系符号的解释。 -/
structure Sem_context (σ : Signature.{u, v, w}) where
  Tm : SortContext σ → SortContext σ → σ.SortSymbol → Type (max u x)
  Pr : SortContext σ → SortContext σ → Type y
  bvar : ∀ {b f s}, Variable b s → Tm b f s
  fvar : ∀ {b f s}, Variable f s → Tm b f s
  eq : ∀ {b f s}, Tm b f s → Tm b f s → Pr b f
  bot : ∀ {b f}, Pr b f
  top : ∀ {b f}, Pr b f
  neg : ∀ {b f}, Pr b f → Pr b f
  conj : ∀ {b f}, Pr b f → Pr b f → Pr b f
  disj : ∀ {b f}, Pr b f → Pr b f → Pr b f
  imp : ∀ {b f}, Pr b f → Pr b f → Pr b f
  iff : ∀ {b f}, Pr b f → Pr b f → Pr b f
  all : ∀ {b f} (s : σ.SortSymbol), Pr (s :: b) f → Pr b f
  ex : ∀ {b f} (s : σ.SortSymbol), Pr (s :: b) f → Pr b f

-- 继承的项域与谓词域继续保持独立的 universe。
set_option linter.checkUnivs false in
/-- 背景操作与符号解释共同构成公式求值所需的代数。 -/
structure Sem_algebra (σ : Signature.{u, v, w})
    extends Sem_context.{u, v, w, x, y} σ where
  app : ∀ {b f} (a : σ.FuncSymbol),
    Values (Tm b f) (σ.funcDomain a) → Tm b f (σ.funcCodomain a)
  rel : ∀ {b f} (r : σ.RelSymbol), Values (Tm b f) (σ.relDomain r) → Pr b f

namespace Sem_algebra
variable {σ : Signature.{u, v, w}} (A : Sem_algebra.{u, v, w, x, y} σ)

mutual
/-- 只对当前标准 AST 递归，不对背景的内部码做外部递归。 -/
noncomputable def tm {b f s} : Term σ b f s → A.Tm b f s
  | .bvar i => A.bvar i
  | .fvar i => A.fvar i
  | .app a ts => A.app a (args ts)

/-- 异质项列在同一上下文中的解释。 -/
noncomputable def args {b f ss} : Arguments σ b f ss → Values (A.Tm b f) ss
  | .nil => .nil
  | .cons t ts => .cons (tm t) (args ts)
end

/-- 全部一阶构造的解释；量词由背景操作解释。 -/
noncomputable def fm {b f} : Formula σ b f → A.Pr b f
  | .falsum => A.bot
  | .truth => A.top
  | .rel r ts => A.rel r (A.args ts)
  | .equal t t' => A.eq (A.tm t) (A.tm t')
  | .neg φ => A.neg (fm φ)
  | .conj φ ψ => A.conj (fm φ) (fm ψ)
  | .disj φ ψ => A.disj (fm φ) (fm ψ)
  | .imp φ ψ => A.imp (fm φ) (fm ψ)
  | .iff φ ψ => A.iff (fm φ) (fm ψ)
  | .forallE s φ => A.all s (fm φ)
  | .existsE s φ => A.ex s (fm φ)

end Sem_algebra

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
/-- 只保持变量及函数应用的项解释映射。 -/
structure Tm_map {σ : Signature.{u, v, w}}
    (A : Sem_algebra.{u, v, w, x, y} σ)
    (B : Sem_algebra.{u, v, w, x', y'} σ) where
  tm : ∀ {b f s}, A.Tm b f s → B.Tm b f s
  bvar_eq : ∀ {b f s} (i : Variable b s), tm (A.bvar (f := f) i) = B.bvar i
  fvar_eq : ∀ {b f s} (i : Variable f s), tm (A.fvar (b := b) i) = B.fvar i
  app_eq : ∀ {b f} a (ts : Values (A.Tm b f) (σ.funcDomain a)),
    tm (A.app a ts) = B.app a (ts.map (fun _ => tm))

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
/-- 逐操作保持的完整解释映射；不含真值反射或可证性反射。 -/
structure Sem_map {σ : Signature.{u, v, w}}
    (A : Sem_algebra.{u, v, w, x, y} σ)
    (B : Sem_algebra.{u, v, w, x', y'} σ) extends Tm_map A B where
  fm : ∀ {b f}, A.Pr b f → B.Pr b f
  rel_eq : ∀ {b f} r (ts : Values (A.Tm b f) (σ.relDomain r)),
    fm (A.rel r ts) = B.rel r (ts.map (fun _ => tm))
  eq_eq : ∀ {b f s} (t t' : A.Tm b f s), fm (A.eq t t') = B.eq (tm t) (tm t')
  bot_eq : ∀ {b f}, fm (A.bot (b := b) (f := f)) = B.bot
  top_eq : ∀ {b f}, fm (A.top (b := b) (f := f)) = B.top
  neg_eq : ∀ {b f} (p : A.Pr b f), fm (A.neg p) = B.neg (fm p)
  conj_eq : ∀ {b f} (p q : A.Pr b f), fm (A.conj p q) = B.conj (fm p) (fm q)
  disj_eq : ∀ {b f} (p q : A.Pr b f), fm (A.disj p q) = B.disj (fm p) (fm q)
  imp_eq : ∀ {b f} (p q : A.Pr b f), fm (A.imp p q) = B.imp (fm p) (fm q)
  iff_eq : ∀ {b f} (p q : A.Pr b f), fm (A.iff p q) = B.iff (fm p) (fm q)
  all_eq : ∀ {b f} s (p : A.Pr (s :: b) f), fm (A.all s p) = B.all s (fm p)
  ex_eq : ∀ {b f} s (p : A.Pr (s :: b) f), fm (A.ex s p) = B.ex s (fm p)

namespace Tm_map
variable {σ : Signature.{u, v, w}}
  {A : Sem_algebra.{u, v, w, x, y} σ} {B : Sem_algebra.{u, v, w, x', y'} σ}

mutual
/-- 项解释沿背景映射交换。 -/
theorem tm_eval (I : Tm_map A B) {b f s} (t : Term σ b f s) :
    I.tm (A.tm t) = B.tm t := by
  cases t with
  | bvar i => exact I.bvar_eq i
  | fvar i => exact I.fvar_eq i
  | app a ts =>
      exact (I.app_eq a (A.args ts)).trans (congrArg (B.app a) (I.args_eval ts))

/-- 参数列解释沿背景映射交换。 -/
theorem args_eval (I : Tm_map A B) {b f ss} (ts : Arguments σ b f ss) :
    (A.args ts).map (fun _ => I.tm) = B.args ts := by
  cases ts with
  | nil => rfl
  | cons t ts =>
      change Values.cons (I.tm (A.tm t)) ((A.args ts).map (fun _ => I.tm)) = _
      rw [I.tm_eval, I.args_eval]
      rfl
end

end Tm_map

namespace Sem_map
variable {σ : Signature.{u, v, w}}
  {A : Sem_algebra.{u, v, w, x, y} σ} {B : Sem_algebra.{u, v, w, x', y'} σ}

/-- 完整公式的解释保持由原子与各逻辑操作的保持推出。 -/
theorem fm_eval (I : Sem_map A B) {b f} (φ : Formula σ b f) :
    I.fm (A.fm φ) = B.fm φ := by
  induction φ with
  | falsum => exact I.bot_eq
  | truth => exact I.top_eq
  | rel r ts => exact (I.rel_eq r _).trans (congrArg (B.rel r) (I.toTm_map.args_eval ts))
  | equal t t' => simp only [Sem_algebra.fm, I.eq_eq, I.toTm_map.tm_eval]
  | neg φ h => exact (I.neg_eq _).trans (congrArg B.neg h)
  | conj φ ψ h k => simp only [Sem_algebra.fm, I.conj_eq, h, k]
  | disj φ ψ h k => simp only [Sem_algebra.fm, I.disj_eq, h, k]
  | imp φ ψ h k => simp only [Sem_algebra.fm, I.imp_eq, h, k]
  | iff φ ψ h k => simp only [Sem_algebra.fm, I.iff_eq, h, k]
  | forallE s φ h => exact (I.all_eq s _).trans (congrArg (B.all s) h)
  | existsE s φ h => exact (I.ex_eq s _).trans (congrArg (B.ex s) h)

end Sem_map
end YesMetaZFC.Model
end _merged_0_Algebra

section _merged_1_Instances
/-! # 标准 AST 与 Lean 语义的实际实例

语法代数的解释对象是原 AST，原生语义代数的解释对象是环境上的项值与谓词。
两者都不新建模型或选择对象；原生实例适用于任意原有多排序结构。
-/

namespace YesMetaZFC.Model
open Logic Logic.FirstOrder
universe u v w x y

namespace Ast
variable {σ : Signature.{u, v, w}}

/-- 同一异质骨架在语法参数列中的装配。 -/
noncomputable def arguments {b f ss} : Values (Term σ b f) ss → Arguments σ b f ss
  | .nil => .nil
  | .cons t ts => .cons t (arguments ts)

/-- 当前 AST 的完整构造代数。它也可充当背景内部的符号表达式实例。 -/
noncomputable abbrev algebra (σ : Signature.{u, v, w}) :
    Sem_algebra.{u, v, w, max u v w, max u v w} σ where
  Tm := Term σ
  Pr := Formula σ
  bvar := Term.bvar
  fvar := Term.fvar
  app a ts := .app a (arguments ts)
  rel r ts := .rel r (arguments ts)
  eq := Formula.equal
  bot := .falsum
  top := .truth
  neg := Formula.neg
  conj := Formula.conj
  disj := Formula.disj
  imp := Formula.imp
  iff := Formula.iff
  all := Formula.forallE
  ex := Formula.existsE

mutual
/-- 标准项嵌入语法背景后就是原项。 -/
@[simp] theorem tm_eq {b f s} (t : Term σ b f s) : (algebra σ).tm t = t := by
  cases t with
  | bvar i | fvar i => rfl
  | app a ts => exact congrArg (Term.app a) (args_eq ts)

/-- 参数列装配精确恢复原来的类型化 AST。 -/
@[simp] theorem args_eq {b f ss} (ts : Arguments σ b f ss) :
    arguments ((algebra σ).args ts) = ts := by
  cases ts with
  | nil => rfl
  | cons t ts =>
      change Arguments.cons ((algebra σ).tm t) (arguments ((algebra σ).args ts)) = _
      rw [tm_eq, args_eq]
end

/-- 标准公式嵌入保持全部正文。 -/
@[simp] theorem fm_eq {b f} (φ : Formula σ b f) : (algebra σ).fm φ = φ := by
  induction φ <;> simp_all [Sem_algebra.fm]

end Ast

namespace Pointwise
variable {σ : Signature.{u,v,w}} {V : Type y}

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
/-- 对既定的项载体指定真值运算。代入自然性只用运算本身。 -/
structure Pr_ops {σ : Signature.{u,v,w}} (D : σ.SortSymbol → Type (max u x)) (V : Type y) where
  rel : (r : σ.RelSymbol) → Values D (σ.relDomain r) → V
  eqv : ∀ {s}, D s → D s → V
  bot : V
  top : V
  neg : V → V
  conj : V → V → V
  disj : V → V → V
  imp : V → V → V
  iff : V → V → V
  all : ∀ s, (D s → V) → V
  ex : ∀ s, (D s → V) → V

variable (M : Structure.{u,v,w,x} σ) (L : Pr_ops (σ := σ) M.Carrier V)

/-- 仍由公共 Sem_algebra.fm 解释各个构造子。 -/
noncomputable abbrev point_alg : Sem_algebra.{u,v,w,max u x,max u x y} σ where
  Tm b f s := Env M b f → M.Carrier s
  Pr b f := Env M b f → V
  bvar i ρ := ρ.boundVal i
  fvar i ρ := ρ.freeVal i
  app a ts ρ := M.funcInterp a (ts.map (fun _ t => t ρ))
  rel r ts ρ := L.rel r (ts.map (fun _ t => t ρ))
  eq t t' ρ := L.eqv (t ρ) (t' ρ)
  bot _ := L.bot
  top _ := L.top
  neg p ρ := L.neg (p ρ)
  conj p q ρ := L.conj (p ρ) (q ρ)
  disj p q ρ := L.disj (p ρ) (q ρ)
  imp p q ρ := L.imp (p ρ) (q ρ)
  iff p q ρ := L.iff (p ρ) (q ρ)
  all s p ρ := L.all s fun a => p (ρ.pushBound a)
  ex s p ρ := L.ex s fun a => p (ρ.pushBound a)

/-- 异质项值列逐点求值与 AST 装配交换。 -/
theorem arguments_eval (ℳ : Structure.{u,v,w,x} σ) {b f ss} (ts : Values (Term σ b f) ss) (ρ : Env ℳ b f) :
    (Ast.arguments ts).eval ρ = ts.map (fun _ t => t.eval ρ) := by
  induction ts with
  | nil => rfl
  | cons t ts h => exact congrArg (Values.cons (t.eval ρ)) h

noncomputable def term_map : Tm_map (Ast.algebra σ) (point_alg M L) where
  tm t ρ := t.eval ρ
  bvar_eq _ := rfl
  fvar_eq _ := rfl
  app_eq a ts := by
    funext ρ
    change M.funcInterp a ((Ast.arguments ts).eval ρ) = _
    rw [arguments_eval]
    change M.funcInterp a _ = M.funcInterp a _
    rw [Values.map_comp]

theorem tm_eq {b f s} (t : Term σ b f s) (ρ : Env M b f) :
    (point_alg M L).tm t ρ = t.eval ρ := by
  have h := (term_map M L).tm_eval t
  rw [Ast.tm_eq] at h
  exact congrArg (fun k => k ρ) h.symm

end Pointwise

namespace Native
variable {σ : Signature.{u,v,w}} (ℳ : Structure.{u,v,w,x} σ)

noncomputable abbrev prop_ops : Pointwise.Pr_ops (σ := σ) ℳ.Carrier Prop where
  rel := ℳ.relInterp
  eqv := Eq
  bot := False
  top := True
  neg := Not
  conj := And
  disj := Or
  imp p q := p → q
  iff := Iff
  all _ p := ∀ x, p x
  ex _ p := ∃ x, p x

noncomputable abbrev algebra := Pointwise.point_alg ℳ (prop_ops ℳ)

/-- 标准语法到任意原生结构的实际解释映射。 -/
noncomputable def interpretation : Sem_map (Ast.algebra σ) (algebra ℳ) where
  toTm_map := Pointwise.term_map ℳ (prop_ops ℳ)
  fm φ ρ := Formula.satisfies ρ φ
  rel_eq r ts := by
    funext ρ
    change ℳ.relInterp r ((Ast.arguments ts).eval ρ) = _
    rw [Pointwise.arguments_eval]
    change _ = ℳ.relInterp r _
    rw [Values.map_comp]
    rfl
  eq_eq _ _ := rfl
  bot_eq := rfl
  top_eq := rfl
  neg_eq _ := rfl
  conj_eq _ _ := rfl
  disj_eq _ _ := rfl
  imp_eq _ _ := rfl
  iff_eq _ _ := rfl
  all_eq _ _ := rfl
  ex_eq _ _ := rfl

/-- 默认项解释精确恢复既有求值。 -/
theorem tm_eq {b f s} (t : Term σ b f s) (ρ : Env ℳ b f) :
    (algebra ℳ).tm t ρ = t.eval ρ :=
  Pointwise.tm_eq ℳ (prop_ops ℳ) t ρ

/-- 默认公式解释逐公式恢复既有满足关系，包括全部量词。 -/
theorem fm_eq {b f} (φ : Formula σ b f) (ρ : Env ℳ b f) :
    (algebra ℳ).fm φ ρ ↔ Formula.satisfies ρ φ := by
  have h := (interpretation ℳ).fm_eval φ
  rw [Ast.fm_eq] at h
  exact Iff.of_eq (congrArg (fun p => p ρ) h.symm)

end Native
end YesMetaZFC.Model
end _merged_1_Instances

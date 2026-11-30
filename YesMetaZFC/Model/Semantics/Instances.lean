import YesMetaZFC.Model.Semantics.Algebra
import YesMetaZFC.Model.FirstOrder.Soundness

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
def arguments {b f ss} : Values (Term σ b f) ss → Arguments σ b f ss
  | .nil => .nil
  | .cons t ts => .cons t (arguments ts)

/-- 当前 AST 的完整构造代数。它也可充当背景内部的符号表达式实例。 -/
abbrev algebra (σ : Signature.{u, v, w}) :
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
abbrev point_alg : Sem_algebra.{u,v,w,max u x,max u x y} σ where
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

def term_map : Tm_map (Ast.algebra σ) (point_alg M L) where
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

abbrev prop_ops : Pointwise.Pr_ops (σ := σ) ℳ.Carrier Prop where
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

abbrev algebra := Pointwise.point_alg ℳ (prop_ops ℳ)

/-- 标准语法到任意原生结构的实际解释映射。 -/
def interpretation : Sem_map (Ast.algebra σ) (algebra ℳ) where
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

import YesMetaZFC.Model.SetTheory.Multiverse.EffectiveCodes
import YesMetaZFC.SetTheory.Descriptive.Coding.SequenceCons
import YesMetaZFC.Model.SetTheory.Internal.Theory

/-! # 原一阶 Gödel 码的局部满足关系

每行 (n,S) 给出数码 n 在哪些绑定变量赋值下为真，自由参数列 f 固定。
子公式的行只需同属一张模型内部的表。对标准公式，结构归纳确定每一行的含义；
这样无需假定观察者对自己宇宙有真谓词，也不要求其 ω 标准。
-/

namespace YesMetaZFC.SetTheory.Multiverse.GhTruth
open Definitional.Project Internal Descriptive
universe u
variable {H : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation H)
set_predicate_rule edge := Formula.satisfies_orderedPairMem_iff
set_predicate_rule eqv := Formula.satisfies_extensionalEq_iff_eq
set_predicate_rule num := num_sat_l

/-- 四列依次读取标签、左操作数、右操作数和原配对右分量。 -/
set_predicate Var_d / var_m (g:4 f b t x) in H using I :=
  ⟪∃ k i, edge(t,k,g[0]) ∧ edge(t,i,g[3]) ∧
    ((num[0](k) ∧ edge(i,x,b)) ∨ (num[1](k) ∧ edge(i,x,f)))⟫

variable (k : Nat) in
set_predicate Test_d / test_m (g:4 X R E z f l r A B b) in H using I, k :=
  ⟪if (k == 0) then ¬ eqv(b,b) else if (k == 1) then eqv(b,b)
    else if (k == 2) then (∃ x y, Var_d(g,f,b,l,x) ∧ Var_d(g,f,b,r,y) ∧ edge(x,y,R))
    else if (k == 3) then (∃ x, Var_d(g,f,b,l,x) ∧ Var_d(g,f,b,r,x))
    else if (k == 4) then ¬ b ∈ A
    else if (k == 5) then (b ∈ A ∧ b ∈ B) else if (k == 6) then (b ∈ A ∨ b ∈ B)
    else if (k == 7) then (b ∈ A → b ∈ B) else if (k == 8) then (b ∈ A ↔ b ∈ B)
    else if (k == 9) then (∀ x ∈ X, ∀ a ∈ E, cons_sat_l(z,x,b,a) → a ∈ A)
    else ∃ x ∈ X, ∃ a ∈ E, cons_sat_l(z,x,b,a) ∧ a ∈ A⟫

variable (k : Nat) in
set_predicate Line_d / line_m (g:4 X R E z f Q n S) in H using I, k :=
  ⟪∃ o l r A B, edge(n,o,g[0]) ∧ num(o) ∧ edge(n,l,g[1]) ∧ edge(n,r,g[2]) ∧
    (if (k < 4) then eqv(n,n) else (edge(l,A,Q) ∧ edge(r,B,Q))) ∧
    ∀ b ∈ E, b ∈ S ↔ test_sat_l(g,X,R,E,z,f,l,r,A,B,b)⟫

set_predicate Table_d / table_m (g:4 X R E z f Q) in H using I :=
  ⟪∀ n S, edge(n,S,Q) → ⋁ˡ k ∈ List.range 11, line_sat_l[k](g,X,R,E,z,f,Q,n,S)⟫

set_predicate Row_d / row_m (g:4 X R E z f n S) in H using I :=
  ⟪∃ Q, Table_d(g,X,R,E,z,f,Q) ∧ edge(n,S,Q)⟫

set_predicate True_d / true_m (g:4 X R E z f n b) in H using I :=
  ⟪∃ S, Row_d(g,X,R,E,z,f,n,S) ∧ b ∈ S⟫

end YesMetaZFC.SetTheory.Multiverse.GhTruth

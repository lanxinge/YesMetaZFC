import YesMetaZFC.Model.SetTheory.Multiverse.EffectiveCodes
import YesMetaZFC.SetTheory.Descriptive.Coding.SequenceCons
import YesMetaZFC.Model.SetTheory.Internal.Theory

section _merged_0_TruthSyntax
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
end _merged_0_TruthSyntax

section _merged_1_TruthTable
/-! # 满足表的行规则

子表合并后可以添入一个父行。任意合格表中的标准行也满足同一个局部规则。
-/

namespace YesMetaZFC.SetTheory.Multiverse.GhTruth
open Definitional.Project Internal
universe u
variable {H : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation H}

noncomputable def column_l (j : Fin 4) : Nat → Nat :=
  [GhSyntax.tag, GhSyntax.left, GhSyntax.right, GhSyntax.rest].get j

attribute [local irreducible] GhSyntax.tag GhSyntax.left GhSyntax.right GhSyntax.rest

structure Decode_d (I : 𝒞.Interpretation H) (g : Fin 4 → H.Domain) (v : Nat → H.Domain) : Prop where
  numeral : ∀ n, Num_d n (v n)
  func : ∀ j, H.IsSetFunction I (g j)
  entry : ∀ j n, H.PairMember I (v n) (v (column_l j n)) (g j)

theorem Decode_d.read_l {g v} (D : Decode_d I g v) (j : Fin 4) (n : Nat) (x : H.Domain) :
    H.PairMember I (v n) x (g j) ↔ x = v (column_l j n) :=
  ⟨fun hx => (D.func j).2 _ _ _ hx (D.entry j n), fun h => h ▸ D.entry j n⟩

variable {g : Fin 4 → H.Domain} {X R E z f : H.Domain}

private theorem line_weaken_l {k Q Q' n S} (h : H.MemberSubset Q Q')
    (line : Line_d I k g X R E z f Q n S) : Line_d I k g X R E z f Q' n S := by
  obtain_dep ⟨o, a, b, A, B, ho, tag, ha, hb, sub, read⟩ := line
  refine_pack ⟨o, a, b, A, B, ho, tag, ha, hb, ?_, read⟩
  by_cases e : k < 4
  · simp [e]
  · simp only [e, decide_false, Bool.false_eq_true, ite_false] at sub ⊢
    exact ⟨sub.1.imp fun p h' => ⟨h'.1, h p h'.2⟩, sub.2.imp fun p h' => ⟨h'.1, h p h'.2⟩⟩

/-- 归并两个子表后添入父行。叶行可从空表开始。 -/
private theorem row_insert_l (Z : H.Models ZF) {k l r S A B n : H.Domain} {i : Nat} (hi : i < 11) (hk : Num_d i k)
    (ht : H.PairMember I n k (g 0)) (hl : H.PairMember I n l (g 1)) (hr : H.PairMember I n r (g 2))
    (children : i < 4 ∨ Row_d I g X R E z f l A ∧ Row_d I g X R E z f r B)
    (read : ∀ b, H.mem b E → (H.mem b S ↔ Test_d I i g X R E z f l r A B b)) :
    Row_d I g X R E z f n S := by
  let K := ZF.modelsKP Z
  have base : ∃ Q, Table_d I g X R E z f Q ∧
      (i < 4 ∨ H.PairMember I l A Q ∧ H.PairMember I r B Q) := by
    rcases children with small | ⟨⟨L, Lt, Lr⟩, ⟨P, Pt, Pr⟩⟩
    · obtain_dep ⟨Q, empty⟩ := KP.exists_empty K
      exact ⟨Q, fun _ _ ⟨p, _, hp⟩ => (empty p hp).elim, Or.inl small⟩
    · obtain_dep ⟨Q, union⟩ := KP.exists_unionOfTwo K L P
      have LQ : H.MemberSubset L Q := fun p h => (union p).mpr (.inl h)
      have PQ : H.MemberSubset P Q := fun p h => (union p).mpr (.inr h)
      refine ⟨Q, ?_, Or.inr ⟨Lr.imp fun p h => ⟨h.1, LQ p h.2⟩, Pr.imp fun p h => ⟨h.1, PQ p h.2⟩⟩⟩
      rintro a b ⟨p, hp, mem⟩
      rcases (union p).mp mem with h | h
      · obtain_dep ⟨j, hj, line⟩ := Lt a b ⟨p, hp, h⟩
        exact ⟨j, hj, line_weaken_l LQ line⟩
      · obtain_dep ⟨j, hj, line⟩ := Pt a b ⟨p, hp, h⟩
        exact ⟨j, hj, line_weaken_l PQ line⟩
  obtain_dep ⟨Q, Qt, children⟩ := base
  obtain_dep ⟨p, hp⟩ := I.total n S
  obtain_dep ⟨D, sing⟩ := KP.exists_singleton K p
  obtain_dep ⟨U, union⟩ := KP.exists_unionOfTwo K Q D
  have QU : H.MemberSubset Q U := fun q h => (union q).mpr (.inl h)
  refine ⟨U, ?_, ⟨p, hp, (union p).mpr (.inr ((sing p).mpr rfl))⟩⟩
  rintro a b ⟨q, hq, mem⟩
  rcases (union q).mp mem with h | h
  · obtain_dep ⟨j, hj, line⟩ := Qt a b ⟨q, hq, h⟩
    exact ⟨j, hj, line_weaken_l QU line⟩
  · have eq := (sing q).mp h
    subst q
    obtain ⟨rfl, rfl⟩ := I.injective hq hp
    refine_pack ⟨i, List.mem_range.mpr hi, k, l, r, A, B, ht, hk, hl, hr, ?_, read⟩
    by_cases small : i < 4
    · simp [small]
    · have ⟨a, b⟩ := children.resolve_left small
      simp only [small, decide_false, Bool.false_eq_true, ite_false]
      exact ⟨a.imp fun q h => ⟨h.1, QU q h.2⟩, b.imp fun q h => ⟨h.1, QU q h.2⟩⟩

theorem row_step_l (Z : H.Models ZF) {v} (D : Decode_d I g v) {n k : Nat} {S : H.Domain}
    (tag : GhSyntax.tag n = k) (hk : k < 11) :
    Row_d I g X R E z f (v n) S ↔
    ∃ A B, (k < 4 ∨ Row_d I g X R E z f (v (GhSyntax.left n)) A ∧
        Row_d I g X R E z f (v (GhSyntax.right n)) B) ∧
      ∀ b, H.mem b E → (H.mem b S ↔
        Test_d I k g X R E z f (v (GhSyntax.left n)) (v (GhSyntax.right n)) A B b) := by
  constructor
  · rintro ⟨Q, table, row⟩
    obtain_dep ⟨j, _, o, l, r, A, B, ho, hnum, hl, hr, child, read⟩ := table _ _ row
    have ot := (D.read_l 0 n o).mp ho
    change o = v (GhSyntax.tag n) at ot
    rw [tag] at ot
    rw [ot] at hnum
    have eq := num_injective_l (ZF.modelsKP Z) hnum (D.numeral k)
    subst j
    have ll : l = v (GhSyntax.left n) := (D.read_l 1 n l).mp hl
    have rr : r = v (GhSyntax.right n) := (D.read_l 2 n r).mp hr
    subst l r
    refine ⟨A, B, ?_, read⟩
    by_cases small : k < 4
    · exact Or.inl small
    · simp only [small, decide_false, Bool.false_eq_true, ite_false] at child
      exact Or.inr ⟨⟨Q, table, child.1⟩, ⟨Q, table, child.2⟩⟩
  · rintro ⟨A, B, child, read⟩
    have ot := D.entry 0 n
    change H.PairMember I (v n) (v (GhSyntax.tag n)) (g 0) at ot
    rw [tag] at ot
    exact row_insert_l Z hk (D.numeral k) ot
      (D.entry 1 n) (D.entry 2 n) child read

theorem test_separation_l (Z : H.Models ZF) (k : Nat) (l r A B : H.Domain) :
    ∃ S, ∀ b, H.mem b E → (H.mem b S ↔ Test_d I k g X R E z f l r A B b) := by
  let ρ : Env H 13 := ⟨fun j => [g 0, g 1, g 2, g 3, X, R, E, z, f, l, r, A, B].get j, fun _ => E⟩
  let a : Fin 4 → Term 14 := fun j => .bound ⟨j.val+1, by omega⟩
  let F := test_m (𝒞 := 𝒞) k a
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 13) .newest
  have hF : F.FreeClosed := by
    apply test_m_freeClosed
    all_goals first | rfl | intro j; rfl
  let φ : UnarySchema 13 := { code := closedₛ[hF] F }
  obtain_dep ⟨S, sep⟩ := ZF.separation_exists_d Z φ ρ E
  refine ⟨S, fun b hb => (sep b).trans ((and_iff_right hb).trans ?_)⟩
  have test := test_sat_l I k Z.1 (ρ.push b) a
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 13) .newest
  have gg : (fun j => (a j).eval (ρ.push b)) = g := by
    funext j
    have cases_j : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases cases_j with rfl | rfl | rfl | rfl <;> rfl
  rw [gg] at test
  exact (UnarySchema.read_open F hF ρ b).trans test

/-- 自然数类型和子行见证已经给定时，分离实际生成该行的真值集。 -/
theorem row_exists_l (Z : H.Models ZF) {v} (D : Decode_d I g v) {n k : Nat} (tag : GhSyntax.tag n = k) (hk : k < 11)
    {A B : H.Domain} (child : k < 4 ∨ Row_d I g X R E z f (v (GhSyntax.left n)) A ∧
      Row_d I g X R E z f (v (GhSyntax.right n)) B) :
    ∃ S, Row_d I g X R E z f (v n) S := by
  obtain_dep ⟨S, read⟩ := test_separation_l (I := I) (g := g) (X := X) (R := R) (E := E) (z := z) (f := f) Z k
    (v (GhSyntax.left n)) (v (GhSyntax.right n)) A B
  exact ⟨S, (row_step_l Z D tag hk).mpr ⟨A, B, child, read⟩⟩

end YesMetaZFC.SetTheory.Multiverse.GhTruth
end _merged_1_TruthTable

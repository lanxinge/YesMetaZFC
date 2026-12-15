import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectHornDerives
import YesMetaZFC.Logic.FirstOrder.Nonlogical.BasicSetTheory.Infinity

/-!
# 递归规则证书到普通 Hilbert 推导

接受证书给出有限闭合行集。拒绝证书必须递归拒绝每个匹配且守卫成立的规则中的
至少一个前提；归纳类型排除了循环借用拒绝结论。对象负向证明消去任意轨迹。
-/
namespace YesMetaZFC.Automation.ObjectHorn
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT QuineEncoding
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

noncomputable def ClosedRows (rules : List Rule) (rows : List Nat) : Prop :=
  ∀ root, root ∈ rows → ∃ rule, rule ∈ rules ∧ ∃ values : Fin rule.arity → Nat,
    (∀ i, values i ≤ root) ∧ root = rule.head.eval values ∧
    (∀ guard, guard ∈ rule.guards → guard.1.eval values < guard.2.eval values) ∧
    (∀ premise, premise ∈ rule.premises → premise.eval values ∈ rows)

noncomputable def Acceptance (rules : List Rule) (root : Nat) : Prop :=
  ∃ rows, root ∈ rows ∧ ClosedRows rules rows

theoremₛ ClosedRows.flatten {rules} (rows : List (List Nat))
    (hRows : ∀ part, part ∈ rows → ClosedRows rules part) : ClosedRows rules rows.flatten := by
  intro root hRoot
  obtain_dep ⟨part, hPart, hRoot⟩ := List.mem_flatten.mp hRoot
  obtain_dep ⟨rule, hRule, values, hBound, hHead, hGuards, hPremises⟩ := hRows part hPart root hRoot
  exact_pack ⟨rule, hRule, values, hBound, hHead, hGuards,
    fun premise hPremise => List.mem_flatten.mpr ⟨part, hPart, hPremises premise hPremise⟩⟩

/-- 汇合各前提的有限闭合证书，保持每一行满足的局部性质。 -/
theorem ClosedRows.of_rule {rules : List Rule} (P : Nat → Prop) (rule : Rule) (hRule : rule ∈ rules)
    (values : Fin rule.arity → Nat)
    (hBound : ∀ i, values i ≤ rule.head.eval values)
    (hGuards : ∀ guard, guard ∈ rule.guards → guard.1.eval values < guard.2.eval values)
    (hHead : P (rule.head.eval values))
    (hPremises : ∀ p ∈ rule.premises, ∃ rows, p.eval values ∈ rows ∧
      ClosedRows rules rows ∧ ∀ x ∈ rows, P x) :
    ∃ rows, rule.head.eval values ∈ rows ∧ ClosedRows rules rows ∧ ∀ x ∈ rows, P x := by
  -- 逐项取证，不需要从任意族中选出一列见证。
  have gather (ps : List (Expr rule.arity))
      (h : ∀ p ∈ ps, ∃ rows, p.eval values ∈ rows ∧ ClosedRows rules rows ∧ ∀ x ∈ rows, P x) :
      ∃ rows, ClosedRows rules rows ∧ (∀ x ∈ rows, P x) ∧ ∀ p ∈ ps, p.eval values ∈ rows := by
    induction ps with
    | nil => exact ⟨List.nil, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    | cons p ps ih =>
      obtain ⟨xs, hp, hx, px⟩ := h p List.mem_cons_self
      obtain ⟨ys, hy, py, hm⟩ := ih (fun x hx => h x (List.mem_cons_of_mem p hx))
      refine ⟨xs ++ ys, ?_, List.forall_mem_append.mpr ⟨px, py⟩, List.forall_mem_cons.mpr
        ⟨List.mem_append_left _ hp, fun x hx => List.mem_append_right _ (hm x hx)⟩⟩
      simpa using ClosedRows.flatten (rules := rules) [xs, ys] (by simp [hx, hy])
  obtain ⟨rows, hc, hp, hm⟩ := gather rule.premises hPremises
  refine ⟨rule.head.eval values :: rows, List.mem_cons_self, ?_, List.forall_mem_cons.mpr ⟨hHead, hp⟩⟩
  intro root hRoot
  cases hRoot with
  | head => exact ⟨rule, hRule, values, hBound, rfl, hGuards,
      fun p h => List.mem_cons_of_mem _ (hm p h)⟩
  | tail _ h =>
    obtain ⟨r, hr, v, hb, he, hg, hs⟩ := hc root h
    exact ⟨r, hr, v, hb, he, hg, fun p h => List.mem_cons_of_mem _ (hs p h)⟩

theoremₛ Acceptance.of_rule {rules} (rule : Rule) (hRule : rule ∈ rules)
    (values : Fin rule.arity → Nat)
    (hBound : ∀ i, values i ≤ rule.head.eval values)
    (hGuards : ∀ guard, guard ∈ rule.guards → guard.1.eval values < guard.2.eval values)
    (hPremises : ∀ premise, premise ∈ rule.premises → Acceptance rules (premise.eval values)) :
    Acceptance rules (rule.head.eval values) := by
  obtain ⟨rows, hm, hc, _⟩ := ClosedRows.of_rule (fun _ => True) rule hRule values hBound hGuards
    trivial (fun p h => by
      obtain ⟨xs, hx, hs⟩ := hPremises p h
      exact ⟨xs, hx, hs, fun _ _ => trivial⟩)
  exact ⟨rows, hm, hc⟩

inductive Rejection (rules : List Rule) : Nat → Prop where
  | intro (root : Nat) (children : Nat → Prop)
      (reject : ∀ rule, rule ∈ rules → ∀ values : Fin rule.arity → Nat,
        (∀ i, values i ≤ root) → root = rule.head.eval values →
        (∀ guard, guard ∈ rule.guards → guard.1.eval values < guard.2.eval values) →
        ∃ premise, premise ∈ rule.premises ∧ children (premise.eval values))
      (childRejections : ∀ child, children child → Rejection rules child) :
      Rejection rules root

theoremₛ Rejection.of_rule {rules} (root : Nat)
    (reject : ∀ rule, rule ∈ rules → ∀ values : Fin rule.arity → Nat,
      (∀ i, values i ≤ root) → root = rule.head.eval values →
      (∀ guard, guard ∈ rule.guards → guard.1.eval values < guard.2.eval values) →
      ∃ premise, premise ∈ rule.premises ∧ Rejection rules (premise.eval values)) :
    Rejection rules root :=
  .intro root (Rejection rules) reject (fun _ h => h)

/-- 闭合行集的任一成员都能在同一个有限集合上重放其产生规则。 -/
theorem ClosedRows.step_derives {T : SetTheory} (C : CertificateCore T)
    (S : FiniteSequenceGraphSupport T) {rules : List Rule} {rows : List Nat}
    (hRows : ClosedRows rules rows) {n : Nat} (hn : n ∈ rows) :
    Derives T [] (step rules (numₘ(n)) (ObjectFiniteSet.term (rows.map (fun x => numₘ(x) : Nat → Code)))) := by
  obtain ⟨r, hr, v, hb, he, hg, hp⟩ := hRows n hn
  rw [step_apply]
  apply anyOf_intro (List.mem_map.mpr ⟨r, hr, rfl⟩)
  apply r.positive C S.contains_successor n _ v hb he hg
  exact fun p h => ObjectFiniteSet.member_intro S (List.mem_map.mpr ⟨p.eval v, hp p h, rfl⟩)

theoremₛ positive {T} (C : CertificateCore T) (S : FiniteSequenceGraphSupport T)
    (hPower : ∀ {φ}, power_set_operator_theory φ → T φ)
    (hInfinity : ∀ {φ}, infinity_theory φ → T φ)
    (rules : List Rule) (root) (rows : List Nat)
    (hRoot : root ∈ rows) (hRows : ClosedRows rules rows) :
    Derives T [] (condition rules (numₘ(root) : Code)) := by
  apply ObjectTrace.positive S hPower (step rules) ωₘ (numₘ(root))
    (rows.map (fun n => numₘ(n))) (List.mem_map.mpr ⟨root, hRoot, rfl⟩)
  · intro row hRow
    obtain ⟨number, _, rfl⟩ := List.mem_map.mp hRow
    balance [FirstOrder.Derives.theory_weaken hInfinity, infinity_finite_numeral_mem_omega]
  · intro row hRow
    obtain ⟨number, hNumber, rfl⟩ := List.mem_map.mp hRow
    exact hRows.step_derives C S hNumber

/-- 拒绝证书在任意上下文、任意对象轨迹处排除根行。 -/
theoremₛ Rejection.not_member .. (C) (A : ArithmeticSupport T)
    {rules} {root} (rejection : Rejection rules root)
    {free} {Γ} (trace : SetOpenTerm free)
    (hClosed : Derives T Γ (ObjectTrace.closed (step rules) trace)) :
    Derives T Γ (¬ₘ ((numₘ(root)) ∈ₘ trace)) := by
  induction rejection with
  | intro root children reject _ ih =>
    have hStepNeg : Derives T Γ (¬ₘ (step rules (numₘ(root)) trace)) := by
      rw [step_apply]
      apply anyOf_negative
      intro φ hφ
      obtain ⟨rule, hRule, rfl⟩ := List.mem_map.mp hφ
      refine_balance [rule.negative]
      intro values hBound hHead hGuards
      obtain_dep ⟨premise, hPremise, hChild⟩ := reject rule hRule values hBound hHead hGuards
      exact ⟨premise, hPremise, ih _ hChild⟩
    exact .neg_intro (.neg_elim (ObjectTrace.closed_elim (step rules) trace (numₘ(root))
      hClosed.context_weaken_cons (.assumption List.mem_cons_self)) hStepNeg.context_weaken_cons)

theoremₛ negative .. (C A) (rejection) :
    Derives T [] (¬ₘ condition rules (numₘ(root) : Code)) :=
  ObjectTrace.negative (step rules) ωₘ root
    (fun _ trace hClosed => rejection.not_member C A trace hClosed)

/-- 有良基下降的失败分支可直接组装拒绝证书；rank 仅用于元层终止证明。 -/
theoremₛ Rejection.of_rank (rules) (bad : Nat → Prop) (rank : Nat → Nat)
    (hStep : ∀ root, bad root → ∀ rule, rule ∈ rules → ∀ values : Fin rule.arity → Nat,
      (∀ i, values i ≤ root) → root = rule.head.eval values →
      (∀ guard, guard ∈ rule.guards → guard.1.eval values < guard.2.eval values) →
      ∃ premise, premise ∈ rule.premises ∧ bad (premise.eval values) ∧
        rank (premise.eval values) < rank root)
    (root) (hBad : bad root) : Rejection rules root := by
  apply Rejection.intro root (fun child => bad child ∧ rank child < rank root)
  · exact hStep root hBad
  · intro child hChild
    balance [Rejection.of_rank, hChild.1]
termination_by rank root

end YesMetaZFC.Automation.ObjectHorn

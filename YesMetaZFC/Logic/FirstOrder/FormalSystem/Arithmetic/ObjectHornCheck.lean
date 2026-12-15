import YesMetaZFC.Logic.FirstOrder.FormalSystem.Arithmetic.ObjectHornValues

/-! # 有良基秩的有限规则图的可计算检查

检查器枚举当前行所界定的有限赋值，并沿严格下降的秩递归。
有限闭合轨迹的语义不自动排除循环；下降条件在这里显式消除这种漏洞。
正负对象推导均由实际布尔检查结果生成，不假设对象模型的自然数是标准的。
-/
namespace YesMetaZFC.Automation.ObjectHorn
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT QuineEncoding
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

/-- 以零槽和后继槽直接拼接有限赋值。 -/
private noncomputable def consValues {n : Nat} (head : Nat) (tail : Fin n → Nat) : Fin (n + 1) → Nat
  | ⟨0, _⟩ => head
  | ⟨k + 1, h⟩ => tail ⟨k, Nat.lt_of_succ_lt_succ h⟩

/-- 完整枚举给定有限界内的变量赋值。 -/
noncomputable def environments (bound : Nat) : (arity : Nat) → List (Fin arity → Nat)
  | 0 => [Fin.elim0]
  | n + 1 => (List.range (bound + 1)).flatMap fun head =>
      (environments bound n).map fun tail => consValues head tail

theoremₛ mem_environments (bound arity : Nat) (values : Fin arity → Nat) :
    values ∈ environments bound arity ↔ ∀ i, values i ≤ bound := by
  induction arity with
  | zero =>
    have h : values = Fin.elim0 := funext (fun i => Fin.elim0 i)
    simp only [environments, List.mem_singleton, h]
    exact ⟨fun _ i => Fin.elim0 i, fun _ => True.intro⟩
  | succ n ih =>
    simp only [environments, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨head, hHead, tail, hTail, rfl⟩ i
      cases i using Fin.cases with
      | zero => balance [Nat.le_of_lt_succ, List.mem_range.mp]
      | succ i => exact (ih tail).mp hTail i
    · intro h
      refine ⟨values 0, List.mem_range.mpr (Nat.lt_succ_of_le (h 0)),
        (fun i => values i.succ), (ih _).mpr (fun i => h i.succ), ?_⟩
      funext i
      cases i using Fin.cases <;> rfl

/-- 只对实际匹配且满足守卫的规则要求严格下降。 -/
noncomputable def Descending (rules : List Rule) (rank : Nat → Nat) : Prop :=
  ∀ rule, rule ∈ rules → ∀ values : Fin rule.arity → Nat,
    (∀ i, values i ≤ rule.head.eval values) →
    (∀ guard, guard ∈ rule.guards → guard.1.eval values < guard.2.eval values) →
    ∀ premise, premise ∈ rule.premises →
      rank (premise.eval values) < rank (rule.head.eval values)

end YesMetaZFC.Automation.ObjectHorn

namespace YesMetaZFC.Automation.ObjectCheckedTrace
open ObjectHorn
set_option autoImplicit false

/-- 局部测试与前提检查共用一次按秩递归。 -/
noncomputable def check (localCheck : Nat → Bool) (rules : List Rule) (rank : Nat → Nat) (root : Nat) : Bool :=
  localCheck root && rules.any fun rule => (environments root rule.arity).any fun values =>
    (root == rule.head.eval values) &&
    rule.guards.all (fun guard => decide (guard.1.eval values < guard.2.eval values)) &&
    rule.premises.all (fun premise =>
      if _h : rank (premise.eval values) < rank root then
        check localCheck rules rank (premise.eval values)
      else false)
termination_by rank root

theoremₛ check_eq_true_iff (localCheck : Nat → Bool) (rules : List Rule) (rank : Nat → Nat)
    (descending : Descending rules rank) (root : Nat) :
    check localCheck rules rank root = true ↔ localCheck root = true ∧
      ∃ rule, rule ∈ rules ∧ ∃ values : Fin rule.arity → Nat,
        (∀ i, values i ≤ root) ∧ root = rule.head.eval values ∧
        (∀ guard, guard ∈ rule.guards → guard.1.eval values < guard.2.eval values) ∧
        (∀ premise, premise ∈ rule.premises → check localCheck rules rank (premise.eval values) = true) := by
  rw [check]
  simp only [List.any_eq_true, Bool.and_eq_true, Nat.beq_eq_true_eq, List.all_eq_true,
    decide_eq_true_eq, mem_environments]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨r, hr, v, hb, ⟨he, hg⟩, hp⟩
    refine ⟨r, hr, v, hb, he, hg, fun p h => ?_⟩
    have h' := hp p h
    split at h'
    · exact h'
    · cases h'
  · rintro ⟨r, hr, v, hb, rfl, hg, hp⟩
    refine ⟨r, hr, v, hb, ⟨rfl, hg⟩, fun p h => ?_⟩
    rw [dite_eq_left (descending r hr v hb hg p h)]
    exact hp p h

/-- 局部重放的正确性沿所有子证明传播到完整检查结果。 -/
theoremₛ check_sound (localCheck rules rank descending) (meaning : Nat → Prop)
    (sound : ∀ rule, rule ∈ rules → ∀ values : Fin rule.arity → Nat,
      (∀ i, values i ≤ rule.head.eval values) →
      (∀ guard, guard ∈ rule.guards → guard.1.eval values < guard.2.eval values) →
      localCheck (rule.head.eval values) = true →
      (∀ premise, premise ∈ rule.premises → meaning (premise.eval values)) →
      meaning (rule.head.eval values))
    (root) (h : check localCheck rules rank root = true) : meaning root := by
  induction root using (measure rank).wf.induction with
  | h root ih =>
    obtain ⟨hl, r, hr, v, hb, rfl, hg, hp⟩ := (check_eq_true_iff localCheck rules rank descending root).mp h
    exact sound r hr v hb hg hl fun p h => ih _ (descending r hr v hb hg p h) (hp p h)

end YesMetaZFC.Automation.ObjectCheckedTrace

namespace YesMetaZFC.Automation.ObjectHorn
open Logic Logic.FirstOrder Logic.FirstOrder.FormalSystem
open Logic.FirstOrder.Nonlogical.BasicSetTheory ProofT QuineEncoding
open scoped Logic.FirstOrder.Nonlogical.BasicSetTheory.Symbols
set_option autoImplicit false

/-- 有限搜索只是参考检查器；其语义不依赖任何对象公式或可证性判断。 -/
noncomputable def check (rules : List Rule) (rank : Nat → Nat) (root : Nat) : Bool :=
  ObjectCheckedTrace.check (fun _ => true) rules rank root

theoremₛ check_eq_true_iff (rules : List Rule) (rank : Nat → Nat)
    (descending : Descending rules rank) (root : Nat) :
    check rules rank root = true ↔
      ∃ rule, rule ∈ rules ∧ ∃ values : Fin rule.arity → Nat,
        (∀ i, values i ≤ root) ∧ root = rule.head.eval values ∧
        (∀ guard, guard ∈ rule.guards → guard.1.eval values < guard.2.eval values) ∧
        (∀ premise, premise ∈ rule.premises → check rules rank (premise.eval values) = true) := by
  simpa only [check, true_and] using
    ObjectCheckedTrace.check_eq_true_iff (fun _ => true) rules rank descending root

/-- 可靠性可按单步规则证明，再沿有限秩传播到整个已接受证明树。 -/
theoremₛ check_sound (rules : List Rule) (rank : Nat → Nat) (descending : Descending rules rank) (meaning : Nat → Prop)
    (sound : ∀ rule, rule ∈ rules → ∀ values : Fin rule.arity → Nat,
      (∀ i, values i ≤ rule.head.eval values) →
      (∀ guard, guard ∈ rule.guards → guard.1.eval values < guard.2.eval values) →
      (∀ premise, premise ∈ rule.premises → meaning (premise.eval values)) →
      meaning (rule.head.eval values))
    (root) (h : check rules rank root = true) : meaning root := by
  exact ObjectCheckedTrace.check_sound (fun _ => true) rules rank descending meaning
    (fun r hr v hb hg _ => sound r hr v hb hg) root h

/-- 把可靠性的解释取为“存在有限闭合行集”。 -/
theoremₛ check_acceptance (rules rank descending root)
    (h : check rules rank root = true) : Acceptance rules root :=
  check_sound rules rank descending (Acceptance rules) Acceptance.of_rule root h

theoremₛ acceptance_check (rules rank descending root)
    (h : Acceptance rules root) : check rules rank root = true := by
  induction root using (measure rank).wf.induction with
  | h root ih =>
    obtain ⟨rows, hm, hc⟩ := h
    obtain ⟨r, hr, v, hb, rfl, hg, hp⟩ := hc root hm
    apply (check_eq_true_iff rules rank descending _).mpr
    exact ⟨r, hr, v, hb, rfl, hg, fun p h =>
      ih _ (descending r hr v hb hg p h) ⟨rows, hp p h, hc⟩⟩

universe u

/-- 有限布尔检查表不全为真时，取一个实际失败项。 -/
theoremₛ exists_check_failure {α : Type u} (items : List α) (checked : α → Bool)
    (hFailure : ¬ ∀ item, item ∈ items → checked item = true) :
    ∃ item, item ∈ items ∧ checked item = false := by
  rw [← List.all_eq_true] at hFailure
  simpa only [Bool.not_eq_true] using List.all_eq_false.mp (Bool.eq_false_iff.mpr hFailure)

theoremₛ check_rejection (rules rank descending root)
    (h : check rules rank root = false) : Rejection rules root := by
  apply Rejection.of_rank rules (fun n => check rules rank n = false) rank ?_ root h
  intro root hFalse rule hRule values hBound hHead hGuards
  have hFailure : ¬ ∀ p ∈ rule.premises, check rules rank (p.eval values) = true :=
    fun hp => Bool.false_ne_true <| hFalse.symm.trans
      ((check_eq_true_iff rules rank descending root).mpr
        ⟨rule, hRule, values, hBound, hHead, hGuards, hp⟩)
  obtain ⟨p, hp, hFail⟩ := exists_check_failure rule.premises
    (fun p => check rules rank (p.eval values)) hFailure
  subst root
  exact ⟨p, hp, hFail, descending rule hRule values hBound hGuards p hp⟩

theoremₛ check_positive {T} (C : CertificateCore T) (S : FiniteSequenceGraphSupport T)
    (hPower : ∀ {φ}, power_set_operator_theory φ → T φ)
    (hInfinity : ∀ {φ}, infinity_theory φ → T φ)
    (rules rank descending root) (h : check rules rank root = true) :
    Derives T [] (condition rules (numₘ(root) : Code)) := by
  balance [positive] via [check_acceptance rules rank descending root h]

theoremₛ check_negative .. (C) (A : ArithmeticSupport T)
    (rules rank descending root) (h : check rules rank root = false) :
    Derives T [] (¬ₘ condition rules (numₘ(root) : Code)) := by balance [negative, check_rejection]

end YesMetaZFC.Automation.ObjectHorn

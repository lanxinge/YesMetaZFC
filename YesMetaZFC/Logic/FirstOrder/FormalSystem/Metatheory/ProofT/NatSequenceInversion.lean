import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.FiniteSequenceExtensionality
import YesMetaZFC.Logic.FirstOrder.Derivation.QuantifierBlock
import YesMetaZFC.Logic.FirstOrder.Derivation.Substitution.Algebra
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.SequenceConditionInversion
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.FiniteSequenceSemantics
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.FiniteSequenceSpaceSemantics
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.PairingInversionDirect
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.SequenceInversion

/-!
# 内在自然数序列反演

本模块迁移自然数序列反演的有限归纳核心。对象项、轨迹项和递归步均使用内在
上下文；有限 numeral 的成员消去由 `CertificateCore` 提供，不再携带旧式
`Admissible`、自由支撑或变量编号参数。
-/

namespace YesMetaZFC
namespace Logic
namespace FirstOrder
namespace FormalSystem
namespace ProofT

open Nonlogical.BasicSetTheory
open scoped Nonlogical.BasicSetTheory.Symbols
open scoped Symbols
open ProofCode
open IntrinsicPairing

set_option autoImplicit false

/-! ## 外部列表辅助 -/

theoremₛ list_snoc_induction
    {α : Type}
    (motive : List α → Prop)
    (hNil : motive [])
    (hSnoc : ∀ list item, motive list → motive (list ++ [item])) :
    ∀ list, motive list := by
  intro list
  have hReverse : ∀ (reverseList : List α), motive reverseList.reverse := by
    intro reverseList
    induction reverseList with
    | nil =>
        simpa using hNil
    | cons item reverseList ih =>
        simpa [List.reverse_cons] using
          hSnoc reverseList.reverse item ih
  simpa using hReverse list.reverse

/-! ## 地面递归步 -/

/-- 规范自然数递归步在对象层直接计算为一个 numeral。 -/
theoremₛ nat_sequence_code_step_numeral_eq
    {T}
    (C : CertificateCore T)
    (accumulator item : Nat) :
    ([] : Context signature []) ⊢ₘ[T]
      Sₘ(godel_pairₘ(numₘ(accumulator), numₘ(item))) ≐ₘ
        numₘ(nat_sequence_code_step accumulator item) := by
  have hPair := C.pair_value accumulator item
  have hStep := successor_term_congr_of_equality
    (godel_pairₘ(numₘ(accumulator), numₘ(item)))
    (numₘ(godel_pair_value accumulator item)) hPair
  simpa [nat_sequence_code_step, finite_numeral_term, successor_term] using hStep

private theoremₛ lift_closed
    {T : SetTheory} {free : SetContext}
    {formula : SetSentence}
    (hFormula :
      ([] : Context signature []) ⊢ₘ[T] formula) :
    ([] : Context signature free) ⊢ₘ[T]
      Formula.renameFree
        (VariableRenaming.empty : VariableRenaming [] free)
        formula := by
  simpa using
    FirstOrder.Derives.free_renaming
      (T := T)
      (ρ := (VariableRenaming.empty : VariableRenaming [] free))
      hFormula

theoremₛ nat_sequence_code_step_numeral_at
    {T : SetTheory}
    (C)
    {free : SetContext}
    {Γ : Context signature free}
    (accumulator item) :
    Γ ⊢ₘ[T]
      Sₘ(godel_pairₘ(numₘ(accumulator), numₘ(item))) ≐ₘ
        numₘ(nat_sequence_code_step accumulator item) := by
  have hGround := nat_sequence_code_step_numeral_eq C accumulator item
  have hFree := lift_closed (free := free) hGround
  have hContext := FirstOrder.Derives.context_weaken
    (Γ := ([] : Context signature free))
    (Δ := Γ) (by intro φ hφ; cases hφ) hFree
  simpa [Formula.renameFree, Formula.rename, Renaming.free,
    Formula.renameMapped, Term.renameMapped, Arguments.renameMapped,
    finite_numeral_term_renameMapped] using hContext

/-- 任意已求值的对象项共用同一个配数递推计算。 -/
theoremₛ nat_sequence_code_step_of_values
    {T : SetTheory} (C)
    {free : SetContext} {Γ : Context signature free}
    {left right : SetOpenTerm free} {accumulator item : Nat}
    (hLeft : Γ ⊢ₘ[T] left ≐ₘ numₘ(accumulator))
    (hRight : Γ ⊢ₘ[T] right ≐ₘ numₘ(item)) :
    Γ ⊢ₘ[T] Sₘ(godel_pairₘ(left, right)) ≐ₘ
      numₘ(nat_sequence_code_step accumulator item) :=
  Metatheory.Derives.equality_trans
    (successor_term_congr_of_equality _ _
      (IntrinsicPairing.pair_congr_of_equalities _ _ _ _ hLeft hRight))
    (nat_sequence_code_step_numeral_at C accumulator item)

theoremₛ numeral_ne_context
    {T : SetTheory}
    (C)
    {free : SetContext}
    {Γ : Context signature free}
    {left right : Nat}
    (hNe : left ≠ right) :
    Γ ⊢ₘ[T] ¬ₘ(numₘ(left) ≐ₘ numₘ(right)) := by
  have hClosed := C.numeral_ne hNe
  have hFree := FirstOrder.Derives.free_renaming
    (T := T)
    (ρ := (VariableRenaming.empty : VariableRenaming [] free))
    hClosed
  have hContext := FirstOrder.Derives.context_weaken
    (Γ := ([] : Context signature free))
    (Δ := Γ) (by intro φ hφ; cases hφ) hFree
  simpa [Formula.renameFree, Formula.rename, Renaming.free,
    Formula.renameMapped, Term.renameMapped, Arguments.renameMapped,
    finite_numeral_term_renameMapped] using hContext

theoremₛ falsum_of_numeral_equality
    {T : SetTheory}
    (C)
    {free : SetContext}
    {Γ : Context signature free}
    {left right : Nat}
    (hNe)
    (hEquality : Γ ⊢ₘ[T] numₘ(left) ≐ₘ numₘ(right)) :
    Γ ⊢ₘ[T] Formula.falsum := by balance [FirstOrder.Derives.neg_elim, numeral_ne_context]

/-! ## 有限前缀反演 -/

/-- 有限码域中的一步编码只需枚举一次；不匹配的 numeral 分支统一排除。 -/
theoremₛ nat_sequence_step_value_elim
    .. (C)
    {free} {Γ}
    (previous value : SetOpenTerm free) (candidate bound : Nat)
    (conclusion : SetOpenFormula free)
    (hPrevious : Γ ⊢ₘ[T] previous ∈ₘ numₘ(bound + 1))
    (hValue : Γ ⊢ₘ[T] value ∈ₘ numₘ(bound))
    (hStep : Γ ⊢ₘ[T] numₘ(candidate) ≐ₘ Sₘ(godel_pairₘ(previous, value)))
    (hBranch : ∀ accumulator, accumulator < bound + 1 →
      ∀ item, item < bound → candidate = nat_sequence_code_step accumulator item →
        (value ≐ₘ numₘ(item)) :: (previous ≐ₘ numₘ(accumulator)) :: Γ ⊢ₘ[T]
          conclusion) :
    Γ ⊢ₘ[T] conclusion := by
  refine_balance [C.member_elim]
  intro accumulator hAccumulator
  refine_balance [C.member_elim bound, FirstOrder.Derives.context_weaken_cons]
  intro item hItem
  have hPreviousEq : (value ≐ₘ numₘ(item)) :: (previous ≐ₘ numₘ(accumulator)) :: Γ
      ⊢ₘ[T] previous ≐ₘ numₘ(accumulator) :=
    FirstOrder.Derives.assumption (by simp)
  have hValueEq : (value ≐ₘ numₘ(item)) :: (previous ≐ₘ numₘ(accumulator)) :: Γ
      ⊢ₘ[T] value ≐ₘ numₘ(item) := FirstOrder.Derives.assumption List.mem_cons_self
  have hCode := FirstOrder.Derives.eq_trans
    (FirstOrder.Derives.context_weaken_cons
      (FirstOrder.Derives.context_weaken_cons hStep))
    (nat_sequence_code_step_of_values C hPreviousEq hValueEq)
  by_cases hMatch : candidate = nat_sequence_code_step accumulator item
  · balance [hBranch]
  · balance [FirstOrder.Derives.falsum_elim, falsum_of_numeral_equality]

/-- 外层编码是把每一项先编码为自然数，再从零折叠配对后继。
沿列表末尾反演时只需排除非空轨迹的零末码，并能从末码恢复前码和末项。
自然数项和整行证明只在这两个局部推导上有别。 -/
theorem sequence_code_prefix_l {T : SetTheory} (C : CertificateCore T)
    {free : SetContext} {Γ : Context signature free}
    (sequence trace : SetOpenTerm free) {α : Type} (encode : α → Nat) (value : α → SetOpenTerm free)
    (xs : List α) (length : Nat)
    (zero : Γ ⊢ₘ[T] (trace ·ₘ numₘ(0)) ≐ₘ numₘ(0))
    (stop : ∀ i, i < length →
      (Γ ⊢ₘ[T] numₘ(0) ≐ₘ (trace ·ₘ numₘ(i + 1))) → Γ ⊢ₘ[T] Formula.falsum)
    (back : ∀ i, i < length → ∀ n a,
      (Γ ⊢ₘ[T] numₘ(nat_sequence_code_step n (encode a)) ≐ₘ (trace ·ₘ numₘ(i + 1))) →
      Γ ⊢ₘ[T] (numₘ(n) ≐ₘ (trace ·ₘ numₘ(i))) ∧ₘ ((sequence ·ₘ numₘ(i)) ≐ₘ value a))
    (last : Γ ⊢ₘ[T] numₘ(nat_sequence_code_value (xs.map encode)) ≐ₘ (trace ·ₘ numₘ(length))) :
    (Γ ⊢ₘ[T] numₘ(length) ≐ₘ numₘ(xs.length)) ∧
      ∀ i (hi : i < xs.length), Γ ⊢ₘ[T] (sequence ·ₘ numₘ(i)) ≐ₘ value (xs[i]'hi) := by
  induction xs using list_snoc_induction generalizing length with
  | hNil =>
    cases length with
    | zero => exact ⟨FirstOrder.Derives.eq_refl _, fun i hi => by simp at hi⟩
    | succ k =>
      have bad := stop k (Nat.lt_succ_self _) last
      exact ⟨bad.falsum_elim, fun _ _ => bad.falsum_elim⟩
  | hSnoc xs a ih =>
    simp only [List.map_append, List.map_cons, List.map_nil, nat_sequence_code_value_append_singleton] at last
    cases length with
    | zero =>
      have bad := falsum_of_numeral_equality C (Nat.succ_ne_zero _) (FirstOrder.Derives.eq_trans last zero)
      exact ⟨bad.falsum_elim, fun _ _ => bad.falsum_elim⟩
    | succ k =>
      have pair := back k (Nat.lt_succ_self _) _ a last
      have pre := ih k (fun i hi => stop i (Nat.lt_succ_of_lt hi))
        (fun i hi => back i (Nat.lt_succ_of_lt hi)) pair.conj_elim_left
      constructor
      · simpa [finite_numeral_term, successor_term] using successor_term_congr_of_equality _ _ pre.1
      · intro i hi
        by_cases h : i < xs.length
        · simpa [List.getElem_append, h] using pre.2 i h
        · have eq : i = xs.length := by
            simp only [List.length_append, List.length_singleton] at hi
            omega
          subst i
          have atEnd := function_application_term_congr_argument_of_equality sequence _ _ pre.1
          simpa [List.getElem_append] using FirstOrder.Derives.eq_trans
            (FirstOrder.Derives.eq_symm atEnd) pair.conj_elim_right

/-- 递归轨迹和末码共同决定自然数序列的有限前缀。 -/
theoremₛ nat_sequence_code_prefix_unique
    ..
    (C)
    {free}
    {Γ}
    (sequence trace : SetOpenTerm free)
    (tokens : List Nat)
    (length bound : Nat)
    (hZero :
      Γ ⊢ₘ[T] (trace ·ₘ numₘ(0)) ≐ₘ numₘ(0))
    (hStep :
      ∀ index, index < length →
        Γ ⊢ₘ[T]
          nat_sequence_code_step_condition
            sequence trace (numₘ(index)))
    (hValueBound :
      ∀ index, index < length →
        Γ ⊢ₘ[T] (sequence ·ₘ numₘ(index)) ∈ₘ numₘ(bound))
    (hTraceBound :
      ∀ index, index ≤ length →
        Γ ⊢ₘ[T] (trace ·ₘ numₘ(index)) ∈ₘ numₘ(bound + 1))
    (hFinal :
      Γ ⊢ₘ[T]
        numₘ(nat_sequence_code_value tokens) ≐ₘ
          (trace ·ₘ numₘ(length))) :
    (Γ ⊢ₘ[T] numₘ(length) ≐ₘ numₘ(tokens.length)) ∧
      (∀ index (hIndex : index < tokens.length),
        Γ ⊢ₘ[T]
          (sequence ·ₘ numₘ(index)) ≐ₘ
            numₘ(tokens[index]'hIndex)) := by
  have cut i (hi : i < length) target conclusion
      (last : Γ ⊢ₘ[T] numₘ(target) ≐ₘ (trace ·ₘ numₘ(i + 1))) :=
    nat_sequence_step_value_elim C (trace ·ₘ numₘ(i)) (sequence ·ₘ numₘ(i))
      target bound conclusion (hTraceBound i (Nat.le_of_lt hi)) (hValueBound i hi)
      (FirstOrder.Derives.eq_trans last (hStep i hi))
  refine sequence_code_prefix_l C sequence trace id (fun n => numₘ(n)) tokens length hZero ?_ ?_ ?_
  · intro i hi last
    apply cut i hi 0 _ last
    intro _ _ _ _ impossible
    exact Nat.noConfusion impossible
  · intro i hi n a last
    apply cut i hi (nat_sequence_code_step n a) _ last
    intro m _ b _ eq
    obtain ⟨rfl, rfl⟩ := godel_pair_value_eq_iff.mp (Nat.succ.inj eq)
    exact FirstOrder.Derives.conj_intro
      (FirstOrder.Derives.eq_symm (FirstOrder.Derives.assumption (by simp)))
      (FirstOrder.Derives.assumption List.mem_cons_self)
  · simpa only [List.map_id] using hFinal

/-! ## 完整自然数序列回放 -/

/-- 将递归轨迹数据直接回放为规范自然数有限图。 -/
theoremₛ nat_sequence_code_replay_of_data
    ..
    (C)
    (S : FiniteSequenceEvaluationSupport T)
    {free}
    {Γ}
    (sequence trace tokens length bound)
    (hFunction : Γ ⊢ₘ[T] is_function_formula sequence)
    (hDomain : Γ ⊢ₘ[T]
      domₘ(sequence) ≐ₘ numₘ(length))
    (hZero hStep hValueBound hTraceBound hFinal) :
    Γ ⊢ₘ[T] sequence ≐ₘ nat_sequence_graph_term tokens := by
  have hUnique := nat_sequence_code_prefix_unique C sequence trace tokens
    length bound hZero hStep hValueBound hTraceBound hFinal
  apply function_equality_of_finite_values C.toFiniteCore S sequence
    (tokens.map (fun token => numₘ(token))) hFunction
  · simpa only [List.length_map] using FirstOrder.Derives.eq_trans hDomain hUnique.1
  · intro index hIndex
    simpa only [List.getElem_map] using hUnique.2 index
      (by simpa only [List.length_map] using hIndex)

/-! ## 自然数序列条件的直接唯一性 -/

/-- 序列空间给出函数性，末码的后继给出长度的有限界。
只枚举一次定义域；每个分支都保留原来的轨迹存在式和码等式。 -/
theorem sequence_length_cases_l {T : SetTheory} (C : CertificateCore T)
    (S : FiniteSequenceSpaceSupport T) {free : SetContext} {Γ : Context signature free}
    (A sequence code : SetOpenTerm free) (bound : Nat)
    {trace conclusion : SetOpenFormula free}
    (nonempty : Γ ⊢ₘ[T] A ≠ₘ ∅ₘ) (member : Γ ⊢ₘ[T] sequence ∈ₘ seq_spaceₘ(A))
    (size : Γ ⊢ₘ[T] sequence_domain_code_bound sequence code)
    (eq : Γ ⊢ₘ[T] code ≐ₘ numₘ(bound)) (witness : Γ ⊢ₘ[T] trace)
    (replay : ∀ n, let Δ := (domₘ(sequence) ≐ₘ numₘ(n)) :: Γ
      (Δ ⊢ₘ[T] trace) → (Δ ⊢ₘ[T] is_function_formula sequence) →
      (Δ ⊢ₘ[T] domₘ(sequence) ≐ₘ numₘ(n)) → (Δ ⊢ₘ[T] code ≐ₘ numₘ(bound)) →
      Δ ⊢ₘ[T] conclusion) : Γ ⊢ₘ[T] conclusion := by
  have finite := finite_sequence_member_condition_implies_finite_sequence S A sequence
    (sequence_space_member_implies_member_condition S A sequence nonempty member)
  have fn := finite.conj_elim_left
  have up := successor_term_congr_of_equality code (numₘ(bound)) eq
  have dom := FirstOrder.Derives.iff_elim_left
    (membership_right_iff_of_equality (domₘ(sequence)) _ _ up) size
  apply C.member_elim (bound + 1) (domₘ(sequence)) conclusion dom
  intro n _
  exact replay n witness.context_weaken_cons fn.context_weaken_cons
    (FirstOrder.Derives.assumption List.mem_cons_self) eq.context_weaken_cons

/-- 内在自然数序列条件与规范 numeral 码直接决定规范有限图。 -/
theoremₛ nat_sequence_code_condition_unique_of_code_equality
    ..
    (C)
    (S : FiniteSequenceSpaceSupport T)
    {free}
    {Γ}
    (sequence code : SetOpenTerm free)
    (tokens)
    (hCondition : Γ ⊢ₘ[T]
      nat_sequence_code_condition sequence code)
    (hCodeEquality : Γ ⊢ₘ[T]
      code ≐ₘ numₘ(nat_sequence_code_value tokens)) :
    Γ ⊢ₘ[T] sequence ≐ₘ nat_sequence_graph_term tokens := by
  let bound := nat_sequence_code_value tokens
  have parts := nat_sequence_code_condition_parts sequence code hCondition
  have nonempty := FirstOrder.Derives.imp_elim
    (FirstOrder.Derives.theory_weaken S.toArithmeticSupport.contains_empty_set
      (member_implies_set_nonempty code ωₘ)) parts.code_omega
  refine sequence_length_cases_l C S ωₘ sequence code bound nonempty parts.sequence_space
    parts.domain_code_bound hCodeEquality parts.trace_exists ?_
  intro n Δ witness fn dom eq
  apply nat_sequence_code_trace_elim sequence code witness
  intro P
  let Ξ := nat_sequence_trace_context Δ sequence code
  let s := sequence.weakenFree SetSort.set
  let c := code.weakenFree SetSort.set
  have lift {φ : SetOpenFormula free} (h : Δ ⊢ₘ[T] φ) : Ξ ⊢ₘ[T] φ.weakenFree SetSort.set :=
    (fresh_context_weaken h).context_weaken_cons
  have hd : Ξ ⊢ₘ[T] domₘ(s) ≐ₘ numₘ(n) := by simpa [s] using lift dom
  have hc : Ξ ⊢ₘ[T] c ≐ₘ numₘ(bound) := by simpa [c] using lift eq
  have values : Ξ ⊢ₘ[T] nat_sequence_value_code_bound s c := by
    simpa [s, c, nat_sequence_value_code_bound, Formula.LevyBound.boundedForall,
      Formula.LevyBound.membership, Formula.weakenFree, Formula.rename, Renaming.weakenFree,
      Renaming.free, Formula.renameMapped, Term.renameMapped, Arguments.renameMapped,
      Term.weakenFree_weakenBound] using! lift parts.value_code_bound.context_weaken_cons
  have index i (hi : i < n) := row_index_mem_of_domain S.toArithmeticSupport s n i hd hi
  have step i (hi : i < n) :=
    nat_sequence_code_step_condition_at s nat_sequence_trace_term (numₘ(i)) P.step (index i hi)
  have value i (hi : i < n) := FirstOrder.Derives.iff_elim_left
    (membership_right_iff_of_equality (s ·ₘ numₘ(i)) c (numₘ(bound)) hc)
    (nat_sequence_value_code_bound_at s c (numₘ(i)) values (index i hi))
  have data := sequence_trace_numeral_data S.toArithmeticSupport s nat_sequence_trace_term c n bound
    hd hc P.domain_eq P.code_bound P.final_code
  have result := nat_sequence_code_replay_of_data C S.toFiniteSequenceEvaluationSupport
    s nat_sequence_trace_term tokens n bound (lift fn) hd P.zero_value step value data.1 data.2
  simpa [s, nat_sequence_graph_term, standard_sequence_from_weakenFree,
    finite_numeral_term_weakenFree, Function.comp_def] using! result

end ProofT
end FormalSystem
end FirstOrder
end Logic
end YesMetaZFC

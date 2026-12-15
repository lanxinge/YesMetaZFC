import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.NatSequenceInversion
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.IntrinsicProofRows

/-!
# 内在二维证明序列反演

二维编码的行码和轨迹见证均由规范 free 上下文承载。本模块只保留有限码穷尽、
配对反演和行内自然数序列唯一性，不再引入变量编号、新鲜性或良构桥接。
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

/-! ## 单步有限反演 -/

/--
穷尽二维递推末步中的轨迹前值和行码；不匹配的标准码分支直接由 numeral 判异关闭。
-/
theoremₛ proof_sequence_step_code_elim
    {T : SetTheory}
    (C : CertificateCore T)
    {free : SetContext}
    {Γ : Context signature free}
    (sequence trace code : SetOpenTerm free)
    (targetCode index bound : Nat)
    {conclusion : SetOpenFormula free}
    (hCodeEquality : Γ ⊢ₘ[T] code ≐ₘ numₘ(bound))
    (hStep : Γ ⊢ₘ[T]
      proof_sequence_code_row_condition
        sequence trace code (numₘ(index)))
    (hTraceBound : Γ ⊢ₘ[T]
      (trace ·ₘ numₘ(index)) ∈ₘ numₘ(bound + 1))
    (hFinal : Γ ⊢ₘ[T]
      numₘ(targetCode) ≐ₘ (trace ·ₘ numₘ(index + 1)))
    (hBranch :
      ∀ accumulator, accumulator < bound + 1 →
        ∀ item, item < bound →
          targetCode = nat_sequence_code_step accumulator item →
          (proof_sequence_row_code_term ≐ₘ numₘ(item)) ::
            ((trace.weakenFree SetSort.set ·ₘ numₘ(index)) ≐ₘ
              numₘ(accumulator)) ::
            proof_sequence_row_context Γ
              sequence trace code (numₘ(index))
              ⊢ₘ[T] nat_sequence_code_condition
                (sequence.weakenFree SetSort.set ·ₘ numₘ(index))
                proof_sequence_row_code_term →
          (proof_sequence_row_code_term ≐ₘ numₘ(item)) ::
            ((trace.weakenFree SetSort.set ·ₘ numₘ(index)) ≐ₘ
              numₘ(accumulator)) ::
            proof_sequence_row_context Γ
              sequence trace code (numₘ(index))
              ⊢ₘ[T] conclusion.weakenFree SetSort.set) :
    Γ ⊢ₘ[T] conclusion := by
  exact proof_sequence_code_row_elim
    sequence trace code (numₘ(index)) hStep (by
      intro P
      let Ξ : Context signature (SetSort.set :: free) :=
        proof_sequence_row_context Γ sequence trace code (numₘ(index))
      change Ξ ⊢ₘ[T] conclusion.weakenFree SetSort.set
      have lift_to_row :
          ∀ {formula : SetOpenFormula free},
            Γ ⊢ₘ[T] formula →
              Ξ ⊢ₘ[T] formula.weakenFree SetSort.set := by
        intro formula hFormula
        simpa [Ξ, proof_sequence_row_context] using
          FirstOrder.Derives.context_weaken_cons
            (fresh_context_weaken hFormula)
      have hCodeEqualityXi : Ξ ⊢ₘ[T]
          code.weakenFree SetSort.set ≐ₘ numₘ(bound) := by
        simpa using lift_to_row hCodeEquality
      have hRowCodeBound : Ξ ⊢ₘ[T]
          proof_sequence_row_code_term ∈ₘ numₘ(bound) :=
        FirstOrder.Derives.iff_elim_left
          (membership_right_iff_of_equality
            proof_sequence_row_code_term
            (code.weakenFree SetSort.set) (numₘ(bound))
            hCodeEqualityXi)
          P.row_code_mem
      have hTraceBoundXi : Ξ ⊢ₘ[T]
          (trace.weakenFree SetSort.set ·ₘ numₘ(index)) ∈ₘ
            numₘ(bound + 1) := by
        simpa using lift_to_row hTraceBound
      have hOuter : Ξ ⊢ₘ[T]
          (trace.weakenFree SetSort.set ·ₘ Sₘ(numₘ(index))) ≐ₘ
            Sₘ(godel_pairₘ(trace.weakenFree SetSort.set ·ₘ numₘ(index),
              proof_sequence_row_code_term)) := by
        simpa [proof_sequence_code_step_condition] using!
          FirstOrder.Derives.conj_elim_right P.row_condition
      have hFinalXi : Ξ ⊢ₘ[T] numₘ(targetCode) ≐ₘ
          (trace.weakenFree SetSort.set ·ₘ numₘ(index + 1)) := by
        simpa using lift_to_row hFinal
      refine_balance [nat_sequence_step_value_elim, (FirstOrder.Derives.eq_trans hFinalXi hOuter)]
      intro accumulator hAccumulator item hItem hMatch
      refine_balance [hBranch]
      simpa [proof_sequence_code_step_condition] using!
        FirstOrder.Derives.context_weaken_cons
          (FirstOrder.Derives.context_weaken_cons
            (FirstOrder.Derives.conj_elim_left P.row_condition)))

/-! ## 有限前缀反演 -/

/-- 二维递归轨迹和末码共同决定证明行序列的有限前缀。 -/
theoremₛ proof_sequence_code_prefix_unique
    ..
    (C)
    (S : FiniteSequenceSpaceSupport T)
    {free}
    {Γ}
    (sequence trace code)
    (rows : List (List Nat))
    (length bound : Nat)
    (hZero : Γ ⊢ₘ[T]
      (trace ·ₘ numₘ(0)) ≐ₘ numₘ(0))
    (hStep : ∀ index, index < length →
      Γ ⊢ₘ[T]
        proof_sequence_code_row_condition
          sequence trace code (numₘ(index)))
    (hTraceBound : ∀ index, index ≤ length →
      Γ ⊢ₘ[T]
        (trace ·ₘ numₘ(index)) ∈ₘ numₘ(bound + 1))
    (hCodeEquality)
    (hFinal : Γ ⊢ₘ[T]
      numₘ(proof_sequence_code_value rows) ≐ₘ
        (trace ·ₘ numₘ(length))) :
    (Γ ⊢ₘ[T] numₘ(length) ≐ₘ numₘ(rows.length)) ∧
      (∀ index (hIndex : index < rows.length),
        Γ ⊢ₘ[T]
          (sequence ·ₘ numₘ(index)) ≐ₘ
            nat_sequence_graph_term (rows[index]'hIndex)) := by
  refine sequence_code_prefix_l C sequence trace nat_sequence_code_value nat_sequence_graph_term
    rows length hZero ?_ ?_ hFinal
  · intro i hi last
    apply proof_sequence_step_code_elim C sequence trace code 0 i bound
      hCodeEquality (hStep i hi) (hTraceBound i (Nat.le_of_lt hi)) last
    intro _ _ _ _ impossible _
    exact Nat.noConfusion impossible
  · intro i hi n row last
    apply proof_sequence_step_code_elim C sequence trace code
      (nat_sequence_code_step n (nat_sequence_code_value row)) i bound
      hCodeEquality (hStep i hi) (hTraceBound i (Nat.le_of_lt hi)) last
    intro m _ a _ eq inner
    obtain ⟨rfl, rfl⟩ := godel_pair_value_eq_iff.mp (Nat.succ.inj eq)
    -- 外码确定行码后，直接在行见证的上下文中反演这一个自然数序列。
    have line := nat_sequence_code_condition_unique_of_code_equality C S
      (sequence.weakenFree SetSort.set ·ₘ numₘ(i)) proof_sequence_row_code_term row inner
      (FirstOrder.Derives.assumption List.mem_cons_self)
    simpa [nat_sequence_graph_term, standard_sequence_from_weakenFree,
      finite_numeral_term_weakenFree, Function.comp_def] using
      FirstOrder.Derives.conj_intro (FirstOrder.Derives.eq_symm
        (FirstOrder.Derives.assumption (List.mem_cons_of_mem _ List.mem_cons_self))) line

/-! ## 回放数据到规范二维序列 -/

/-- 将已经打开的二维编码数据收束为规范行序列。 -/
theoremₛ proof_sequence_code_replay_of_data
    ..
    (C S)
    (sequence trace code rows length bound)
    (hFunction : Γ ⊢ₘ[T] is_function_formula sequence)
    (hDomain : Γ ⊢ₘ[T]
      domₘ(sequence) ≐ₘ numₘ(length))
    (hZero hStep hTraceBound hCodeEquality hFinal) :
    Γ ⊢ₘ[T] sequence ≐ₘ proof_sequence_graph_term rows := by
  have hUnique := proof_sequence_code_prefix_unique C S sequence trace code rows
    length bound hZero hStep hTraceBound hCodeEquality hFinal
  apply function_equality_of_finite_values C.toFiniteCore S.toFiniteSequenceEvaluationSupport
    sequence (rows.map (fun row => nat_sequence_graph_term row)) hFunction
  · simpa only [List.length_map] using FirstOrder.Derives.eq_trans hDomain hUnique.1
  · intro index hIndex
    simpa only [List.getElem_map] using hUnique.2 index
      (by simpa only [List.length_map] using hIndex)

/-- 内在证明序列条件与规范 numeral 码直接决定规范二维有限图。 -/
theoremₛ proof_sequence_code_condition_unique_of_code_equality
    ..
    (C)
    (S : IntrinsicProofRowSupport T)
    {free}
    {Γ}
    (sequence code rows)
    (hCondition : Γ ⊢ₘ[T]
      proof_sequence_code_condition sequence code)
    (hCodeEquality : Γ ⊢ₘ[T]
      code ≐ₘ numₘ(proof_sequence_code_value rows)) :
    Γ ⊢ₘ[T] sequence ≐ₘ proof_sequence_graph_term rows := by
  let bound := proof_sequence_code_value rows
  have parts := proof_sequence_code_condition_parts sequence code hCondition
  have A := S.toFiniteSequenceSpaceSupport
  refine sequence_length_cases_l C A syntax_formula_code_set_term sequence code bound
    (intrinsic_proof_row_formula_code_nonempty S) parts.sequence_space parts.domain_code_bound
    hCodeEquality parts.trace_condition ?_
  intro n Δ witness fn dom eq
  apply proof_sequence_code_trace_elim sequence code witness
  intro P
  let Ξ := proof_sequence_trace_context Δ sequence code
  let s := sequence.weakenFree SetSort.set
  let c := code.weakenFree SetSort.set
  have lift {φ : SetOpenFormula free} (h : Δ ⊢ₘ[T] φ) : Ξ ⊢ₘ[T] φ.weakenFree SetSort.set :=
    (fresh_context_weaken h).context_weaken_cons
  have hd : Ξ ⊢ₘ[T] domₘ(s) ≐ₘ numₘ(n) := by simpa [s] using lift dom
  have hc : Ξ ⊢ₘ[T] c ≐ₘ numₘ(bound) := by simpa [c] using lift eq
  have step i (hi : i < n) :=
    proof_sequence_code_row_condition_at s proof_sequence_trace_term c (numₘ(i)) P.pointwise
      (row_index_mem_of_domain A.toArithmeticSupport s n i hd hi)
  have data := sequence_trace_numeral_data A.toArithmeticSupport s proof_sequence_trace_term c n bound
    hd hc P.domain_eq P.code_bound P.final_code
  have result := proof_sequence_code_replay_of_data C A s proof_sequence_trace_term c
    rows n bound (lift fn) hd P.zero_value step data.1 hc data.2
  simpa [s, proof_sequence_graph_term, nat_sequence_graph_term, standard_sequence_from_weakenFree,
    finite_numeral_term_weakenFree, Function.comp_def] using! result

end ProofT
end FormalSystem
end FirstOrder
end Logic
end YesMetaZFC

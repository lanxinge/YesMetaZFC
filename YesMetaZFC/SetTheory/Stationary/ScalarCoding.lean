import YesMetaZFC.SetTheory.Stationary.FullFine
import YesMetaZFC.SetTheory.Card.FiniteSequenceJoin
import YesMetaZFC.SetTheory.Notation

/-! # 可数有限元规则的实际标量编码

规则 i 由 i 个 c₀、一个分隔符 c₁ 以及原参数列编码。前缀长度和规则编号均是
模型内部自然数；构造使用实际常值图、追加和拼接，不作宿主长度递归。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate_rule sc_succ := Formula.satisfies_isSuccessor_iff
set_predicate_rule sc_add := Formula.satisfies_isOrdinalAddition_iff
set_predicate_rule sc_tail := fs_tail_sat_l

set_predicate Sc_code_d / sc_code_m (ω X c₀ c₁ i s t) in M using I :=
  ⟪i ∈ ω ∧ ∃ n j k, n ∈ ω ∧ j ∈ ω ∧ k ∈ ω ∧ sc_succ(j, i) ∧ sc_add(k, j, n) ∧
    st_fn_to(s, n, X) ∧ st_fn_to(t, k, X) ∧
    (∀ a ∈ i, st_pair_mem(a, c₀, t)) ∧ st_pair_mem(i, c₁, t) ∧ sc_tail(j, n, t, s)⟫

theorem sc_code_exists_l (hZF : M.Models ZF) {ω X c₀ c₁ i n s : M.Domain}
    (hω : M.IsOmega ω) (hi : M.mem i ω) (hn : M.mem n ω)
    (h₀ : M.mem c₀ X) (h₁ : M.mem c₁ X) (hs : M.IsSetFunctionFromTo I s n X) :
    ∃ t, Sc_code_d I ω X c₀ c₁ i s t := by
  obtain ⟨p, hp, constant⟩ := ZF.exists_constantFunction hZF I (source := i) h₀
  obtain ⟨j, q, hj, hq, ending⟩ := ZF.fseq_end_exists_l I hZF hω hi hp h₁
  obtain ⟨j', i', ending⟩ := ending
  have eq := ending.source.2.2.2.eq hZF.1 hq.2.1
  subst j'
  have eq := ending.prefix_sequence.2.2.2.eq hZF.1 hp.2.1
  subst i'
  obtain ⟨k, t, hk, add, ht, cut, tail⟩ := ZF.fseq_join_l I hZF hω hj hn hq hs
  refine ⟨t, hi, n, j, k, hn, hj, hk, ending.length_successor, add, hs, ht, ?_, ?_, tail⟩
  · intro a ha
    exact ((cut.2 a c₀).mp ((ending.prefix_restriction.2 a c₀).mp
      ((constant a c₀).mpr ⟨ha, rfl⟩)).2).2
  · exact ((cut.2 i c₁).mp ending.last_value).2

theorem Sc_code_d.mono_l {ω X Y c₀ c₁ i s t : M.Domain} (sub : M.MemberSubset X Y)
    (h : Sc_code_d I ω X c₀ c₁ i s t) : Sc_code_d I ω Y c₀ c₁ i s t := by
  obtain ⟨hi, n, j, k, hn, hj, hk, succ, add, hs, ht, pre, last, tail⟩ := h
  have up {F n} (hF : M.IsSetFunctionFromTo I F n X) : M.IsSetFunctionFromTo I F n Y :=
    ⟨hF.1, hF.2.1, fun a ha => (hF.2.2 a ha).imp (fun x hx => ⟨sub x hx.1, hx.2⟩)⟩
  exact ⟨hi, n, j, k, hn, hj, hk, succ, add, up hs, up ht, pre, last, tail⟩

/-- 首个分隔符固定规则编号；固定前缀后的平移尾列也唯一。 -/
theorem sc_code_unique_l (hZF : M.Models ZF) {ω X c₀ c₁ i i' s s' t : M.Domain}
    (hω : M.IsOmega ω) (ne : c₀ ≠ c₁) (h : Sc_code_d I ω X c₀ c₁ i s t)
    (h' : Sc_code_d I ω X c₀ c₁ i' s' t) : i = i' ∧ s = s' := by
  obtain ⟨hi, n, j, k, hn, hj, hk, succ, add, hs, ht, pre, last, tail⟩ := h
  obtain ⟨hi', n', j', k', hn', hj', hk', succ', add', hs', ht', pre', last', tail'⟩ := h'
  have eqi : i = i' := by
    rcases (hω.isOrdinal (ZF.modelsKP hZF)).wellOrder.linear.compare i hi i' hi' with eq | lt | gt
    · exact hZF.1.eq_of_same_members i i' eq
    · exact (ne ((ht.1.2 i c₁ c₀ last (pre' i lt)).symm)).elim
    · exact (ne (ht.1.2 i' c₀ c₁ (pre i' gt) last')).elim
  subst i'
  have eqj := Structure.SuccessorOf.eq hZF.1 succ' succ
  subst j'
  have eqk := ht'.2.1.eq hZF.1 ht.2.1
  subst k'
  have eqn := ZF.ordinalAddition_right_injective hZF I
    (hω.members_areOrdinals (ZF.modelsKP hZF) j hj)
    (hω.members_areOrdinals (ZF.modelsKP hZF) n hn)
    (hω.members_areOrdinals (ZF.modelsKP hZF) n' hn') add add'
  subst n'
  exact ⟨rfl, fs_tail_unique_l I hZF.1 tail tail'⟩

theorem Sc_code_d.nonempty_l {ω X c₀ c₁ i s t : M.Domain}
    (h : Sc_code_d I ω X c₀ c₁ i s t) : ∃ z, M.mem z t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, last, _⟩ := h
  exact last.elim (fun z hz => ⟨z, hz.2⟩)

theorem Sc_code_d.source_l {ω X S c₀ c₁ i s t : M.Domain} (hS : Fseq_space_d I ω X S)
    (h : Sc_code_d I ω X c₀ c₁ i s t) : M.mem i ω ∧ M.mem s S := by
  obtain ⟨hi, n, j, k, hn, _, _, _, _, hs, _⟩ := h
  exact ⟨hi, (hS s).mpr ⟨n, hn, hs⟩⟩

theorem sc_code_not_one_l (hE : Extensional M) {ω X z c₀ c₁ i s t : M.Domain}
    (hz : ∀ p, ¬ M.mem p z) (ne : c₀ ≠ c₁) (h : Sc_code_d I ω X c₀ c₁ i s t) :
    ¬ Fseq_end_d I ω t z c₀ := by
  intro one
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, last, _⟩ := h
  have domain := (Structure.IsSequenceOfLength.empty I hz).2.2
  rcases (Fseq_end_d.entries_l I hE one domain i c₁).mp last with edge | ⟨_, eq⟩
  · exact edge.elim (fun p hp => hz p hp.2)
  · exact ne eq.symm

end YesMetaZFC.SetTheory.Stationary

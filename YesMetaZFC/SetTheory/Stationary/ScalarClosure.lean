import YesMetaZFC.SetTheory.Stationary.FullFine
import YesMetaZFC.SetTheory.Card.FiniteSequenceJoin
import YesMetaZFC.SetTheory.Notation
import YesMetaZFC.SetTheory.FinitaryHullSyntax
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_ScalarCoding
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
  obtain_dep ⟨p, hp, constant⟩ := ZF.exists_constantFunction hZF I (source := i) h₀
  obtain_dep ⟨j, q, hj, hq, ending⟩ := ZF.fseq_end_exists_l I hZF hω hi hp h₁
  obtain_dep ⟨j', i', ending⟩ := ending
  have eq := ending.source.2.2.2.eq hZF.1 hq.2.1
  subst j'
  have eq := ending.prefix_sequence.2.2.2.eq hZF.1 hp.2.1
  subst i'
  obtain_dep ⟨k, t, hk, add, ht, cut, tail⟩ := ZF.fseq_join_l I hZF hω hj hn hq hs
  refine_pack ⟨t, hi, n, j, k, hn, hj, hk, ending.length_successor, add, hs, ht, ?_, ?_, tail⟩
  · intro a ha
    exact ((cut.2 a c₀).mp ((ending.prefix_restriction.2 a c₀).mp
      ((constant a c₀).mpr ⟨ha, rfl⟩)).2).2
  · exact ((cut.2 i c₁).mp ending.last_value).2

theorem Sc_code_d.mono_l {ω X Y c₀ c₁ i s t : M.Domain} (sub : M.MemberSubset X Y)
    (h : Sc_code_d I ω X c₀ c₁ i s t) : Sc_code_d I ω Y c₀ c₁ i s t := by
  obtain_dep ⟨hi, n, j, k, hn, hj, hk, succ, add, hs, ht, pre, last, tail⟩ := h
  have up {F n} (hF : M.IsSetFunctionFromTo I F n X) : M.IsSetFunctionFromTo I F n Y :=
    ⟨hF.1, hF.2.1, fun a ha => (hF.2.2 a ha).imp (fun x hx => ⟨sub x hx.1, hx.2⟩)⟩
  exact_pack ⟨hi, n, j, k, hn, hj, hk, succ, add, up hs, up ht, pre, last, tail⟩

/-- 首个分隔符固定规则编号；固定前缀后的平移尾列也唯一。 -/
theorem sc_code_unique_l (hZF : M.Models ZF) {ω X c₀ c₁ i i' s s' t : M.Domain}
    (hω : M.IsOmega ω) (ne : c₀ ≠ c₁) (h : Sc_code_d I ω X c₀ c₁ i s t)
    (h' : Sc_code_d I ω X c₀ c₁ i' s' t) : i = i' ∧ s = s' := by
  obtain_dep ⟨hi, n, j, k, hn, hj, hk, succ, add, hs, ht, pre, last, tail⟩ := h
  obtain_dep ⟨hi', n', j', k', hn', hj', hk', succ', add', hs', ht', pre', last', tail'⟩ := h'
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
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, last, _⟩ := h
  exact last.elim (fun z hz => ⟨z, hz.2⟩)

theorem Sc_code_d.source_l {ω X S c₀ c₁ i s t : M.Domain} (hS : Fseq_space_d I ω X S)
    (h : Sc_code_d I ω X c₀ c₁ i s t) : M.mem i ω ∧ M.mem s S := by
  obtain_dep ⟨hi, n, j, k, hn, _, _, _, _, hs, _⟩ := h
  exact ⟨hi, (hS s).mpr ⟨n, hn, hs⟩⟩

theorem sc_code_not_one_l (hE : Extensional M) {ω X z c₀ c₁ i s t : M.Domain}
    (hz : ∀ p, ¬ M.mem p z) (ne : c₀ ≠ c₁) (h : Sc_code_d I ω X c₀ c₁ i s t) :
    ¬ Fseq_end_d I ω t z c₀ := by
  intro one
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, last, _⟩ := h
  have domain := (Structure.IsSequenceOfLength.empty I hz).2.2
  rcases (Fseq_end_d.entries_l I hE one domain i c₁).mp last with edge | ⟨_, eq⟩
  · exact edge.elim (fun p hp => hz p hp.2)
  · exact ne eq.symm

end YesMetaZFC.SetTheory.Stationary
end _merged_0_ScalarCoding

section _merged_1_ScalarClosure
/-! # 将可数规则实际压成单一标量闭包函数

空列与单列先强制两个编号点进入闭点，再以实际内部有限码调度全部规则。
单点载体直接使用常值函数；空载体与给定规则图的全定义性矛盾。
所有对象由 ZF 的函数图构造生成，不假设闭包函数已经存在。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate_rule sc_pair := OrderedPairConvention.Interpretation.satisfies_code_iff

set_predicate Sc_value_d / sc_value_m (ω X z c₀ c₁ K t x) in M using I :=
  ⟪(st_end(ω, t, z, c₀) ∧ st_eq(x, c₁)) ∨
    (∃ i s p, Sc_code_d(ω, X, c₀, c₁, i, s, t) ∧ sc_pair(p, i, s) ∧ st_pair_mem(p, x, K)) ∨
    (¬ st_end(ω, t, z, c₀) ∧ ¬ (∃ i s, Sc_code_d(ω, X, c₀, c₁, i, s, t)) ∧ st_eq(x, c₀))⟫

/-- 有两个不同编号点时，规范分支逐点给出真正的标量函数图。 -/
theorem sc_function_exists_l (hZF : M.Models ZF) {ω X S D K z c₀ c₁ : M.Domain}
    (hω : M.IsOmega ω) (hS : Fseq_space_d I ω X S) (hD : M.IsCartesianProduct I D ω S)
    (hK : M.IsSetFunctionFromTo I K D X) (hz : ∀ p, ¬ M.mem p z)
    (h₀ : M.mem c₀ X) (h₁ : M.mem c₁ X) (ne : c₀ ≠ c₁) :
    ∃ G, M.IsSetFunctionFromTo I G S X ∧
      ∀ t x, M.PairMember I t x G ↔ M.mem t S ∧ Sc_value_d I ω X z c₀ c₁ K t x := by
  classical
  let ρ : Env M 6 := ⟨Fin.cases K (Fin.cases c₁ (Fin.cases c₀ (Fin.cases z
    (Fin.cases X (fun _ => ω))))), fun _ => X⟩
  let φ : BinarySchema 6 := {
    code := closedₛ sc_value_m (𝒞 := 𝒞) (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat t x : φ.denote ρ t x ↔ Sc_value_d I ω X z c₀ c₁ K t x := readₛ sc_value_sat_l I hZF.1 ..
  obtain_dep ⟨G, hG, graph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ
    (source := S) (target := X) (by
      intro t _
      by_cases one : Fseq_end_d I ω t z c₀
      · exact ⟨c₁, (sat t c₁).mpr (Or.inl ⟨one, rfl⟩)⟩
      · by_cases code : ∃ i s, Sc_code_d I ω X c₀ c₁ i s t
        · obtain_dep ⟨i, s, code⟩ := code
          obtain_dep ⟨p, hp⟩ := I.total i s
          have source := code.source_l I hS
          obtain_dep ⟨x, _, edge⟩ := hK.2.2 p ((hD p).mpr ⟨i, source.1, s, source.2, hp⟩)
          exact ⟨x, (sat t x).mpr (Or.inr (Or.inl ⟨i, s, p, code, hp, edge⟩))⟩
        · exact ⟨c₀, (sat t c₀).mpr (Or.inr (Or.inr ⟨one, code, rfl⟩))⟩) (by
      intro t _ x y hx hy
      rcases (sat t x).mp hx with ⟨one, rfl⟩ | ⟨i, s, p, code, hp, edge⟩ | ⟨none, nocode, rfl⟩
      · rcases (sat t y).mp hy with ⟨_, rfl⟩ | ⟨i, s, p, code, _, _⟩ | ⟨none, _, _⟩
        · rfl
        · exact (sc_code_not_one_l I hZF.1 hz ne code one).elim
        · exact (none one).elim
      · rcases (sat t y).mp hy with ⟨one, _⟩ | ⟨i', s', p', code', hp', edge'⟩ | ⟨_, nocode, _⟩
        · exact (sc_code_not_one_l I hZF.1 hz ne code one).elim
        · obtain_dep ⟨ei, es⟩ := sc_code_unique_l I hZF hω ne code code'
          subst i' s'
          have eq := I.unique hp hp'
          subst p'
          exact hK.1.2 p x y edge edge'
        · exact (nocode ⟨i, s, code⟩).elim
      · rcases (sat t y).mp hy with ⟨one, _⟩ | ⟨i, s, p, code, _, _⟩ | ⟨_, _, rfl⟩
        · exact (none one).elim
        · exact (nocode ⟨i, s, code⟩).elim
        · rfl)
    (by
      intro t x _ hx
      rcases (sat t x).mp hx with ⟨_, rfl⟩ | ⟨_, _, p, _, _, edge⟩ | ⟨_, _, rfl⟩
      · exact h₁
      · exact hK.output_mem_of_pairMember edge
      · exact h₀)
  exact ⟨G, hG, fun t x => (graph t x).trans (and_congr_right fun _ => sat t x)⟩

/-- 将真实可数规则族压成单一标量函数；不增加任何闭包或选择假设。 -/
theorem fc_scalar_l (hZF : M.Models ZF) {ω X S D K : M.Domain} (hω : M.IsOmega ω)
    (hS : Fseq_space_d I ω X S) (hD : M.IsCartesianProduct I D ω S)
    (hK : M.IsSetFunctionFromTo I K D X) : ∃ G, M.IsSetFunctionFromTo I G S X ∧
      ∀ a, M.MemberSubset a X → Fs_closed_d I ω G a → Fc_closed_d I ω ω K a := by
  classical
  obtain_dep ⟨z, hz, hzω⟩ := hω.1.1
  have empty (Y : M.Domain) : M.IsSetFunctionFromTo I z z Y :=
    ⟨(Structure.IsSequenceOfLength.empty I hz).2.1,
      (Structure.IsSequenceOfLength.empty I hz).2.2, fun i hi => (hz i hi).elim⟩
  have hzS := (hS z).mpr ⟨z, hzω, empty X⟩
  obtain_dep ⟨p, hp⟩ := I.total z z
  obtain_dep ⟨c₀, h₀, _⟩ := hK.2.2 p ((hD p).mpr ⟨z, hzω, z, hzS, hp⟩)
  by_cases two : ∃ c₁, M.mem c₁ X ∧ c₁ ≠ c₀
  · obtain_dep ⟨c₁, h₁, ne⟩ := two
    obtain_dep ⟨G, hG, graph⟩ := sc_function_exists_l I hZF hω hS hD hK hz h₀ h₁ ne.symm
    refine ⟨G, hG, fun a sub closed => ?_⟩
    have noone : ¬ Fseq_end_d I ω z z c₀ := by
      rintro ⟨n, m, end'⟩
      exact end'.last_value.elim (fun p hp => hz p hp.2)
    have nocode : ¬ ∃ i s, Sc_code_d I ω X c₀ c₁ i s z := by
      rintro ⟨i, s, code⟩
      exact (code.nonempty_l I).elim (fun p hp => hz p hp)
    have h₀a : M.mem c₀ a := closed z z c₀ hzω (empty a)
      ((graph z c₀).mpr ⟨hzS, Or.inr (Or.inr ⟨noone, nocode, rfl⟩)⟩)
    obtain_dep ⟨m, t, hm, ht, one⟩ := ZF.fseq_end_exists_l I hZF hω hzω (empty a) h₀a
    have up {F n} (fn : M.IsSetFunctionFromTo I F n a) : M.IsSetFunctionFromTo I F n X :=
      ⟨fn.1, fn.2.1, fun i hi => (fn.2.2 i hi).imp (fun x hx => ⟨sub x hx.1, hx.2⟩)⟩
    have h₁a : M.mem c₁ a := closed m t c₁ hm ht
      ((graph t c₁).mpr ⟨(hS t).mpr ⟨m, hm, up ht⟩, Or.inl ⟨one, rfl⟩⟩)
    rintro x ⟨n, s, i, q, hn, hs, hi, hq, edge⟩
    obtain_dep ⟨t, code⟩ := sc_code_exists_l I hZF hω hi hn h₀a h₁a hs
    have codeX := code.mono_l I sub
    obtain_dep ⟨_, n', j, k, _, _, hk, _, _, _, ft, _⟩ := code
    exact closed k t x hk ft ((graph t x).mpr
      ⟨(hS t).mpr ⟨k, hk, up ft⟩, Or.inr (Or.inl ⟨i, s, q, codeX, hq, edge⟩)⟩)
  · have one x (hx : M.mem x X) : x = c₀ := Classical.byContradiction (fun ne => two ⟨x, hx, ne⟩)
    obtain_dep ⟨G, hG, graph⟩ := ZF.exists_constantFunction hZF I (source := S) h₀
    refine ⟨G, hG, fun a _ closed => ?_⟩
    have h₀a := closed z z c₀ hzω (empty a) ((graph z c₀).mpr ⟨hzS, rfl⟩)
    rintro x ⟨_, _, _, q, _, _, _, _, edge⟩
    exact (one x (hK.output_mem_of_pairMember edge)).symm ▸ h₀a

end YesMetaZFC.SetTheory.Stationary
end _merged_1_ScalarClosure

import YesMetaZFC.Model.SetTheory.Internal.Theory
import YesMetaZFC.Model.SetTheory.Internal.Countable
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 内部司寇伦选择的实际公式

规则编号为 (公式码,被量化变量)，参数为任意内部有限序列。参数列外取基点 u；
存在见证时选择真见证，无见证时精确返回 u。所有量化对象均在地模型内。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Ssk_wit_d / ssk_wit_m (ω c X u a i s x) in M using I :=
  ⟪∃ n f g, n ∈ ω ∧ Formula.satisfies_isFunctionFromTo_iff(s, n, X) ∧ senv_fill_sat_l(ω, u, n, s, f) ∧
    senv_update_sat_l(f, i, x, g) ∧ satisfies_sat_l(ω, c, a, g)⟫


/-- 在实际参数延拓和更新图上，见证公式精确还原为原内部满足关系。 -/
theorem ssk_wit_decode_l (hE : Extensional M) {ω c X u a i n s f g x}
    (hn : M.mem n ω) (hs : M.IsSetFunctionFromTo I s n X) (hf : Senv_fill_d I ω u n s f)
    (hg : Senv_update_d I f i x g) : Ssk_wit_d I ω c X u a i s x ↔ Satisfies_d I ω c a g := by
  constructor
  · rintro ⟨m, h, k, _, hm, hh, hk, ht⟩
    have he := hm.2.1.eq hE hs.2.1
    subst m
    have he := senv_fill_unique_l I hE hh hf
    subst h
    have he := senv_update_unique_l I hE hk hg
    exact he ▸ ht
  · exact fun ht => ⟨n, f, g, hn, hs, hf, hg, ht⟩

set_predicate Ssk_choice_d / ssk_choice_m (ω c X u p x) in M using I :=
  ⟪∃ a i t s, OrderedPairConvention.Interpretation.satisfies_code_iff(t, a, i) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(p, t, s) ∧
    (ssk_wit_sat_l(ω, c, X, u, a, i, s, x) ∨ ¬ (∃ y, y ∈ X ∧ ssk_wit_sat_l(ω, c, X, u, a, i, s, y)) ∧
    Formula.satisfies_extensionalEq_iff_eq(x, u))⟫


structure Ssk_d (ω c X u C S T D K : M.Domain) : Prop where
  point : M.mem u X
  codes : Scode_d I ω C
  params : Fseq_space_d I ω X S
  labels : M.IsCartesianProduct I T C ω
  domain : M.IsCartesianProduct I D T S
  graph : M.IsSetFunctionFromTo I K D X
  select : ∀ p x, M.PairMember I p x K → Ssk_choice_d I ω c X u p x

set_predicate Ssk_formula_d / ssk_m (ω c X u C S T D K) in M using I satisfies ssk_formula_l :=
  ⟪u ∈ X ∧ scode_sat_l(ω, C) ∧ fseq_space_sat_l(ω, X, S) ∧ Formula.satisfies_isCartesianProduct_iff(T, C, ω) ∧
    Formula.satisfies_isCartesianProduct_iff(D, T, S) ∧ Formula.satisfies_isFunctionFromTo_iff(K, D, X) ∧
    (∀ x y, Formula.satisfies_orderedPairMem_iff(x, y, K) → ssk_choice_sat_l(ω, c, X, u, x, y))⟫

@[simp] theorem ssk_closed_l {d} (ω c X u C S T D K : Term d)
    (hω : ω.freeSupport = []) (hc : c.freeSupport = []) (hX : X.freeSupport = []) (hu : u.freeSupport = [])
    (hC : C.freeSupport = []) (hS : S.freeSupport = []) (hT : T.freeSupport = []) (hD : D.freeSupport = []) (hK : K.freeSupport = []) :
    (ssk_m (𝒞 := 𝒞) ω c X u C S T D K).FreeClosed := by
  simp -implicitDefEqProofs [ssk_m, Definitional.Formula.FreeClosed, Formula.isCartesianProduct, hω, hc, hX, hu, hC, hS, hT, hD, hK]

theorem ssk_sat_l (hE : Extensional M) {d} (ρ : Env M d) (ω c X u C S T D K : Term d) :
    Formula.satisfies ρ (ssk_m (𝒞 := 𝒞) ω c X u C S T D K) ↔
      Ssk_d I (ω.eval ρ) (c.eval ρ) (X.eval ρ) (u.eval ρ) (C.eval ρ) (S.eval ρ) (T.eval ρ) (D.eval ρ) (K.eval ρ) := by
  simp only [ssk_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, scode_sat_l I hE,
    fseq_space_sat_l I hE, Formula.satisfies_isCartesianProduct_iff I, Formula.satisfies_isFunctionFromTo_iff I hE,
    Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, Formula.satisfies_orderedPairMem_iff I,
    ssk_choice_sat_l I hE, Definitional.Term.eval_weaken]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩,
    fun h => ⟨h.point, h.codes, h.params, h.labels, h.domain, h.graph, h.select⟩⟩

/-- 对全部内部公式及有限参数列的存在见证封闭；列外参数按既定基点解释。 -/
noncomputable def Ssk_closed_d (ω c X u C N : M.Domain) : Prop :=
  ∀ a i n s, M.mem a C → M.mem i ω → M.mem n ω → M.IsSetFunctionFromTo I s n N →
    (∃ x, M.mem x X ∧ Ssk_wit_d I ω c X u a i s x) → ∃ x, M.mem x N ∧ Ssk_wit_d I ω c X u a i s x

set_predicate Ssk_closed_check_d / ssk_closed_m (ω c X u C N) in M using I satisfies ssk_closed_read_l :=
  ⟪∀ a ∈ C, ∀ i ∈ ω, ∀ n ∈ ω, ∀ s, Formula.satisfies_isFunctionFromTo_iff(s, n, N) → (∃ x, x ∈ X ∧
    ssk_wit_sat_l(ω, c, X, u, a, i, s, x)) → (∃ x, x ∈ N ∧ ssk_wit_sat_l(ω, c, X, u, a, i, s, x))⟫


theorem ssk_closed_sat_l (hE : Extensional M) {d} (ρ : Env M d) (ω c X u C N : Term d) :
    Formula.satisfies ρ (ssk_closed_m (𝒞 := 𝒞) ω c X u C N) ↔
      Ssk_closed_d I (ω.eval ρ) (c.eval ρ) (X.eval ρ) (u.eval ρ) (C.eval ρ) (N.eval ρ) := by
  simp (disch := assumption) only [ssk_closed_read_l (M := M) (I := I), Ssk_closed_check_d, Ssk_closed_d]
  exact ⟨fun h a i n s ha hi hn hs => h a ha i hi n hn s hs,
    fun h a ha i hi n hn s hs => h a i n s ha hi hn hs⟩

end YesMetaZFC.SetTheory.Internal

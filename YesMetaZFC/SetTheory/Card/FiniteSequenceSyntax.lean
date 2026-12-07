import YesMetaZFC.SetTheory.Card.CountablePair
import YesMetaZFC.SetTheory.FunctionSpaceConstruction
import YesMetaZFC.SetTheory.Ord.FiniteSequenceParsing
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 内部有限序列的统一编号公式

固定字母表单射 Q 和 κ 内部对单射 J。第 n 层给 X^n 编号；后继层把前缀编号
与末项编号经 J 合并。各层同时在模型的 ω 上递归，故包含非标准有限长度。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Fseq_space_d / fseq_space_m (ω X S) in M using I :=
  ⟪∀ F, F ∈ S ↔ ∃ n, n ∈ ω ∧ Formula.satisfies_isFunctionFromTo_iff(F, n, X)⟫

/-- 旧有限函数由一个实际乘积的幂集分离，包含所有内部有限长度。 -/
theorem KP.fseq_space_exists_l (kp : M.Models KP)
    (power : ∀ A, ∃ P, M.IsPowerSetOf P A) {ω : M.Domain} (hw : M.IsOmega ω) (X : M.Domain) :
    ∃ B, Fseq_space_d (InnerModel.kp_pair_l kp) ω X B := by
  open InnerModel in
  obtain_dep ⟨P,hP⟩ := KP.kprod_exists_l kp ω X
  obtain_dep ⟨Q,hQ⟩ := power P
  let ρ : Env M 2 := ⟨Fin.cases ω (fun _ => X),fun _ => X⟩
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (fn0_m .newest (.bound 3) (.bound 1))
    delta0 := deltaₛ .existsMem _ (fn0_delta_l ..) }
  have read p : φ.toUnarySchema.denote ρ p ↔ ∃ n, M.mem n ω ∧ Fn0_d n X p := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,fn0_sat_l kp.1]
    rfl
  obtain_dep ⟨B,hB⟩ := KP.separation_exists_d kp φ ρ Q
  refine ⟨B,fun p => (hB p).trans ⟨?_,?_⟩⟩
  · intro h
    obtain_dep ⟨n,hn,f⟩ := (read p).mp h.2
    exact ⟨n,hn,fn0_function_l kp f⟩
  · rintro ⟨n,hn,f⟩
    have f₀ := fn0_of_function_l kp f
    exact ⟨(hQ p).mpr (fun a ha => by
      obtain_dep ⟨i,hi,x,hx,pair⟩ := f₀.1 a ha
      exact (hP a).mpr ⟨i,hw.transitive kp n hn i hi,x,hx,pair⟩),
      (read p).mpr ⟨n,hn,f₀⟩⟩

set_predicate Fseq_pair_d / fseq_pair_m (Q J L P x z) in M using I :=
  ⟪∃ a b p, Formula.satisfies_orderedPairMem_iff(P, a, L) ∧ Formula.satisfies_orderedPairMem_iff(x, b, Q) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(p, a, b) ∧
    Formula.satisfies_orderedPairMem_iff(p, z, J)⟫

set_predicate Fseq_snoc_d / fseq_snoc_m (Q J L m F z) in M using I :=
  ⟪∃ P x, Formula.satisfies_isRestriction_iff(P, F, m) ∧ Formula.satisfies_orderedPairMem_iff(m, x, F) ∧
    Fseq_pair_d(Q, J, L, P, x, z)⟫

set_predicate Fseq_at_d / fseq_at_m (X Q J H F z) in M using I :=
  ⟪∃ n, Formula.satisfies_isDomain_iff(n, H) ∧ Formula.satisfies_isFunctionFromTo_iff(F, n, X) ∧
    (Formula.satisfies_isEmpty_iff(n) ∧
    Formula.satisfies_isEmpty_iff(z) ∨ ∃ i i', Formula.satisfies_isSuccessor_iff(n, i) ∧
    Formula.satisfies_orderedPairMem_iff(i, i', H) ∧ Fseq_snoc_d(Q, J, i', i, F, z))⟫

set_predicate Fseq_step_d / fseq_step_m (κ X S Q J H K) in M using I :=
  ⟪Formula.satisfies_isRelation_iff(K) ∧ ∀ F z, Formula.satisfies_orderedPairMem_iff(F, z, K) ↔ F ∈ S ∧ z ∈ κ ∧
    Fseq_at_d(X, Q, J, H, F, z)⟫

noncomputable def fseq_env_l (κ X S Q J : M.Domain) : Env M 5 :=
  ⟨Fin.cases J (Fin.cases Q (Fin.cases S (Fin.cases X (fun _ => κ)))), fun _ => κ⟩

noncomputable def fseq_step_s : BinarySchema 5 where
  code := closedₛ fseq_step_m (𝒞 := 𝒞) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest

theorem fseq_op_l (hE : Extensional M) (κ X S Q J : M.Domain) :
    (fseq_step_s (𝒞 := 𝒞)).denote (fseq_env_l κ X S Q J) = Fseq_step_d I κ X S Q J := by
  funext H K
  apply propext
  simp only [schema_read, fseq_step_s]
  exact fseq_step_sat_l I hE _ _ _ _ _ _ _ _

end YesMetaZFC.SetTheory

import YesMetaZFC.SetTheory.Card.FiniteSequenceRecursion
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 完整幂集上的有限元平稳性

点为 X 的全部模型内部子集，不附加可数性。闭包检验量化真实 X^{<ω} 上的
单一函数图。显式非空条款也覆盖 X=∅，避免空函数空间令空点集被误判为平稳。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate_rule st_fn_to := Formula.satisfies_isFunctionFromTo_iff
set_predicate_rule st_pair_mem := Formula.satisfies_orderedPairMem_iff
set_predicate_rule st_fseq := fseq_space_sat_l

set_predicate Fs_closed_d / fs_closed_m (ω F a) in M using I :=
  ⟪∀ n s x, n ∈ ω → st_fn_to(s, n, a) → st_pair_mem(s, x, F) → x ∈ a⟫

/-- S 明确是全部内部有限列；A 的成员只要求是 X 的子集。 -/
set_predicate Fs_stationary_d / fs_stationary_m (ω X S A) in M using I :=
  ⟪st_fseq(ω, X, S) ∧ (∀ a ∈ A, a ⊆ X) ∧ (∃ a, a ∈ A) ∧
    ∀ F, st_fn_to(F, S, X) → ∃ a, a ∈ A ∧ Fs_closed_d(ω, F, a)⟫

/-- 平稳性对点集扩张向上保持，扩张仍必须由 X 的子集组成。 -/
theorem Fs_stationary_d.mono_l {ω X S A B : M.Domain} (h : Fs_stationary_d I ω X S A)
    (hAB : M.MemberSubset A B) (hb : ∀ a, M.mem a B → M.MemberSubset a X) :
    Fs_stationary_d I ω X S B :=
  ⟨h.1, hb, h.2.2.1.imp (fun a ha => hAB a ha),
    fun F hF => (h.2.2.2 F hF).imp (fun a ha => ⟨hAB a ha.1, ha.2⟩)⟩

/-- 完整幂集本身平稳；证据是 X 这个实际点，而非任何可数替代。 -/
theorem fs_power_stationary_l {ω X S P : M.Domain} (hS : Fseq_space_d I ω X S)
    (hP : M.IsPowerSetOf P X) : Fs_stationary_d I ω X S P :=
  ⟨hS, fun a ha => (hP a).mp ha, ⟨X, (hP X).mpr (fun _ h => h)⟩,
    fun _F hF => ⟨X, (hP X).mpr (fun _ h => h),
      fun _ _ _ _ _ edge => hF.output_mem_of_pairMember edge⟩⟩

/-- 真实有限列空间和完整幂集同时构造，给出全平稳性的直接实例。 -/
theorem fs_all_exists_l (hZF : M.Models ZF) {ω : M.Domain} (hω : M.IsOmega ω) (X : M.Domain) :
    ∃ S P, M.IsPowerSetOf P X ∧ Fs_stationary_d I ω X S P := by
  obtain ⟨S, hS⟩ := ZF.fseq_space_exists_l I hZF hω X
  obtain ⟨P, hP⟩ := ZF.exists_powerSet hZF X
  exact ⟨S, P, hP, fs_power_stationary_l I hS hP⟩

/-- 全平稳集的并恰为其载体；常值运算通过空参数列强制每个指定点进入闭点。 -/
theorem Fs_stationary_d.union_l (hZF : M.Models ZF) {ω X S A : M.Domain} (hω : M.IsOmega ω)
    (h : Fs_stationary_d I ω X S A) : M.IsUnionOf X A := by
  intro x
  constructor
  · intro hx
    obtain_dep ⟨F, hF, graph⟩ := ZF.exists_constantFunction hZF I (source := S) hx
    obtain_dep ⟨a, ha, closed⟩ := h.2.2.2 F hF
    obtain_dep ⟨o, ho, hoω⟩ := hω.1.1
    have empty (Y : M.Domain) : M.IsSetFunctionFromTo I o o Y :=
      ⟨(Structure.IsSequenceOfLength.empty I ho).2.1,
        (Structure.IsSequenceOfLength.empty I ho).2.2, fun i hi => (ho i hi).elim⟩
    exact ⟨a, ha, closed o o x hoω (empty a)
      ((graph o x).mpr ⟨(h.1 o).mpr ⟨o, hoω, empty X⟩, rfl⟩)⟩
  · rintro ⟨a, ha, hx⟩
    exact h.2.1 a ha x hx

/-- 直接分离回归函数的一个实际纤维。 -/
theorem fs_fiber_exists_l (hZF : M.Models ZF) (A f x : M.Domain) :
    ∃ T, ∀ a, M.mem a T ↔ M.mem a A ∧ M.PairMember I a x f := by
  let φ : UnarySchema 2 := { code := closedₛ Formula.orderedPairMem 𝒞 .newest (.bound 1) (.bound 2) }
  obtain ⟨T, hT⟩ := ZF.separation_exists_d hZF φ ⟨Fin.cases x (fun _ => f), fun _ => A⟩ A
  exact ⟨T, fun a => (hT a).trans (and_congr_right fun _ => readₛ Formula.satisfies_orderedPairMem_iff I ..)⟩

end YesMetaZFC.SetTheory.Stationary

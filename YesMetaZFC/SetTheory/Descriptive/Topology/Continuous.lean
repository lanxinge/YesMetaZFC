import YesMetaZFC.SetTheory.Descriptive.Tree.Trace
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 实际连续函数图及逆像

连续性用柱集邻域表达。函数本身是模型内的集合图，供码运算和相对化统一使用。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Cov_d / cov_m (f s t) in M using I :=
  ⟪∀ x y, Formula.satisfies_orderedPairMem_iff(x, y, f) → t ⊆ x → s ⊆ y⟫

set_predicate Cont_d / cont_m (A B f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f, B, B) ∧ (∀ x y s, Formula.satisfies_orderedPairMem_iff(x, y,
    f) → s ∈ A → s ⊆ y → (∃ t ∈ A, t ⊆ x ∧ Cov_d(f, s, t)))⟫

set_predicate Ip_d / ip_m (B f K L) in M using I :=
  ⟪∀ x, x ∈ L ↔ x ∈ B ∧ (∃ y, Formula.satisfies_orderedPairMem_iff(x, y, f) ∧ y ∈ K)⟫

theorem ip_exists_l (hZF : M.Models ZF) (B f K : M.Domain) : ∃ L, Ip_d I B f K L := by
  let ρ : Env M 2 := (⟨fun _ => f, fun _ => f⟩ : Env M 1).push K
  let φ : UnarySchema 2 := { code := closedₛ .existsE (.conj
    (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 3)) (.mem .newest (.bound 2))) }
  obtain_dep ⟨L, hL⟩ := ZF.separation_exists_d hZF φ ρ B
  refine ⟨L, fun x => ?_⟩
  simpa only [schema_read, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_mem_iff] using! hL x

theorem ip_mem_l {B f K L x y} (hf : M.IsSetFunctionFromTo I f B B) (h : Ip_d I B f K L)
    (hxy : M.PairMember I x y f) : M.mem x L ↔ M.mem y K :=
  (h x).trans ⟨fun ⟨_, z, hz, hk⟩ => hf.1.2 x z y hz hxy ▸ hk,
    fun hk => ⟨hf.input_mem_of_pairMember hxy, y, hxy, hk⟩⟩

theorem ip_unique_l (hE : Extensional M) {B f K L V} (h : Ip_d I B f K L) (k : Ip_d I B f K V) : L = V :=
  hE.eq_of_same_members L V (fun x => (h x).trans (k x).symm)

theorem ip_compl_l {B f K L U V} (hf : M.IsSetFunctionFromTo I f B B)
    (hK : Ip_d I B f K U) (hL : Ip_d I B f L V) (h : Cm_d B K L) : Cm_d B U V := by
  intro x
  constructor
  · intro hx
    obtain_dep ⟨hxB, y, hxy, hy⟩ := (hL x).mp hx
    exact ⟨hxB, fun hxU => ((h y).mp hy).2 ((ip_mem_l I hf hK hxy).mp hxU)⟩
  · rintro ⟨hx, hn⟩
    obtain_dep ⟨y, hy, hxy⟩ := hf.2.2 x hx
    exact (ip_mem_l I hf hL hxy).mpr ((h y).mpr ⟨hy, fun h => hn ((ip_mem_l I hf hK hxy).mpr h)⟩)

end YesMetaZFC.SetTheory.Descriptive

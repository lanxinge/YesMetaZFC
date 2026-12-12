import YesMetaZFC.SetTheory.Choice
import YesMetaZFC.SetTheory.Card.OrdinalImage
import YesMetaZFC.SetTheory.FunctionSpaceConstruction
import YesMetaZFC.SetTheory.Ord.DefinableMinimum

/-! # 内部自然数函数的最终支配与无界数 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Ev_le_d / ev_le_m (ω f g) in M using I :=
  ⟪∃ n ∈ ω, ∀ i ∈ ω, ¬ i ∈ n → ∀ a b,
    Formula.satisfies_orderedPairMem_iff(i, a, f) → Formula.satisfies_orderedPairMem_iff(i, b, g) →
    a ∈ b ∨ Formula.satisfies_extensionalEq_iff_eq(a, b)⟫

set_predicate Ev_bound_d / ev_bound_m (ω N F) in M using I :=
  ⟪∃ g ∈ N, ∀ f ∈ F, Ev_le_d(ω, f, g)⟫

set_predicate Ev_unbound_size_d / ev_unbound_size_m (ω N κ) in M using I :=
  ⟪∃ F, F ⊆ N ∧ ¬ Ev_bound_d(ω, N, F) ∧ Formula.satisfies_cardinalLessOrEqual_iff(F, κ)⟫

set_predicate Ev_b_d / ev_b_m (ω N κ) in M using I :=
  ⟪Ev_unbound_size_d(ω, N, κ) ∧ ∀ a ∈ κ, ¬ Ev_unbound_size_d(ω, N, a)⟫

/-- 函数空间无界。逐点取后继的见证仍是模型中的一个函数。 -/
theorem ev_space_unbound_l (Z : M.Models ZF) {ω N} (hω : M.IsOmega ω)
    (hN : M.IsFunctionSpace I N ω ω) : ¬ Ev_bound_d I ω N N := by
  rintro ⟨g, hg, h⟩
  have gf := (hN g).mp hg
  let φ : BinarySchema 1 := {code := closedₛ .existsE (.conj
    (Formula.orderedPairMem 𝒞 (.bound 2) .newest (.bound 3)) (Formula.isSuccessor (.bound 1) .newest))}
  let ρ : Env M 1 := ⟨fun _ => g, fun _ => g⟩
  have read i a : φ.denote ρ i a ↔ ∃ b, M.PairMember I i b g ∧ M.SuccessorOf a b := by
    simp only [φ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_isSuccessor_iff]
    rfl
  obtain ⟨f, hf, hφ⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := ω) (by
    intro i hi
    obtain ⟨b, hb, hib⟩ := gf.2.2 i hi
    obtain ⟨a, ha, _⟩ := hω.1.2 b hb
    exact ⟨a, (read i a).mpr ⟨b, hib, ha⟩⟩) (by
    intro i _ a c ha hc
    obtain ⟨b, hb, hab⟩ := (read i a).mp ha
    obtain ⟨d, hd, hcd⟩ := (read i c).mp hc
    have he := gf.1.2 i b d hb hd
    subst d
    exact Structure.SuccessorOf.eq Z.1 hab hcd) (by
    intro i a _ ha
    obtain ⟨b, hb, hab⟩ := (read i a).mp ha
    obtain ⟨s, hs, hsw⟩ := hω.1.2 b (gf.output_mem_of_pairMember hb)
    exact Structure.SuccessorOf.eq Z.1 hab hs ▸ hsw)
  obtain ⟨n, hn, h⟩ := h f ((hN f).mpr hf)
  obtain ⟨a, ha, hna⟩ := hf.2.2 n hn
  obtain ⟨b, hnb, hab⟩ := (read n a).mp ((hφ n a).mp hna).2
  let o := hω.isOrdinal (ZF.modelsKP Z)
  rcases h n hn (o.wellOrder.linear.irrefl n hn) a b hna hnb with h | rfl
  · exact o.wellOrder.linear.irrefl a ha ((o.mem ha).transitive b hab.predecessor_mem a h)
  · exact o.wellOrder.linear.irrefl a ha hab.predecessor_mem

/-- 无界数由最小内部序数实现，且这个序数是基数。 -/
theorem ev_b_exists_l (Z : M.Models ZFC) {ω N} (hω : M.IsOmega ω)
    (hN : M.IsFunctionSpace I N ω ω) : ∃ κ, M.IsCardinal I κ ∧ Ev_b_d I ω N κ := by
  let z := ZFC.models_zf_l Z
  obtain ⟨α, f, hα, hf, hs⟩ := ZFC.ordinal_enum_l Z I N
  have hαN := ZF.ordinal_image_bound_l I z hα (ZF.exists_inclusionInjection z I (fun _ h => h)) hf hs
  let φ : UnarySchema 2 := {code := closedₛ (ev_unbound_size_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push N
  have read a : φ.denote ρ a ↔ Ev_unbound_size_d I ω N a := readₛ ev_unbound_size_sat_l I Z.1 _ _ _ _
  obtain ⟨κ, hκ, h, hm⟩ := ZF.ordinal_min_l z φ ρ hα
    ((read α).mpr ⟨N, fun _ h => h, ev_space_unbound_l I z hω hN, hαN⟩)
  have hb : Ev_b_d I ω N κ := ⟨(read κ).mp h, fun a ha g => hm a ha ((read a).mpr g)⟩
  refine ⟨κ, ⟨hκ, fun a ha e => ?_⟩, hb⟩
  obtain ⟨F, hF, hu, f, hf⟩ := hb.1
  obtain ⟨g, hg⟩ := e.symm z I
  exact hb.2 a ha ⟨F, hF, hu, ZF.exists_compositionInjection z I hf hg.1⟩

/-- 小于无界数的内部函数族有公共最终上界。 -/
theorem ev_small_bound_l {ω N κ F a} (hb : Ev_b_d I ω N κ) (ha : M.mem a κ)
    (hF : M.MemberSubset F N) (hs : M.CardinalLessOrEqual I F a) : Ev_bound_d I ω N F :=
  Classical.byContradiction fun h => hb.2 a ha ⟨F, hF, h, hs⟩

end YesMetaZFC.SetTheory.Combinatorics

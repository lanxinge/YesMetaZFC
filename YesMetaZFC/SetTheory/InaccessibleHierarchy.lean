import YesMetaZFC.SetTheory.Card.PowerBound
import YesMetaZFC.SetTheory.HereditaryClosure
import YesMetaZFC.SetTheory.CumulativeClosure

/-! # 不可达层的遗传大小刻画

按实际序数归纳，以 Vα = ⋃β<α P(Vβ) 一次处理零、后继和极限。
强极限性处理幂集，正则性处理小并，因而 Hδ 与 Vδ 是同一个实际集合。
-/
namespace YesMetaZFC.SetTheory.ZFC
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theoremₛ inaccessible_level_small_l (hZFC : M.Models ZFC) {ω δ α V}
    (hω : M.IsOmega ω) (hωδ : M.mem ω δ) (hr : M.IsRegularCardinal I δ)
    (hs : M.IsStrongLimitCardinal I δ) (hα : M.mem α δ) (hV : V_d I α V) :
    ∃ μ, M.mem μ δ ∧ M.CardinalLessOrEqual I V μ := by
  let hZF := models_zf_l hZFC
  let ρ : Env M 1 := ⟨fun _ => δ, fun _ => δ⟩
  let φ : UnarySchema 1 := { code := closedₛ .imp (.mem .newest (.bound 1)) (.forallE
    (.imp (v_m 𝒞 (.bound 1) .newest) (Formula.existsMem (.bound 2)
      (Formula.cardinalLessOrEqual 𝒞 (.bound 1) .newest)))) }
  have sat a : φ.denote ρ a ↔ M.mem a δ → ∀ W, V_d I a W →
      ∃ μ, M.mem μ δ ∧ M.CardinalLessOrEqual I W μ := by
    simp only [φ, schema_eval, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_forall_iff, v_sat_l I hZF.1, Formula.satisfies_existsMem_iff,
      Formula.satisfies_cardinalLessOrEqual_iff I hZF.1]; rfl
  apply (sat α).mp (ZF.mem_ind_l M hZF I φ ρ ?_ α) hα V hV
  intro a ih
  apply (sat a).mpr
  intro ha W hW
  let η : Env M 0 := ⟨Fin.elim0, fun _ => a⟩
  let ψ : BinarySchema 0 := { code := closedₛ .existsE (.conj (v_m 𝒞 (.bound 2) .newest)
    (Formula.isPowerSet (.bound 1) .newest)) }
  have read β P : ψ.denote η β P ↔ ∃ U, V_d I β U ∧ M.IsPowerSetOf P U := by
    simp only [ψ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      v_sat_l I hZF.1, Formula.satisfies_isPowerSet_iff]; rfl
  obtainₛ B, hb, G, hg, gs := ⟪β ∈ a ↦ P | read(β, P)⟫ using I
  case total =>
    intro β hβ
    obtain ⟨U, hU⟩ := ZF.v_exists_l I hZF ((v_ordinal_l I hW).mem hβ)
    obtainₛ P, hP := ⟪𝒫(U)⟫
    exact ⟨P, ⟨U, hU, hP⟩⟩
  case unique =>
    intro β _ P Q hp hq
    obtain_dep ⟨U, hU, hp⟩ := hp
    obtain_dep ⟨T, hT, hq⟩ := hq
    have e := ZF.v_unique_l I hZF hT hU
    subst T
    exact hZF.1.eq_of_same_members P Q fun x => (hp x).trans (hq x).symm
  have onto : M.IsSetSurjectiveOnto I G a B := fun P hp =>
    ((hb P).mp hp).elim fun β hβ => ⟨β, hβ.1, (gs β P).mpr hβ⟩
  obtainₛ id, hid := ⟪idₛ(a)⟫ using I
  have hB := ZF.ordinal_image_bound_l I hZF (v_ordinal_l I hW) ⟨id, hid.1⟩ hg onto
  have union : M.IsUnionOf W B := fun x => (ZF.v_unfold_l I hZF hW x).trans
    ⟨fun ⟨β, U, hβ, hU, hx⟩ => by
      obtainₛ P, hP := ⟪𝒫(U)⟫
      exact ⟨P, (hb P).mpr ⟨β, hβ, ⟨U, hU, hP⟩⟩, (hP x).mpr hx⟩,
     fun ⟨P, hp, hx⟩ => by
      obtain_dep ⟨β, hβ, hp⟩ := (hb P).mp hp
      obtain_dep ⟨U, hU, hP⟩ := hp
      exact ⟨β, U, hβ, hU, (hP x).mp hx⟩⟩
  refine_balance [small_union_l]
  intro P hp
  obtain_dep ⟨β, hβ, hp⟩ := (hb P).mp hp
  obtain_dep ⟨U, hU, hP⟩ := hp
  obtain_dep ⟨μ, hμ, hu⟩ := (sat β).mp (ih β hβ) (hr.isCardinal.1.transitive a ha β hβ) U hU
  balance [ZF.strong_power_bound_l]

/-- 不可达秩层的每个元素都有严格较小的基数界。 -/
theoremₛ inaccessible_member_small_l {J : 𝒞.Interpretation M} (hZFC) {ω δ V A : M.Domain}
    (hw) (wδ : M.mem ω δ) (hr : M.IsRegularCardinal J δ)
    (hs : M.IsStrongLimitCardinal J δ) (rank : V_d J δ V) (hA : M.mem A V) :
    ∃ μ, M.mem μ δ ∧ M.CardinalLessOrEqual J A μ := by
  let z := models_zf_l hZFC
  obtain_dep ⟨α,W,hα,rW,sub⟩ := (ZF.v_unfold_l J z rank A).mp hA
  obtain_dep ⟨μ,hμ,f,hf⟩ := inaccessible_level_small_l J hZFC hw wδ hr hs hα rW
  obtainₛ e, he := ⟪A ↪ W⟫ using J via sub
  exact ⟨μ,hμ,ZF.exists_compositionInjection z J he hf⟩

theoremₛ inaccessible_hereditary_l (hZFC) {ω δ V}
    (hω hωδ hr hs) (hV : V_d I δ V) : H_d I δ V := by
  let hZF := models_zf_l hZFC
  intro x
  constructor
  · intro hx
    obtain_dep ⟨α, W, hα, hW, hx⟩ := (ZF.v_limit_mem_l I hZF hV hr.isLimitOrdinal.2.2 x).mp hx
    obtain_dep ⟨μ, hμ, hw⟩ := inaccessible_level_small_l I hZFC hω hωδ hr hs hα hW
    balance [ZF.hmem_of_transitive_l, v_transitive_l]
  · rintro ⟨T, μ, ht, hμ, htμ⟩
    balance [ZF.rk_transitive_bound_l, ht.1, hr.isCardinal, ht.2.1]

end YesMetaZFC.SetTheory.ZFC

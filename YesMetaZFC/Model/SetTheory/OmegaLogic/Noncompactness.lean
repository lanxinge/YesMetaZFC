import YesMetaZFC.Model.SetTheory.OmegaLogic.Forcing
import YesMetaZFC.Model.SetTheory.OmegaLogic.Eventual
import YesMetaZFC.Model.SetTheory.OmegaLogic.LimitSentence
import YesMetaZFC.Model.Forcing.Boolean.Trivial
import YesMetaZFC.Model.Forcing.Reflection.Criterion

/-! # Ω 后承的非紧致性

所取理论在 V_(ω+ω) 中成立，在每个力迫扩张中都含所有内部有限后继句子，
故其模型秩层必为极限层。任意内部有限片段则有平凡布尔力迫中的后继层反例。
-/
namespace YesMetaZFC.SetTheory.OmegaLogic
open Definitional.Project Internal InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Ol_noncompact_d / ol_noncompact_m (ω) in M using I :=
  ⟪∃ T a C δ, Scode_d(ω, C) ∧ T ⊆ C ∧ a ∈ C ∧ Formula.satisfies_isOrdinalAddition_iff(δ, ω, ω) ∧
    Ol_rank_d(ω, δ, T) ∧ Ol_valid_d(ω, T, a) ∧ ∀ S, S ⊆ T → Finite_d(ω, S) → ¬ Ol_valid_d(ω, S, a)⟫

variable (hZF : M.Models ZF)
local_alias "K" => ZF.modelsKP hZF
local_alias "Q" => kp_pair_l (ZF.modelsKP hZF)

private theorem ol_event_valid_countable_l (enumerate : Nat → M.Domain) (onto : Function.Surjective enumerate)
    {ω δ C T a : M.Domain} (hω : M.IsOmega ω) (hδ : M.IsOrdinalAddition Q δ ω ω) (hC : Scode_d Q ω C)
    (hT : ∀ x, M.mem x T ↔ M.mem x C ∧ Ol_event_d Q ω x ∧ Ol_sentence_d Q ω δ x)
    (code : Ol_limit_code_d Q ω a) :
    Ol_valid_d Q ω T a := by
  intro B R z hB α hα p hp hz _ h
  have O := cond_order_l M hZF.1 (KP.exists_pair K) hB.toBoolean_d
  let v : Fin 3 → M.Domain := fun i => [a, α, ω].get i
  obtain_dep ⟨ρ, hρ, names⟩ := check_env_l hZF hp v
  have forced := forces_countable_l O hZF enumerate onto ol_sentence_body_m ol_sentence_body_closed_l ρ
    (fun i => names (.bound i)) hp hz (fun G gen hit η vals => by
      let N := extension_l M hZF B R z G
      have hN := preserves_zf_l O hZF gen
      let L := ZF.modelsKP hN
      let J := kp_pair_l L
      obtain_dep ⟨j, checks, full, inj, ords⟩ := check_map_ordinals_l O hZF gen hit
      have hw := image_omega_l (hEN := hN.1) j inj full hZF (internal_foundation_l O hZF gen) hω
        (fun X => KP.difference_exists_d L X (j ω))
      have ground := (ol_force_truth_l O hZF gen hit j checks ol_rank_body_m ol_rank_body_closed_l ω α T).mp
        ⟨p, hit, h⟩
      have rank : Ol_rank_d J (j ω) (j α) (j T) :=
        (ol_rank_sat_l J hN.1 _ (.bound 2) (.bound 1) .newest).mp ground
      have rank' := rank
      obtain_dep ⟨X, c, S, hV, hX, _⟩ := rank'
      obtain_dep ⟨E, hE, f, hf⟩ := senv_space_l J hN (j ω) hX.1.2.1
      have model := (ol_rank_codes_l J hN hw hV hX hE).mp rank
      have lim := ol_tail_limit_l J hN hw hV (fun n hn => by
        obtain_dep ⟨s, hs, read⟩ := ol_event_tail_l hZF hN j inj full (fun b => (ords b).mp) hω hw hδ hC hT hn
        exact (read X c S E f hX (v_transitive_l J hV) hE hf).mp ((model s hs).2 f hf))
      have code' := ol_limit_code_image_l hZF hN j inj full hω hw code
      have value (i : Fin 3) : η.bound i = j (v i) := qval_unique_l (vals i) (checks _ _ (hρ i))
      apply (ol_sentence_sat_l J hN.1 η (.bound 2) (.bound 1) .newest).mpr
      change Ol_sentence_d J (η.bound 2) (η.bound 1) (η.bound 0)
      rw [value 2, value 1, value 0]
      exact (ol_limit_sentence_l J hN hw code').mpr lim)
  exact (ol_force_env_l hZF ol_sentence_body_m ol_sentence_body_closed_l ρ hρ).mpr forced

private theorem ol_event_fragment_refute_l {ω T S a : M.Domain} (hω : M.IsOmega ω)
    (hT : ∀ x, M.mem x T → (∃ m F r, Sformula_d Q ω x m F r) ∧ Ol_event_d Q ω x)
    (code : Ol_limit_code_d Q ω a) (sub : M.MemberSubset S T) (fin : Finite_d Q ω S) :
    ¬ Ol_valid_d Q ω S a := by
  intro valid
  obtain_dep ⟨b, α, stage, ord, suc, rank⟩ := ol_event_fragment_rank_l Q hZF hω hT fin sub
  have refutes : ¬ Ol_sentence_d Q ω α a := by
    intro truth
    have lim := (ol_limit_sentence_l Q hZF hω code).mp truth
    obtain_dep ⟨c, hc, bc⟩ := lim.2.2 b suc.predecessor_mem
    rcases (suc c).mp hc with cb | eq
    · exact KP.mem_irrefl_d K b (stage.1.transitive c cb b bc)
    · exact KP.mem_irrefl_d K b ((hZF.1.eq_of_same_members c b eq) ▸ bc)
  obtain_dep ⟨B, R, z, p, hB, hp, hz, only⟩ := trivial_cba_l hZF
  have O := cond_order_l M hZF.1 (KP.exists_pair K) hB.toBoolean_d
  have top q (hq : M.mem q B) : Entry_d M q p R := by
    by_cases eq : q = z
    · exact eq.symm ▸ hB.bot_le p hp
    · exact (only q hq eq).symm ▸ O.refl p hp
  have gen := trivial_generic_l O hp hz only
  obtain_dep ⟨j, checks, full, inj⟩ := check_map_l O hZF gen rfl
  have onto := trivial_check_onto_l O hZF gen j checks full
  have mem x y := (image_member_l j inj full (a := x) (b := y)).symm
  let ρ : Env M 3 := ⟨fun i => [S, α, ω].get i, fun _ => S⟩
  have truth : Formula.satisfies ρ ol_rank_body_m :=
    (ol_rank_sat_l Q hZF.1 ρ (.bound 2) (.bound 1) .newest).mpr rank
  obtain_dep ⟨q, hq, fq⟩ := (ol_force_truth_l O hZF gen rfl j checks ol_rank_body_m ol_rank_body_closed_l ω α S).mpr
    ((formula_image_l j onto mem ol_rank_body_m ρ).mp truth)
  have eq : q = p := hq
  subst q
  have force := valid B R z hB α ord p hp hz top fq
  have conclusion := (ol_force_truth_l O hZF gen rfl j checks ol_sentence_body_m ol_sentence_body_closed_l ω α a).mp
    ⟨p, rfl, force⟩
  let σ : Env M 3 := ⟨fun i => [a, α, ω].get i, fun _ => a⟩
  exact refutes ((ol_sentence_sat_l Q hZF.1 σ (.bound 2) (.bound 1) .newest).mp
    ((formula_image_l j onto mem ol_sentence_body_m σ).mpr conclusion))

private theorem ol_noncompact_countable_l (enumerate : Nat → M.Domain) (onto : Function.Surjective enumerate)
    {ω : M.Domain} (hω : M.IsOmega ω) : Ol_noncompact_d Q ω := by
  obtain_dep ⟨δ, hδ, _⟩ := ZF.ordinalAddition_existsUnique hZF Q ω (hω.isOrdinal K)
  obtain_dep ⟨C, T, hC, limitModel, hT⟩ := ol_event_theory_l Q hZF hω hδ
  obtain_dep ⟨a, code⟩ := ol_limit_code_l Q hZF hω
  have aC : M.mem a C := by
    obtain_dep ⟨m, F, _, _, _, _, r, _, _, hc, _⟩ := code
    exact (hC a).mpr ⟨m, F, r, hc⟩
  exact_pack ⟨T, a, C, δ, hC, fun x hx => ((hT x).mp hx).1, aC, hδ, limitModel,
    ol_event_valid_countable_l hZF enumerate onto hω hδ hC hT code,
    fun S sub fin => ol_event_fragment_refute_l hZF hω
      (fun x hx => ⟨(hC x).mp ((hT x).mp hx).1, ((hT x).mp hx).2.1⟩) code sub fin⟩

/-- Ω 后承不紧致。有限性以及整个理论均取自任意地模型的内部。 -/
theorem ol_noncompact_l {ω : M.Domain} (hω : M.IsOmega ω) : Ol_noncompact_d Q ω := by
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  obtain_dep ⟨N, eN, theory, η, transfer, f, onto⟩ := FirstOrderSemantics.countable_env_l M hZF.1 ρ
  have hN := (theory ZF).mpr hZF
  have hw := (Formula.satisfies_isOmega_iff η .newest).mp
    ((transfer (Formula.isOmega .newest) (by simp -implicitDefEqProofs)).mp
      ((Formula.satisfies_isOmega_iff ρ .newest).mpr hω))
  let J := kp_pair_l (ZF.modelsKP hN)
  exact (ol_noncompact_sat_l Q hZF.1 ρ .newest).mp
    ((transfer (ol_noncompact_m .newest) (ol_noncompact_m_freeClosed _ rfl)).mpr
      ((ol_noncompact_sat_l J hN.1 η .newest).mpr (ol_noncompact_countable_l hN f onto hw)))

end YesMetaZFC.SetTheory.OmegaLogic

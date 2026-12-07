import YesMetaZFC.SetTheory.Pmax.Prep.MAContinuum
import YesMetaZFC.SetTheory.FunctionRetraction

/-! # MA 迭代的连续统上界与等式 `2^ω = e(η)`

在地面模型满足 `2^κ = η`（`Equinumerous I P_κ η`）时，利用 ω-c.c. 偏序上的
可数预稠密名编码与 `ZFC.uniformize_formula_l` + `ZFC.surjection_bound_l`，
证明任意 ω-c.c. 偏序 `(P, R)`（`|P| ≤ η`）的扩张都满足 `𝒫(e ω) ≤ e η`，
并联合 `MAContinuum.lean` 得到决定迭代扩张的连续统等式 `2^ω = e(η) = ω₂`。
-/

namespace YesMetaZFC.SetTheory.Pmax.Prep
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
universe u

section ContinuumUpper

variable {M : Structure.{u}} in
private set_predicate ccc_force_cond_native_d / ccc_force_cond_m (P R τ c a) in M satisfies ccc_force_cond_native_sat_l :=
  ⟪a ∈ P ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(a, P) ∧ mem_force_sat_l(P, R, P, a, c, τ)⟫

private theorem ccc_force_cond_sat_l {M : Structure.{u}} (hE : Extensional M) {m} (ρ : Env M m)
    (P R τ c a : Term m) :
    Formula.satisfies ρ (ccc_force_cond_m P R τ c a) ↔
      M.mem (a.eval ρ) (P.eval ρ) ∧ a.eval ρ ≠ P.eval ρ ∧
      Mem_force_d M (P.eval ρ) (R.eval ρ) (P.eval ρ) (a.eval ρ) (c.eval ρ) (τ.eval ρ) := by
  simp only [ccc_force_cond_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hE, mem_force_sat_l M hE]

section
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)

private set_predicate ccc_good_r_native_d / ccc_good_r_m (P R b τ n r) in M using I satisfies ccc_good_r_native_sat_l :=
  ⟪∃ x6, check_sat_l(b, n, x6) ∧ (∀ x7 x8, Formula.satisfies_orderedPairMem_iff(x7, x8, r) →
    Formula.satisfies_extensionalEq_iff_eq(x8, P) ∨ ccc_force_cond_sat_l(P, R, τ, x6, x8)) ∧
    ∀ x9 ∈ P, (∃ x10, ccc_force_cond_sat_l(P, R, τ, x6, x10) ∧ cmp_sat_l(P, R, P, x9, x10)) →
    ∃ x11 x12, Formula.satisfies_orderedPairMem_iff(x11, x12, r) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x12, P) ∧
    cmp_sat_l(P, R, P, x9, x12)⟫

end

private theorem ccc_good_r_sat_l {M : Structure.{u}} (hE : Extensional M)
    (I : kpair_convention_l.Interpretation M) {m} (ρ : Env M m) (P R b τ n r : Term m) :
    Formula.satisfies ρ (ccc_good_r_m P R b τ n r) ↔
      ∃ c, Check_d M (b.eval ρ) (n.eval ρ) c ∧
        (∀ k q, M.PairMember I k q (r.eval ρ) →
          q = P.eval ρ ∨ (M.mem q (P.eval ρ) ∧ q ≠ P.eval ρ ∧
            Mem_force_d M (P.eval ρ) (R.eval ρ) (P.eval ρ) q c (τ.eval ρ))) ∧
        (∀ p, M.mem p (P.eval ρ) →
          (∃ a, M.mem a (P.eval ρ) ∧ a ≠ P.eval ρ ∧
            Mem_force_d M (P.eval ρ) (R.eval ρ) (P.eval ρ) a c (τ.eval ρ) ∧
            Cmp_d M (P.eval ρ) (R.eval ρ) (P.eval ρ) p a) →
          ∃ k q, M.PairMember I k q (r.eval ρ) ∧ q ≠ P.eval ρ ∧
            Cmp_d M (P.eval ρ) (R.eval ρ) (P.eval ρ) p q) := by
  simp only [ccc_good_r_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    check_sat_l M hE, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_disj_iff,
    Formula.satisfies_extensionalEq_iff_eq hE, ccc_force_cond_sat_l hE,
    Formula.satisfies_forallMem_iff, cmp_sat_l M hE, Formula.satisfies_neg_iff,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  exact exists_congr fun _ => and_congr Iff.rfl
    (and_congr Iff.rfl (forall_congr' fun _ => imp_congr Iff.rfl
      (imp_congr (exists_congr fun _ => by simp only [and_assoc]) Iff.rfl)))

section
variable {E : Structure.{u}} (J : kpair_convention_l.Interpretation E)

private set_predicate ccc_real_wit_native_d / ccc_real_wit_m (ωE PE HG T' n') in E using J satisfies ccc_real_wit_native_sat_l :=
  ⟪∃ x5 x6 x7, Formula.satisfies_orderedPairMem_iff(n', x5, T') ∧ x7 ∈ ωE ∧ Formula.satisfies_orderedPairMem_iff(x7, x6, x5) ∧ x6 ∈ PE ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(x6, PE) ∧ x6 ∈ HG⟫

end

private theorem ccc_real_wit_sat_l {E : Structure.{u}} (hE : Extensional E)
    (J : kpair_convention_l.Interpretation E) {m} (ρ : Env E m) (ωE PE HG T' n' : Term m) :
    Formula.satisfies ρ (ccc_real_wit_m ωE PE HG T' n') ↔
      ∃ r q k, E.PairMember J (n'.eval ρ) r (T'.eval ρ) ∧ E.mem k (ωE.eval ρ) ∧
        E.PairMember J k q r ∧ E.mem q (PE.eval ρ) ∧ q ≠ PE.eval ρ ∧ E.mem q (HG.eval ρ) := by
  simp only [ccc_real_wit_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_orderedPairMem_iff J, Formula.satisfies_mem_iff, Formula.satisfies_neg_iff,
    Formula.satisfies_extensionalEq_iff_eq hE, Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest]

section
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)

private set_predicate ccc_hit_native_d / ccc_hit_m (P R τ c r u) in M using I satisfies ccc_hit_native_sat_l :=
  ⟪(∃ x6 x7, Formula.satisfies_orderedPairMem_iff(x6, x7, r) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x7, P) ∧
    below_sat_l(P, R, P, u, x7)) ∨ ∀ x8 ∈ P, ccc_force_cond_sat_l(P, R, τ, c, x8) →
    ¬ cmp_sat_l(P, R, P, u, x8)⟫

end

private theorem ccc_hit_sat_l {M : Structure.{u}} (hE : Extensional M)
    (I : kpair_convention_l.Interpretation M) {m} (ρ : Env M m) (P R τ c r u : Term m) :
    Formula.satisfies ρ (ccc_hit_m P R τ c r u) ↔
      (∃ k q, M.PairMember I k q (r.eval ρ) ∧ q ≠ P.eval ρ ∧
        Below_d M (P.eval ρ) (R.eval ρ) (P.eval ρ) (u.eval ρ) q) ∨
      (∀ a, M.mem a (P.eval ρ) → a ≠ P.eval ρ →
        Mem_force_d M (P.eval ρ) (R.eval ρ) (P.eval ρ) a (c.eval ρ) (τ.eval ρ) →
        ¬ Cmp_d M (P.eval ρ) (R.eval ρ) (P.eval ρ) (u.eval ρ) a) := by
  simp only [ccc_hit_m, Formula.satisfies_disj_iff, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_orderedPairMem_iff I,
    Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hE,
    below_sat_l M hE, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
    ccc_force_cond_sat_l hE, cmp_sat_l M hE, Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest]
  exact or_congr Iff.rfl (forall_congr' fun _ =>
    ⟨fun h ha hb hc => h ha ⟨ha, hb, hc⟩, fun h ha ⟨_, hb, hc⟩ => h ha hb hc⟩)

/-- 在地面 `|P| ≤ η` 与 `2^κ = η`（`Equinumerous I P_κ η`）下，任意 ω-c.c. 扩张满足 `𝒫(e ω) ≤ e η`。 -/
theorem ma_ccc_continuum_upper_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ η P R P_κ b : M.Domain} {G : M.Domain → Prop}
    (O : Cond_order_d M P R P) (hG : Generic_d M P R P G) (hb : G b)
    (hω : M.IsOmega ω)
    (hκ : M.IsInfiniteCardinal (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ)
    (hη : M.IsInfiniteCardinal (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω η)
    (hCcc : Ccc_d M (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω P R P)
    (hPη : M.CardinalLessOrEqual (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) P η)
    (hP_κ : M.IsPowerSetOf P_κ κ)
    (hPκ_η : M.Equinumerous (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) P_κ η)
    (e : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) P R P G).Domain)
    (hi : Function.Injective e)
    (he : ∀ a y, (extension_l M (ZFC.models_zf_l hZFC) P R P G).mem y (e a) ↔ ∃ c, M.mem c a ∧ e c = y)
    (hv : ∀ a s, Check_d M b a s → Qval_d M P R P G s (e a))
    {Pow_ω : (extension_l M (ZFC.models_zf_l hZFC) P R P G).Domain}
    (hPow_ω : (extension_l M (ZFC.models_zf_l hZFC) P R P G).IsPowerSetOf Pow_ω (e ω)) :
    let hZF := ZFC.models_zf_l hZFC
    let E := extension_l M hZF P R P G
    let hEZF := ZFC.models_zf_l (preserves_zfc_l O hZFC hG)
    let J := kpair_interpretation_l E hEZF.1 (KP.exists_pair (ZF.modelsKP hEZF))
    E.CardinalLessOrEqual J Pow_ω (e η) := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  let E := extension_l M hZF P R P G
  have hE : E.Models ZFC := preserves_zfc_l O hZFC hG
  let hEZF := ZFC.models_zf_l hE
  let hEKP := ZF.modelsKP hEZF
  let J := kpair_interpretation_l E hE.1 (KP.exists_pair hEKP)
  -- 1. 在 `M` 中把编码空间 `T_sp = Func(ω, Func(ω, P ∪ {P}))` 界入 `P_κ ≃ η`
  obtain_dep ⟨P', hP'⟩ := KP.exists_insert hKP P P
  have hP'_η : M.CardinalLessOrEqual I P' η := ZF.infinite_insert_l I hZF hω hη hPη hP'
  have hP'_Pκ : M.CardinalLessOrEqual I P' P_κ := by
    obtain ⟨f₁, hf₁⟩ := id hP'_η
    obtain ⟨f₂, hf₂⟩ := hPκ_η.symm hZF I
    exact ZF.exists_compositionInjection hZF I hf₁ hf₂.1
  obtain_dep ⟨A_sp, hA_sp⟩ := ZF.exists_functionSpace hZF I ω P'
  obtain ⟨F_ωκ, hF_ωκ⟩ := ZF.exists_functionSpace hZF I ω P_κ
  obtain ⟨id_ω, hid_ω⟩ := ZF.exists_identityBijection hZF I ω
  have hω_κ : M.CardinalLessOrEqual I ω κ := by
    obtain_dep ⟨g, hg⟩ := hκ.2
    exact ⟨g, hg⟩
  obtain_dep ⟨j_P, hj_P⟩ := id hP'_Pκ
  have hA_le_F := ZF.exists_functionSpaceTransportInjection hZF I hA_sp hF_ωκ hid_ω hj_P
  have hF_le_Pκ := ZF.power_function_bound_l I hZF hω hκ hω_κ hP_κ hF_ωκ
  have hA_le_Pκ : M.CardinalLessOrEqual I A_sp P_κ := by
    obtain ⟨g₁, hg₁⟩ := hA_le_F
    obtain ⟨g₂, hg₂⟩ := id hF_le_Pκ
    exact ZF.exists_compositionInjection hZF I hg₁ hg₂
  obtain_dep ⟨T_sp, hT_sp⟩ := ZF.exists_functionSpace hZF I ω A_sp
  obtain_dep ⟨j_A, hj_A⟩ := id hA_le_Pκ
  have hT_le_F := ZF.exists_functionSpaceTransportInjection hZF I hT_sp hF_ωκ hid_ω hj_A
  have hT_le_η : M.CardinalLessOrEqual I T_sp η := by
    obtain ⟨g₁, hg₁⟩ := hT_le_F
    obtain ⟨g₂, hg₂⟩ := id hF_le_Pκ
    obtain ⟨g₃, hg₃⟩ := hPκ_η
    obtain ⟨g₁₂, hg₁₂⟩ := ZF.exists_compositionInjection hZF I hg₁ hg₂
    exact ZF.exists_compositionInjection hZF I hg₁₂ hg₃.1
  -- 2. 在 `E` 中取出泛型滤子集 `H_G`，构造解码满射 `Ψ : e T_sp ↠ Pow_ω`
  obtain_dep ⟨H_G, hHG, _⟩ := Generic_d.value_set_l hZF O hG e
    (fun a => (gval_check_map_l O hZF hG hb e hv a (e a)).mpr rfl)
  let ρΨ : Env E 3 := ((⟨fun _ => e ω, fun _ => e ω⟩ : Env E 1).push (e P)).push H_G
  let φΨ : BinarySchema 3 := {
    code := closedₛ .forallE (.iff (.mem .newest (.bound 1))
      (.conj (.mem .newest (.bound 5)) (ccc_real_wit_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) .newest))) }
  have hφΨ T' S : φΨ.denote ρΨ T' S ↔ ∀ n', E.mem n' S ↔
      E.mem n' (e ω) ∧ ∃ r q k, E.PairMember J n' r T' ∧ E.mem k (e ω) ∧
        E.PairMember J k q r ∧ E.mem q (e P) ∧ q ≠ e P ∧ E.mem q H_G := by
    simp only [schema_eval, φΨ, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_conj_iff, ccc_real_wit_sat_l hE.1 J]
    rfl
  obtain_dep ⟨Ψ, hΨ_fn, hΨ_spec⟩ := ZF.exists_setFunctionFromTo_of_denote hEZF J φΨ ρΨ
    (source := e T_sp) (target := Pow_ω)
    (fun T' _ => by
      let ψ : UnarySchema 4 := { code := closedₛ ccc_real_wit_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
      obtain_dep ⟨S, hS⟩ := ZF.separation_exists_d hEZF ψ (ρΨ.push T') (e ω)
      refine ⟨S, (hφΨ T' S).mpr fun n' => (hS n').trans (and_congr_right fun _ => ?_)⟩
      simp only [schema_read, ψ, ccc_real_wit_sat_l hE.1 J, Definitional.Term.eval_newest,
        Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push,
        Term.eval_bound_four_push]
      rfl)
    (fun _ _ S₁ S₂ h1 h2 => hE.1.eq_of_same_members S₁ S₂ fun n' =>
      ((hφΨ _ S₁).mp h1 n').trans ((hφΨ _ S₂).mp h2 n').symm)
    (fun _ S _ h => (hPow_ω S).mpr fun n' hn => (((hφΨ _ S).mp h n').mp hn).1)
  have hΨ_surj : E.IsSetSurjectiveOnto J Ψ (e T_sp) Pow_ω := by
    intro X hX
    obtain_dep ⟨τ, _, hτ⟩ := value_name_l X
    let ρG : Env M 4 := (((⟨fun _ => P, fun _ => P⟩ : Env M 1).push R).push b).push τ
    let φG : BinarySchema 4 := {
      code := closedₛ ccc_good_r_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    have hφG n r : φG.denote ρG n r ↔
        ∃ c, Check_d M b n c ∧
          (∀ k q, M.PairMember I k q r → q = P ∨ (M.mem q P ∧ q ≠ P ∧ Mem_force_d M P R P q c τ)) ∧
          (∀ p, M.mem p P → (∃ a, M.mem a P ∧ a ≠ P ∧ Mem_force_d M P R P a c τ ∧ Cmp_d M P R P p a) →
            ∃ k q, M.PairMember I k q r ∧ q ≠ P ∧ Cmp_d M P R P p q) :=
      readₛ ccc_good_r_sat_l hZF.1 I _ _ _ _ _ _ _
    obtain_dep ⟨T_X, hT_fn, hT_spec⟩ := ZFC.uniformize_formula_l I hZFC φG ρG (X := ω) (Y := A_sp) (by
      intro n _
      obtain_dep ⟨c, hc, _, _⟩ := zf_check_l M hZF (hG.proper b hb).1 n
      let ρA : Env M 4 := (((⟨fun _ => P, fun _ => P⟩ : Env M 1).push R).push τ).push c
      let φA : UnarySchema 4 := {
        code := closedₛ .conj (.neg (Formula.extensionalEq .newest (.bound 4)))
          (mem_force_m (.bound 4) (.bound 3) (.bound 4) .newest (.bound 1) (.bound 2)) }
      obtain_dep ⟨A_n, hA_n⟩ := ZF.separation_exists_d hZF φA ρA P
      have hAn_spec q : M.mem q A_n ↔ M.mem q P ∧ q ≠ P ∧ Mem_force_d M P R P q c τ := by
        refine (hA_n q).trans (and_congr_right fun _ => ?_)
        simp only [schema_read, φA, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
          Formula.satisfies_extensionalEq_iff_eq hZF.1, mem_force_sat_l M hZF.1]
        rfl
      obtain_dep ⟨D_n, hDn_sub, ⟨g, hg⟩, hDn_pred⟩ :=
        ccc_predense_l O hZFC hCcc (A := A_n) (fun q hq => ((hAn_spec q).mp hq).2 |> fun h => ⟨((hAn_spec q).mp hq).1, h.1⟩)
      by_cases hDne : ∃ q₀, M.mem q₀ D_n
      · obtain ⟨q₀, hq₀⟩ := hDne
        obtain_dep ⟨r, hrFn, hrHit⟩ := ZF.injection_retract_l I hZF hg (fun _ h => h) hq₀
        have hrMem : M.mem r A_sp := (hA_sp r).mpr ⟨hrFn.1, hrFn.2.1, fun k hk =>
          let ⟨q, hqD, hkq⟩ := hrFn.2.2 k hk; ⟨q, (hP' q).mpr (Or.inl ((hAn_spec q).mp (hDn_sub q hqD)).1), hkq⟩⟩
        refine ⟨r, hrMem, (hφG n r).mpr ⟨c, hc, fun k q hkq => ?_, fun p hp ⟨a, haP, hane, haF, hpa⟩ => ?_⟩⟩
        · have hqD := hrFn.output_mem_of_pairMember hkq
          exact Or.inr ((hAn_spec q).mp (hDn_sub q hqD))
        · obtain_dep ⟨q, hqD, hpq⟩ := hDn_pred p hp ⟨a, (hAn_spec a).mpr ⟨haP, hane, haF⟩, hpa⟩
          obtain_dep ⟨k, _, hqk⟩ := hg.1.2.2 q hqD
          exact ⟨k, q, hrHit q k hqk, ((hAn_spec q).mp (hDn_sub q hqD)).2.1, hpq⟩
      · obtain_dep ⟨r, hrFn, hrSpec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I BinarySchema.constantValue
          (⟨fun _ => P, fun _ => P⟩ : Env M 1) (source := ω) (target := P')
          (fun k _ => ⟨P, (Formula.denote_constantValue_iff hZF.1 _ k P).mpr rfl⟩)
          (fun _ _ y₁ y₂ h1 h2 => ((Formula.denote_constantValue_iff hZF.1 _ _ y₁).mp h1).trans
            ((Formula.denote_constantValue_iff hZF.1 _ _ y₂).mp h2).symm)
          (fun _ y _ hy => ((Formula.denote_constantValue_iff hZF.1 _ _ y).mp hy).symm ▸ (hP' P).mpr (Or.inr rfl))
        have hrMem : M.mem r A_sp := (hA_sp r).mpr hrFn
        refine ⟨r, hrMem, (hφG n r).mpr ⟨c, hc, fun k q hkq => Or.inl
            ((Formula.denote_constantValue_iff hZF.1 _ k q).mp ((hrSpec k q).mp hkq).2),
          fun p hp ⟨a, haP, hane, haF, hpa⟩ => ?_⟩⟩
        obtain_dep ⟨q, hqD, _⟩ := hDn_pred p hp ⟨a, (hAn_spec a).mpr ⟨haP, hane, haF⟩, hpa⟩
        exact False.elim (hDne ⟨q, hqD⟩))
    have hTX_sp : M.mem T_X T_sp := (hT_sp T_X).mpr hT_fn
    refine ⟨e T_X, (he T_sp (e T_X)).mpr ⟨T_X, hTX_sp, rfl⟩,
      (hΨ_spec (e T_X) X).mpr ⟨(he T_sp (e T_X)).mpr ⟨T_X, hTX_sp, rfl⟩, (hφΨ (e T_X) X).mpr fun n' => ?_⟩⟩
    constructor
    · intro hn'X
      obtain ⟨n, hnω, rfl⟩ := (he ω n').mp ((hPow_ω X).mp hX n' hn'X)
      obtain_dep ⟨r, hrA, hnr⟩ := hT_fn.2.2 n hnω
      obtain_dep ⟨c, hc, hr_ok, hr_pred⟩ := (hφG n r).mp (hT_spec n r hnr)
      obtain_dep ⟨p, hpG, hpm⟩ := (qval_mem_forcing_l O hZF hG (hv n c hc) hτ).mpr hn'X
      have hpP := hG.proper p hpG
      let ρH : Env M 5 := ((((⟨fun _ => P, fun _ => P⟩ : Env M 1).push R).push τ).push c).push r
      let φH : UnarySchema 5 := {
        code := closedₛ ccc_hit_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
      obtain_dep ⟨D_hit, hD_hit⟩ := ZF.separation_exists_d hZF φH ρH P
      have specHit u : M.mem u D_hit ↔ M.mem u P ∧
          ((∃ k q, M.PairMember I k q r ∧ q ≠ P ∧ Below_d M P R P u q) ∨
           ∀ a, M.mem a P → a ≠ P → Mem_force_d M P R P a c τ → ¬ Cmp_d M P R P u a) := by
        refine (hD_hit u).trans (and_congr_right fun _ => ?_)
        simp only [schema_read, φH, ccc_hit_sat_l hZF.1 I, Definitional.Term.eval_newest, Term.eval_bound_one_push,
          Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push,
          Term.eval_bound_five_push]
        rfl
      obtain_dep ⟨u₀, hu₀G, hu₀D⟩ := hG.meets p hpG D_hit (fun u hu => by
        classical
        by_cases hex : ∃ a, M.mem a P ∧ a ≠ P ∧ Mem_force_d M P R P a c τ ∧ Cmp_d M P R P u a
        · obtain_dep ⟨k, q, hkq, hqne, u', hwu, hwq⟩ := hr_pred u hu.1 hex
          exact ⟨u', hwu, (specHit u').mpr ⟨hwu.1, Or.inl ⟨k, q, hkq, hqne, hwu.1, hwu.2.1, hwq⟩⟩⟩
        · exact ⟨u, below_refl_l O hu.1 hu.2.1,
            (specHit u).mpr ⟨hu.1, Or.inr fun a haP hane haF hua => hex ⟨a, haP, hane, haF, hua⟩⟩⟩)
      have hcmp : Cmp_d M P R P u₀ p := by
        obtain_dep ⟨w, hwG, hwu, hwp⟩ := hG.directed u₀ p hu₀G hpG
        exact ⟨w, ⟨(hG.proper w hwG).1, (hG.proper w hwG).2, hwu⟩, hwp⟩
      rcases ((specHit u₀).mp hu₀D).2 with ⟨k, q, hkq, hqne, hqBelow⟩ | hNo
      · rcases hr_ok k q hkq with rfl | ⟨hqP, _, _⟩
        · exact False.elim (hqne rfl)
        · have hqG : G q := hG.upward u₀ q hu₀G hqP hqBelow.2.2
          have hrFn := (hA_sp r).mp hrA
          exact_pack ⟨(image_member_l e hi he).mpr hnω, e r, e q, e k,
            (image_entries_l e he hT_fn.1.1 (e n) (e r)).mpr ⟨n, r, hnr, rfl, rfl⟩,
            (image_member_l e hi he).mpr (hrFn.input_mem_of_pairMember hkq),
            (image_entries_l e he hrFn.1.1 (e k) (e q)).mpr ⟨k, q, hkq, rfl, rfl⟩,
            (image_member_l e hi he).mpr hqP,
            fun heq => hqne (hi heq), (hHG (e q)).mpr ⟨q, hqG, rfl⟩⟩
      · exact False.elim (hNo p hpP.1 hpP.2 hpm hcmp)
    · rintro ⟨hnω', r', q', k', hnr', _, hkq', _, hq'ne, hq'H⟩
      obtain ⟨n, hnω, rfl⟩ := (he ω n').mp hnω'
      obtain_dep ⟨r, hrA, hnr⟩ := hT_fn.2.2 n hnω
      have hr'_eq : r' = e r := by
        obtain_dep ⟨n₁, r₁, hnr₁, hn_eq, hr_eq⟩ := (image_entries_l e he hT_fn.1.1 (e n) r').mp hnr'
        have hn₁ := hi hn_eq
        subst n₁
        have hr₁ := hT_fn.1.2 n r₁ r hnr₁ hnr
        subst r₁
        exact hr_eq.symm
      subst r'
      have hrFn := (hA_sp r).mp hrA
      obtain_dep ⟨k_a, q_a, hkq_a, _, hq_eq⟩ := (image_entries_l e he hrFn.1.1 k' q').mp hkq'
      obtain_dep ⟨q_b, hqbG, hqb_eq⟩ := (hHG q').mp hq'H
      have hqa_eq : q_a = q_b := hi (hq_eq.trans hqb_eq.symm)
      subst q_b
      obtain_dep ⟨c, hc, hr_ok, _⟩ := (hφG n r).mp (hT_spec n r hnr)
      rcases hr_ok k_a q_a hkq_a with rfl | ⟨_, _, hqm⟩
      · exact False.elim (hq'ne hq_eq.symm)
      · exact (qval_mem_forcing_l O hZF hG (hv n c hc) hτ).mp ⟨q_a, hqbG, hqm⟩
  have hPow_le_T := ZFC.surjection_bound_l J hE hΨ_fn hΨ_surj
  obtain ⟨f_Tη, hf_Tη⟩ := hT_le_η
  have hT_le_E : E.CardinalLessOrEqual J (e T_sp) (e η) :=
    ⟨e f_Tη, image_injection_l (hEM := hZF.1) (hPM := KP.exists_pair hKP)
      (hEN := hE.1) (hPN := KP.exists_pair hEKP) e hi he hf_Tη⟩
  obtain ⟨g₁, hg₁⟩ := hPow_le_T
  obtain ⟨g₂, hg₂⟩ := hT_le_E
  exact ZF.exists_compositionInjection hEZF J hg₁ hg₂

/-- 若地面满足 `2^κ = η`（`Equinumerous I P_κ η`），则决定迭代扩张满足
`e(κ) = ω₁`、`e(η) = ω₂` 且 `2^ω = e(η)`（`𝒫(e ω)` 与 `e η` 等势）。 -/
theorem ma_decided_continuum_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ η K_sq P_chk G_pair C_chk A_κ T_triv B_dec T_sp Φ P_κ
      sη F H D_η V_η D_dec V_dec F_emb : M.Domain}
    (hω : M.IsOmega ω)
    (hκ : M.IsHartogsNumber (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ ω)
    (hη : M.IsCardinalSuccessor (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η κ)
    (hΦ : M.IsSetFunction (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) Φ)
    (hTsp : ∀ τ, M.mem τ T_sp ↔ Ma_task_d
      (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω K_sq B_dec τ)
    (hFib : ∀ τ, M.mem τ T_sp → ∃ F_τ,
      M.IsSetInjectionFromTo (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
        F_τ η η ∧
      ∀ δ α, M.PairMember (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
        δ α F_τ → M.PairMember (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) α τ Φ)
    {e₀ : M.Domain} (he₀ : ∀ x, ¬ M.mem x e₀) (hA : Check_d M e₀ κ A_κ)
    (hPair : Check_pair_d M (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) e₀ κ K_sq P_chk G_pair)
    (hTriv : Check_d M e₀ K_sq T_triv)
    (hBdec : B_dec_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω η C_chk B_dec)
    (hP_κ : M.IsPowerSetOf P_κ κ)
    (hPκ_η : M.Equinumerous (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) P_κ η)
    (hsη : M.SuccessorOf sη η)
    (hIter : Row_iteration_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      false ω e₀ ma_iter_rule_s (ma_iter_rule_env_l Φ A_κ G_pair T_triv) sη F H)
    (hDη : Entry_d M η D_η F) (hVη : Entry_d M η V_η H)
    (hDdec : ∀ p, M.mem p D_dec ↔ M.mem p D_η ∧ M.mem p B_dec)
    (hFemb : ∀ p q, Entry_d M p q F_emb ↔ M.mem p D_dec ∧ q = p)
    (hOdec : Cond_order_d M D_dec V_dec D_dec)
    (hEmb : Dense_embed_d M D_dec V_dec D_dec D_η V_η D_η F_emb)
    (hCCCη : Ccc_d M (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω D_η V_η D_η)
    (hCCCdec : Ccc_d M (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω D_dec V_dec D_dec)
    (hEq : M.Equinumerous (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) D_dec η)
    {G_η : M.Domain → Prop} (hGη : Generic_d M D_η V_η D_η G_η) :
    let hZF := ZFC.models_zf_l hZFC
    let E := extension_l M hZF D_η V_η D_η G_η
    let hEZF := ZFC.models_zf_l (preserves_zfc_l (hIter.1.stages η D_η V_η hDη hVη).order hZFC hGη)
    let J := kpair_interpretation_l E hEZF.1 (KP.exists_pair (ZF.modelsKP hEZF))
    ∃ e : M.Domain → E.Domain,
      Function.Injective e ∧ (∀ a y, E.mem y (e a) ↔ ∃ c, M.mem c a ∧ e c = y) ∧
      (∀ a s, Check_d M e₀ a s → Qval_d M D_η V_η D_η G_η s (e a)) ∧
      E.Models ZFC ∧ E.IsOmega (e ω) ∧ E.IsHartogsNumber J (e κ) (e ω) ∧
      E.IsCardinalSuccessor J (e η) (e κ) ∧
      ∃ Pow_ω, E.IsPowerSetOf Pow_ω (e ω) ∧ E.Equinumerous J Pow_ω (e η) := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  have hStage_η := hIter.1.stages η D_η V_η hDη hVη
  obtain_dep ⟨hκInf, hηInf, hκη, _⟩ := succ_cardinal_inf_l hZF I hω hκ hη
  have he₀G : G_η e₀ := by
    obtain_dep ⟨b, hb⟩ := hGη.inhabited
    exact hGη.upward b e₀ hb hStage_η.base (hStage_η.top b (hGη.proper b hb).1)
  have he₀B : M.mem e₀ B_dec := (hBdec e₀).mpr (ZF.fn_empty_l I hZF hω he₀)
  have he₀Dec : M.mem e₀ D_dec := (hDdec e₀).mpr ⟨hStage_η.base, he₀B⟩
  obtain_dep ⟨e_η, hv_η, he_η, hi_η⟩ := check_map_l hStage_η.order hZF hGη he₀G
  obtain_dep ⟨hE, hωE, hκHart, _, hηSucc, _⟩ :=
    ccc_preserves_omega12_l hStage_η.order hZFC hGη hω hκ hη he₀G hCCCη e_η hi_η he_η hv_η
  let E := extension_l M hZF D_η V_η D_η G_η
  let hEZF := ZFC.models_zf_l hE
  let hEKP := ZF.modelsKP hEZF
  let J := kpair_interpretation_l E hE.1 (KP.exists_pair hEKP)
  obtain_dep ⟨Pow_ω, hPow_ω, hLower⟩ :=
    ma_decided_continuum_lower_l hZFC hω hκInf hηInf hΦ hFib he₀ hA hPair hTriv he₀B hTsp hsη hIter hDη hVη hGη
      e_η hi_η he_η hv_η
  let G_dec := Pull_generic_d M F_emb G_η
  have hPull_inh := hEmb.embed.pull_inhabited_l hOdec hZF hGη
  have hGdec : Generic_d M D_dec V_dec D_dec G_dec :=
    reg_generic_l hOdec hStage_η.order hZF hEmb.embed hGη hPull_inh
  have he₀Gdec : G_dec e₀ := ⟨e₀, (hFemb e₀ e₀).mpr ⟨he₀Dec, rfl⟩, he₀G⟩
  obtain_dep ⟨e_d, hv_d, he_d, hi_d⟩ := check_map_l hOdec hZF hGdec he₀Gdec
  let E_dec := extension_l M hZF D_dec V_dec D_dec G_dec
  have hE_dec : E_dec.Models ZFC := preserves_zfc_l hOdec hZFC hGdec
  let hEZF_dec := ZFC.models_zf_l hE_dec
  let hEKP_dec := ZF.modelsKP hEZF_dec
  let J_dec := kpair_interpretation_l E_dec hE_dec.1 (KP.exists_pair hEKP_dec)
  obtain ⟨Pow_ω_d, hPow_d⟩ := ZF.exists_powerSet hEZF_dec (e_d ω)
  have hUpper_d : E_dec.CardinalLessOrEqual J_dec Pow_ω_d (e_d η) :=
    ma_ccc_continuum_upper_l hZFC hOdec hGdec he₀Gdec hω hκInf hηInf hCCCdec
      (let ⟨f_eq, hf_eq⟩ := hEq; ⟨f_eq, hf_eq.1⟩) hP_κ hPκ_η
      e_d hi_d he_d hv_d hPow_d
  obtain_dep ⟨φ, _, φ_mem, φ_inj, φ_surj, φ_grd⟩ :=
    dense_extension_iso_l hOdec hStage_η.order hZF hEmb hGη
  have hφ_he : ∀ a y, E.mem y (φ a) ↔ ∃ c, E_dec.mem c a ∧ φ c = y := fun a y => by
    constructor
    · intro hy
      obtain ⟨c, rfl⟩ := φ_surj y
      exact ⟨c, (φ_mem c a).mpr hy, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact (φ_mem c a).mp hc
  have hφPow : φ Pow_ω_d = Pow_ω := by
    apply hE.1.eq_of_same_members
    intro z
    obtain ⟨z', rfl⟩ := φ_surj z
    refine (φ_mem z' Pow_ω_d).symm.trans ((hPow_d z').trans ?_)
    refine ⟨fun hz => (hPow_ω (φ z')).mpr fun y hy => ?_, fun hz y hy => ?_⟩
    · obtain ⟨y', hy', rfl⟩ := (hφ_he z' y).mp hy
      have hω_eq := φ_grd e₀ e₀ he₀Gdec he₀G ((hFemb e₀ e₀).mpr ⟨he₀Dec, rfl⟩) e_d e_η hv_d hv_η ω
      exact hω_eq ▸ (φ_mem y' (e_d ω)).mp (hz y' hy')
    · have hω_eq := φ_grd e₀ e₀ he₀Gdec he₀G ((hFemb e₀ e₀).mpr ⟨he₀Dec, rfl⟩) e_d e_η hv_d hv_η ω
      exact (φ_mem y (e_d ω)).mpr (hω_eq.symm ▸ (hPow_ω (φ z')).mp hz (φ y) ((φ_mem y z').mp hy))
  have hUpper : E.CardinalLessOrEqual J Pow_ω (e_η η) := by
    have hη_eq : φ (e_d η) = e_η η :=
      φ_grd e₀ e₀ he₀Gdec he₀G ((hFemb e₀ e₀).mpr ⟨he₀Dec, rfl⟩) e_d e_η hv_d hv_η η
    obtain_dep ⟨f_u, hf_u⟩ := hUpper_d
    exact ⟨φ f_u, hφPow ▸ hη_eq ▸ image_injection_l (hEM := hE_dec.1) (hPM := KP.exists_pair hEKP_dec)
      (hEN := hE.1) (hPN := KP.exists_pair hEKP) φ φ_inj hφ_he hf_u⟩
  exact_pack ⟨e_η, hi_η, he_η, hv_η, hE, hωE, hκHart, hηSucc, Pow_ω, hPow_ω,
    ZF.equinumerous_of_cardinalLessOrEqual hEZF J hUpper hLower⟩

end ContinuumUpper

end YesMetaZFC.SetTheory.Pmax.Prep


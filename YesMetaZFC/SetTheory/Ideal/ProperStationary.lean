import YesMetaZFC.SetTheory.Ideal.CountableClubTrace
import YesMetaZFC.SetTheory.Ideal.Nonstationary
import YesMetaZFC.Model.Forcing.Closed.Proper
import YesMetaZFC.Model.Forcing.Reflection.Criterion
import YesMetaZFC.Model.Forcing.Ground.Ordinals

/-! # proper 与可数闭强迫的平稳性保持

在任意成员满单射下直接给出 club 的正向像保持与平稳性的反向反射。
随后利用 ω₁ 连续初等闭链与主条件，借助可数反射消除外部可数性前提，
在 ZFC 中证明 proper 偏序保持 ω₁ 上的平稳集与非平稳理想迹，并将其特化到可数闭偏序。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project Model.Forcing.Internal
universe u v

/-- 成员满单射保持普通序数 club（纯结构层，不需集合论公理）。 -/
theorem oc_image_club_l {M : Structure.{u}} {N : Structure.{v}}
    (e : M.Domain → N.Domain) (hi : Function.Injective e)
    (hf : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {κ C : M.Domain} (hC : Oc_club_d κ C) : Oc_club_d (e κ) (e C) := by
  have hmem {a b} : M.mem a b ↔ N.mem (e a) (e b) :=
    ⟨fun h => (hf b (e a)).mpr ⟨a, h, rfl⟩,
     fun h => let ⟨x, hx, he⟩ := (hf b (e a)).mp h; hi he ▸ hx⟩
  refine ⟨⟨fun y hy => ?_, fun y hyκ hacc => ?_⟩, fun y hyκ => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (hf C y).mp hy
    exact hmem.mp (hC.1.1 x hx)
  · obtain ⟨α, hακ, rfl⟩ := (hf κ y).mp hyκ
    refine hmem.mp (hC.1.2 α hακ ⟨?_, fun β hβα => ?_⟩)
    · obtain_dep ⟨y₀, hy₀α, hy₀C⟩ := hacc.1
      obtain ⟨β, hβα, rfl⟩ := (hf α y₀).mp hy₀α
      exact ⟨β, hβα, hmem.mpr hy₀C⟩
    · obtain_dep ⟨y₁, hy₁α, hβy₁, hy₁C⟩ := hacc.2 (e β) (hmem.mp hβα)
      obtain ⟨γ, hγα, rfl⟩ := (hf α y₁).mp hy₁α
      exact ⟨γ, hγα, hmem.mpr hβy₁, hmem.mpr hy₁C⟩
  · obtain ⟨β, hβκ, rfl⟩ := (hf κ y).mp hyκ
    obtain_dep ⟨α, hαC, hβα⟩ := hC.2 β hβκ
    exact ⟨e α, hmem.mp hαC, hmem.mp hβα⟩

/-- 成员满单射将目标的平稳性反向反射回原结构。 -/
theorem oc_stationary_reflect_l {M : Structure.{u}} {N : Structure.{v}}
    (e : M.Domain → N.Domain) (hi : Function.Injective e)
    (hf : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {κ S : M.Domain} (hst : Oc_stationary_d (e κ) (e S)) : Oc_stationary_d κ S := by
  have hmem {a b} : M.mem a b ↔ N.mem (e a) (e b) :=
    ⟨fun h => (hf b (e a)).mpr ⟨a, h, rfl⟩,
     fun h => let ⟨x, hx, he⟩ := (hf b (e a)).mp h; hi he ▸ hx⟩
  refine ⟨fun x hx => hmem.mpr (hst.1 (e x) (hmem.mp hx)), fun C hC => ?_⟩
  obtain_dep ⟨y, hyS, hyC⟩ := hst.2 (e C) (oc_image_club_l e hi hf hC)
  obtain ⟨x, hxS, rfl⟩ := (hf S y).mp hyS
  exact ⟨x, hxS, hmem.mpr hyC⟩

section Proper

section
variable {M : Structure.{u}}

private set_predicate ps_wit_d / ps_wit_m (B R z b κ τ s ξ η) in M :=
  ⟪η ∈ κ ∧ ξ ∈ η ∧ ∃ c, check_sat_l(b, η, c) ∧ mem_force_sat_l(B, R, z, s, c, τ)⟫

private set_predicate ps_dense_elem_d / ps_dense_elem_m (B R z b p₀ κ τ ξ s) in M :=
  ⟪s ∈ B ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(s, z) ∧
    (¬ cmp_sat_l(B, R, z, s, p₀) ∨ below_sat_l(B, R, z, s, p₀) ∧ ∃ η, ps_wit_d(B, R, z, b, κ, τ, s, ξ, η))⟫

private set_predicate ps_dense_def_d / ps_dense_def_m (B R z b p₀ κ τ ξ D) in M :=
  ⟪∀ s, s ∈ D ↔ ps_dense_elem_d(B, R, z, b, p₀, κ, τ, ξ, s)⟫

private set_predicate ps_cover_d / ps_cover_m (B R z b p₀ κ τ N δ) in M :=
  ⟪∀ ξ ∈ δ,  ∃ D, D ∈ N ∧ dense_set_sat_l(B, R, z, D) ∧ ∀ s ∈ D, s ∈ N →
    ¬ cmp_sat_l(B, R, z, s, p₀) ∨ below_sat_l(B, R, z, s, p₀) ∧ ∃ η, η ∈ N ∧
    ps_wit_d(B, R, z, b, κ, τ, s, ξ, η)⟫

private set_predicate ps_beta_native_d / ps_beta_m (B R z b κ τ ξ t) in M satisfies ps_beta_native_sat_l :=
  ⟪∃ x8, below_sat_l(B, R, z, x8, t) ∧ ∃ x9, ps_wit_d(B, R, z, b, κ, τ, x8, ξ, x9)⟫

end

private theorem ps_beta_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (B R z b κ τ ξ t : Term d) :
    Formula.satisfies ρ (ps_beta_m B R z b κ τ ξ t) ↔
      ∃ s, Below_d M (B.eval ρ) (R.eval ρ) (z.eval ρ) s (t.eval ρ) ∧
        ∃ η, ps_wit_d (B.eval ρ) (R.eval ρ) (z.eval ρ) (b.eval ρ)
          (κ.eval ρ) (τ.eval ρ) s (ξ.eval ρ) η := by
  simp only [ps_beta_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    below_sat_l M hE, ps_wit_sat_l hE, Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest]

private theorem eval_bound_eight_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 8))
    (v : M.Domain) :
    Definitional.Term.eval (ρ.push v) (.bound 8) = Definitional.Term.eval ρ (.bound 7) := rfl

private theorem eval_bound_nine_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 9))
    (v : M.Domain) :
    Definitional.Term.eval (ρ.push v) (.bound 9) = Definitional.Term.eval ρ (.bound 8) := rfl

private noncomputable def ps_alpha_club_m : Formula 1 2 := oc_club_m (.bound 1) .newest
derive_free_closed ps_alpha_club_m

variable {M : Structure.{u}} in
private set_predicate Ps_alpha_valid_fields_d / ps_alpha_valid_m (B R z b p₀ κ cκ δ cδ τ q N) in M
    using (2 : Nat), ps_alpha_club_m, ps_alpha_club_m_freeClosed satisfies ps_alpha_valid_read_l :=
  ⟪b ∈ B ∧ below_sat_l(B, R, z, p₀, b) ∧ below_sat_l(B, R, z, q, p₀) ∧
    check_sat_l(b, κ, cκ) ∧ check_sat_l(b, δ, cδ) ∧ name_sat_l(B, τ) ∧
    force_at_anchor_sat_l(rowₛ[τ,cκ], B, R, z, p₀, τ) ∧ δ ∈ κ ∧ Formula.satisfies_isLimitOrdinal_iff(δ) ∧
    (∀ ξ ∈ N, ξ ∈ κ → ξ ∈ δ) ∧ ps_cover_sat_l(B, R, z, b, p₀, κ, τ, N, δ) ∧ mstr_sat_l(B, R, z, N, q)⟫

private theorem ps_alpha_valid_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (B R z b p₀ κ cκ δ cδ τ q N : Term d) :
    Formula.satisfies ρ (ps_alpha_valid_m B R z b p₀ κ cκ δ cδ τ q N) ↔
      M.mem (b.eval ρ) (B.eval ρ) ∧
      Below_d M (B.eval ρ) (R.eval ρ) (z.eval ρ) (p₀.eval ρ) (b.eval ρ) ∧
      Below_d M (B.eval ρ) (R.eval ρ) (z.eval ρ) (q.eval ρ) (p₀.eval ρ) ∧
      Check_d M (b.eval ρ) (κ.eval ρ) (cκ.eval ρ) ∧
      Check_d M (b.eval ρ) (δ.eval ρ) (cδ.eval ρ) ∧
      Name_d M (B.eval ρ) (τ.eval ρ) ∧
      Forces_d M (B.eval ρ) (R.eval ρ) (z.eval ρ) (oc_club_m (d := 2) (.bound 1) .newest)
        ⟨fun i => ((Fin.cases τ (fun _ => cκ) : Fin 2 → Term d) i).eval ρ, ρ.free⟩ (p₀.eval ρ) ∧
      M.mem (δ.eval ρ) (κ.eval ρ) ∧
      M.IsLimitOrdinal (δ.eval ρ) ∧
      (∀ ξ, M.mem ξ (N.eval ρ) → M.mem ξ (κ.eval ρ) → M.mem ξ (δ.eval ρ)) ∧
      ps_cover_d (B.eval ρ) (R.eval ρ) (z.eval ρ) (b.eval ρ) (p₀.eval ρ)
        (κ.eval ρ) (τ.eval ρ) (N.eval ρ) (δ.eval ρ) ∧
      Mstr_d M (B.eval ρ) (R.eval ρ) (z.eval ρ) (N.eval ρ) (q.eval ρ) := by
  rw [ps_alpha_valid_read_l hE, Ps_alpha_valid_fields_d]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ Iff.rfl
  exact forces_env_l hE ps_alpha_club_m ps_alpha_club_m_freeClosed _ _
    (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))) _

variable {M : Structure.{u}} in
private set_predicate ps_er_d / ps_er_m (B R z b p₀ S τ r) in M :=
  ⟪below_sat_l(B, R, z, r, p₀) ∧ ∃ δ, δ ∈ S ∧ ∃ c, check_sat_l(b, δ, c) ∧ mem_force_sat_l(B, R, z, r, c, τ)⟫

variable {M : Structure.{u}} in
private set_predicate ps_ed_d / ps_ed_m (R N D u) in M :=
  ⟪∃ s, s ∈ D ∧ s ∈ N ∧ entry_sat_l(u, s, R)⟫

/-- Shelah 定理：任意 proper 强迫在 ω₁ = h(ω) 上精确保持与反射平稳性。 -/
theorem proper_stationary_l {M : SetTheory.Structure.{u}} {B R z : M.Domain}
    (O : Cond_order_d M B R z) (hZFC : M.Models ZFC) {U : M.Domain → Prop}
    (hU : Generic_d M B R z U) {ω κ b : M.Domain} (hω : M.IsOmega ω)
    (hκ : M.IsHartogsNumber (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ ω)
    (hPr : Proper_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω B R z)
    (hb : U b)
    (e : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B R z U).Domain)
    (hi : Function.Injective e)
    (he : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y)
    (hv : ∀ a s, Check_d M b a s → Qval_d M B R z U s (e a)) (S : M.Domain) :
    Oc_stationary_d (e κ) (e S) ↔ Oc_stationary_d κ S := by
  classical
  have hZF := ZFC.models_zf_l hZFC
  have hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  let E := extension_l M hZF B R z U
  refine ⟨oc_stationary_reflect_l e hi he, fun hS => ?_⟩
  refine ⟨fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (he S y).mp hy
    exact (he κ (e x)).mpr ⟨x, hS.1 x hx, rfl⟩, fun D hD => ?_⟩
  obtain_dep ⟨τ, hτN, hτval⟩ := value_name_l (R := R) (z := z) (U := U) D
  have hbB := (hU.proper b hb).1
  obtain_dep ⟨cκ, hcκ, hcκN, _⟩ := zf_check_l M hZF hbB κ
  let ρc : Env M 2 := (⟨Fin.elim0, fun _ => cκ⟩ : Env M 0).push cκ |>.push τ
  let ηc : Env E 2 := (⟨Fin.elim0, fun _ => e κ⟩ : Env E 0).push (e κ) |>.push D
  have hρc : Env_val_d hZF ρc ηc := by
    intro t
    cases t with
    | free _ => exact hv κ cκ hcκ
    | bound i =>
      rcases i with ⟨_ | _ | _, hi⟩
      · exact hτval
      · exact hv κ cκ hcκ
      · omega
  have htr : Formula.satisfies ηc (oc_club_m (.bound 1) .newest) := by
    simp only [ηc, oc_club_sat_l, Term.eval_bound_one_push, Term.eval_bound_zero_push,
      Definitional.Term.eval_newest]
    exact hD
  obtain_dep ⟨p₀₀, hp₀₀U, hp₀₀f⟩ := (forcing_truth_l O hZF hU (oc_club_m (.bound 1) .newest)
    (by simp -implicitDefEqProofs) ρc ηc hρc).mpr htr
  obtain_dep ⟨p₀, hp₀U, hp₀p₀₀, hp₀b⟩ := hU.directed p₀₀ b hp₀₀U hb
  have hp₀B := (hU.proper p₀ hp₀U).1
  have hp₀z := (hU.proper p₀ hp₀U).2
  have hp₀bB : Below_d M B R z p₀ b := ⟨hp₀B, hp₀z, hp₀b⟩
  have hp₀f : Forces_d M B R z (oc_club_m (.bound 1) .newest) ρc p₀ :=
    (forces_regular_l O hZF (oc_club_m (.bound 1) .newest) ρc (fun t => by
      cases t with
      | free _ => exact hcκN
      | bound i =>
        rcases i with ⟨_ | _ | _, hi⟩
        · exact hτN
        · exact hcκN
        · omega)).1 p₀₀ p₀ (hU.proper p₀₀ hp₀₀U).1 ⟨hp₀B, hp₀z, hp₀p₀₀⟩ hp₀₀f
  have hdenseElem : ∀ ξ, M.mem ξ κ → ∀ r, M.mem r B → r ≠ z →
      ∃ s, Below_d M B R z s r ∧ ps_dense_elem_d B R z b p₀ κ τ ξ s := by
    intro ξ hξκ r hrB hrz
    by_cases hcmp : Cmp_d M B R z r p₀
    · obtain_dep ⟨t, htr', htp₀⟩ := hcmp
      let ρr : Env M 10 := ((((((((((⟨Fin.elim0, fun _ => B⟩ : Env M 0).push B).push R).push z).push
        b).push p₀).push κ).push cκ).push τ).push ξ).push t
      let αr : Formula 1 10 :=
        .conj (.mem (.bound 6) (.bound 9))
        (.conj (below_m (.bound 9) (.bound 8) (.bound 7) (.bound 5) (.bound 6))
        (.conj (below_m (.bound 9) (.bound 8) (.bound 7) (.bound 0) (.bound 5))
        (.conj (.mem (.bound 1) (.bound 4))
        (.conj (check_m (.bound 6) (.bound 4) (.bound 3))
        (.conj (name_m (.bound 9) (.bound 2))
          (force_at_m (oc_club_m (.bound 1) .newest)
              (Fin.cases (.bound 2) (fun _ => .bound 3) : Fin 2 → Term 10)
            (.bound 9) (.bound 8) (.bound 7) (.bound 5)))))))
      let βr : Formula 1 10 :=
        ps_beta_m (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 4) (.bound 2) (.bound 1) (.bound 0)
      have hαr (N' : SetTheory.Structure.{u}) (hE : Extensional N') (η : Env N' 10) :
          Formula.satisfies η αr ↔ N'.mem (η.bound 6) (η.bound 9) ∧
            Below_d N' (η.bound 9) (η.bound 8) (η.bound 7) (η.bound 5) (η.bound 6) ∧
            Below_d N' (η.bound 9) (η.bound 8) (η.bound 7) (η.bound 0) (η.bound 5) ∧
            N'.mem (η.bound 1) (η.bound 4) ∧ Check_d N' (η.bound 6) (η.bound 4) (η.bound 3) ∧
            Name_d N' (η.bound 9) (η.bound 2) ∧
            Forces_d N' (η.bound 9) (η.bound 8) (η.bound 7) (oc_club_m (d := 2) (.bound 1) .newest)
              ⟨fun i => ((Fin.cases (.bound 2) (fun _ => .bound 3) : Fin 2 → Term 10) i).eval η, η.free⟩
              (η.bound 5) := by
        simp only [αr, Formula.satisfies_conj_iff, below_sat_l N' hE, Formula.satisfies_mem_iff,
          check_sat_l N' hE, name_sat_l N' hE, force_at_sat_l, Term.eval_bound]
      have hαrClosed : αr.FreeClosed := by
        simp only [αr, Definitional.Formula.FreeClosed]
        exact_pack ⟨⟨rfl, rfl⟩, below_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
          below_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl, ⟨rfl, rfl⟩,
          check_m_freeClosed _ _ _ rfl rfl rfl, name_m_freeClosed _ _ rfl rfl,
          force_at_closed_l _ _ _ _ _ _ (by simp -implicitDefEqProofs)
            (Fin.cases rfl (fun _ => rfl)) rfl rfl rfl rfl⟩
      have hβrClosed : βr.FreeClosed :=
        ps_beta_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
      have hαrValid : ∀ N' : SetTheory.Structure.{u}, N'.Models ZF → ∀ η : Env N' 10,
          Cond_order_d N' ((Term.bound 9).eval η) ((Term.bound 8).eval η) ((Term.bound 7).eval η) →
          Formula.satisfies η αr → ∀ U', Generic_d N' ((Term.bound 9).eval η)
            ((Term.bound 8).eval η) ((Term.bound 7).eval η) U' →
          U' ((Term.bound 0).eval η) → Formula.satisfies η βr := by
        intro N' hN' η L hr U' hU' htU'
        obtain_dep ⟨hbB', hp₀b', htp₀', hξκ', hcκ', hτ', hp₀f'⟩ := (hαr N' hN'.1 η).mp hr
        have hp₀U' : U' (η.bound 5) := hU'.upward (η.bound 0) (η.bound 5) htU' hp₀b'.1 htp₀'.2.2
        have hbU' : U' (η.bound 6) := hU'.upward (η.bound 5) (η.bound 6) hp₀U' hbB' hp₀b'.2.2
        obtain_dep ⟨e', hv', he', hi'⟩ := check_map_l L hN' hU' hbU'
        obtain_dep ⟨D', hD'⟩ := name_value_l (R := η.bound 8) (z := η.bound 7) (U := U') hτ'
        let σc : Env N' 2 := ⟨fun i => ((Fin.cases (.bound 2) (fun _ => .bound 3) : Fin 2 → Term 10) i).eval η, η.free⟩
        let σc' : Env N' 2 := (⟨Fin.elim0, fun _ => η.bound 3⟩ : Env N' 0).push (η.bound 3) |>.push (η.bound 2)
        have hσc : Forces_d N' (η.bound 9) (η.bound 8) (η.bound 7) (oc_club_m (d := 2) (.bound 1) .newest)
            σc' (η.bound 5) :=
          (forces_env_l hN'.1 (oc_club_m (d := 2) (.bound 1) .newest) (by simp -implicitDefEqProofs) σc σc'
            (fun i => by rcases i with ⟨_ | _ | _, hi⟩; rfl; rfl; omega) (η.bound 5)).mp hp₀f'
        let E' := extension_l N' hN' (η.bound 9) (η.bound 8) (η.bound 7) U'
        let ηc' : Env E' 2 := (⟨Fin.elim0, fun _ => e' (η.bound 4)⟩ : Env E' 0).push (e' (η.bound 4)) |>.push D'
        have hval' : Env_val_d hN' σc' ηc' := by
          intro v
          cases v with
          | free _ => exact hv' (η.bound 4) (η.bound 3) hcκ'
          | bound i =>
            rcases i with ⟨_ | _ | _, hi⟩
            · exact hD'
            · exact hv' (η.bound 4) (η.bound 3) hcκ'
            · omega
        have hDc' : Oc_club_d (e' (η.bound 4)) D' :=
          (oc_club_sat_l ηc' (.bound 1) .newest).mp
            ((forcing_truth_l L hN' hU' (oc_club_m (.bound 1) .newest)
              (by simp -implicitDefEqProofs) σc' ηc' hval').mp ⟨η.bound 5, hp₀U', hσc⟩)
        obtain_dep ⟨y, hyD', hξy⟩ := hDc'.2 (e' (η.bound 1)) ((he' (η.bound 4) (e' (η.bound 1))).mpr ⟨η.bound 1, hξκ', rfl⟩)
        have hyκ' : E'.mem y (e' (η.bound 4)) := hDc'.1.1 y hyD'
        obtain ⟨η₀, hη₀κ', rfl⟩ := (he' (η.bound 4) y).mp hyκ'
        have hξη' : N'.mem (η.bound 1) η₀ := by
          obtain_dep ⟨x, hx, heq⟩ := (he' η₀ (e' (η.bound 1))).mp hξy
          exact hi' heq ▸ hx
        obtain_dep ⟨cη, hcη, _, _⟩ := zf_check_l N' hN' hbB' η₀
        obtain_dep ⟨r₁, hr₁U', hmem⟩ := (qval_mem_forcing_l L hN' hU' (hv' η₀ cη hcη) hD').mpr hyD'
        obtain_dep ⟨s, hsU', hsr₁, hst'⟩ := hU'.directed r₁ (η.bound 0) hr₁U' htU'
        have hsB' := (hU'.proper s hsU').1
        have hsz' := (hU'.proper s hsU').2
        simp only [βr, ps_beta_sat_l hN'.1, Term.eval_bound]
        exact_pack ⟨s, ⟨hsB', hsz', hst'⟩, η₀, hη₀κ', hξη', cη, hcη,
          (regular_mem_l L cη (η.bound 2)).1 r₁ s (hU'.proper r₁ hr₁U').1 ⟨hsB', hsz', hsr₁⟩ hmem⟩
      have hαrRaw : Formula.satisfies ρr αr := by
        refine (hαr M hZF.1 ρr).mpr ⟨hbB, hp₀bB, ⟨htr'.1, htr'.2.1, htp₀⟩, hξκ, hcκ, hτN, ?_⟩
        exact (forces_env_l hZF.1 (oc_club_m (d := 2) (.bound 1) .newest) (by simp -implicitDefEqProofs)
          ρc _ (fun i => by rcases i with ⟨_ | _ | _, hi⟩; rfl; rfl; omega) p₀).mp hp₀f
      have hres : Formula.satisfies ρr βr :=
        source_of_generics_l αr βr hαrClosed hβrClosed (.bound 9) (.bound 8) (.bound 7) (.bound 0)
          rfl rfl rfl rfl hαrValid hZF ρr O htr'.1 htr'.2.1 hαrRaw
      simp only [βr, ps_beta_sat_l hZF.1, ρr, Term.eval_bound_zero_push, Term.eval_bound_one_push,
        Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push,
        Term.eval_bound_five_push, Term.eval_bound_six_push, Term.eval_bound_seven_push,
        eval_bound_eight_push, eval_bound_nine_push] at hres
      obtain_dep ⟨s, hst, η, hηκ, hξη, cη, hcη, hf⟩ := hres
      exact ⟨s, below_trans_l O hrB hst htr', hst.1, hst.2.1,
        Or.inr ⟨below_trans_l O hp₀B hst ⟨htr'.1, htr'.2.1, htp₀⟩, η, hηκ, hξη, cη, hcη, hf⟩⟩
    · exact ⟨r, below_refl_l O hrB hrz, hrB, hrz, Or.inl hcmp⟩
  obtain_dep ⟨PB, hPB⟩ := ZF.exists_powerSet hZF B
  let φER : UnarySchema 7 := {
    code := closedₛ ps_er_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2)
      (.bound 1) .newest }
  let ρER : Env M 7 := (((((((⟨Fin.elim0, fun _ => B⟩ : Env M 0).push B).push R).push z).push
    b).push p₀).push S).push τ
  obtain_dep ⟨ER, hER⟩ := ZF.separation_exists_d hZF φER ρER B
  have specER r : M.mem r ER ↔ M.mem r B ∧ ps_er_d B R z b p₀ S τ r := by
    refine (hER r).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, φER, ρER, ps_er_sat_l hZF.1, Definitional.Term.eval_newest,
      Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
      Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push,
      Term.eval_bound_six_push, Term.eval_bound_seven_push]
  have hDenseER : Dense_d M B R z (fun r => M.mem r ER) p₀ := by
    intro p hp
    obtain ⟨X₀, hX₀⟩ := KP.exists_unionOfTwo hKP B PB
    obtain_dep ⟨X, hX⟩ := KP.exists_unionOfTwo hKP X₀ κ
    have hBX : M.MemberSubset B X := fun x hx => (hX x).mpr (Or.inl ((hX₀ x).mpr (Or.inl hx)))
    have hPBX : M.MemberSubset PB X := fun x hx => (hX x).mpr (Or.inl ((hX₀ x).mpr (Or.inr hx)))
    have hκX : M.MemberSubset κ X := fun x hx => (hX x).mpr (Or.inr hx)
    obtain_dep ⟨K₀, hK₀, hMaster⟩ := hPr X hBX
    obtain_dep ⟨sp, hsp⟩ := KP.exists_singleton hKP p
    have hspX : M.MemberSubset sp X := fun x hx =>
      ((hsp x).mp hx).symm ▸ hBX p hp.1
    obtain_dep ⟨z₀, _, hz₀ω⟩ := hω.1.1
    have hspc : M.CardinalLessOrEqual I sp ω := by
      let φsp : BinarySchema 1 := { code := closedₛ Formula.extensionalEq .newest (.bound 2) }
      let ρsp : Env M 1 := (⟨Fin.elim0, fun _ => z₀⟩ : Env M 0).push z₀
      have hφsp x y : φsp.denote ρsp x y ↔ y = z₀ := by
        simp only [schema_eval, φsp, Formula.satisfies_extensionalEq_iff_eq hZF.1,
          Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_two_push,
          Term.eval_bound_one_push, ρsp]
      obtain_dep ⟨Fsp, hFsp, _⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φsp ρsp
        (fun x _ => ⟨z₀, (hφsp x z₀).mpr rfl⟩)
        (fun _ _ y₁ y₂ hy₁ hy₂ => ((hφsp _ y₁).mp hy₁).trans ((hφsp _ y₂).mp hy₂).symm)
        (fun _ _ _ hy => ((hφsp _ _).mp hy).symm ▸ hz₀ω)
      exact ⟨Fsp, hFsp, fun x₁ x₂ _ hx₁ hx₂ =>
        ((hsp x₁).mp (hFsp.input_mem_of_pairMember hx₁)).trans
          ((hsp x₂).mp (hFsp.input_mem_of_pairMember hx₂)).symm⟩
    obtain_dep ⟨K₁, hK₁, specK₁⟩ := cc_club_above_l I hZF hω hK₀ hspX hspc
    have hK₁sub : M.MemberSubset K₁ K₀ := fun N hN => ((specK₁ N).mp hN).1
    have hspK₁ : ∀ N, M.mem N K₁ → M.MemberSubset sp N := fun N hN => ((specK₁ N).mp hN).2
    let ρ₁ : Env M 7 := (((((((⟨Fin.elim0, fun _ => B⟩ : Env M 0).push B).push R).push z).push
      b).push p₀).push κ).push τ
    let φ₁ : UnarySchema 9 := {
      code := closedₛ ps_dense_def_m (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4)
        (.bound 3) (.bound 2) .newest }
    have hφ₁ a b' D' : φ₁.denote ((ρ₁.push a).push b') D' ↔
        ps_dense_def_d B R z b p₀ κ τ a D' := by
      simp only [schema_eval, φ₁, ρ₁, ps_dense_def_sat_l hZF.1, Definitional.Term.eval_newest,
        Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
        Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push,
        Term.eval_bound_six_push, Term.eval_bound_seven_push, eval_bound_eight_push,
        eval_bound_nine_push]
    obtain_dep ⟨K₂, hK₂, hK₂cl⟩ := ZFC.bw_club_l I hZFC hω hK₁ φ₁ ρ₁
    let φ₂ : UnarySchema 9 := {
      code := closedₛ ps_wit_m (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 4) (.bound 3)
        (.bound 2) (.bound 1) .newest }
    have hφ₂ a b' η' : φ₂.denote ((ρ₁.push a).push b') η' ↔
        ps_wit_d B R z b κ τ a b' η' := by
      simp only [schema_eval, φ₂, ρ₁, ps_wit_sat_l hZF.1, Definitional.Term.eval_newest,
        Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
        Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push,
        Term.eval_bound_six_push, Term.eval_bound_seven_push, eval_bound_eight_push,
        eval_bound_nine_push]
    obtain_dep ⟨K₃, hK₃, hK₃cl⟩ := ZFC.bw_club_l I hZFC hω hK₂ φ₂ ρ₁
    obtain_dep ⟨F, C₀, hFκK, hC₀, hC₀lim, htrace⟩ := cc_trace_club_l I hZFC hω hκ hκX hK₃
    obtain_dep ⟨δ, hδS, hδC₀⟩ := hS.2 C₀ hC₀
    have hδκ := hS.1 δ hδS
    have hδLim := hC₀lim δ hδC₀
    obtain_dep ⟨N, hNK₃, hδN⟩ := hFκK.2.2 δ hδκ
    have hNK₂ := (hK₃cl N hNK₃).1
    have hNK₁ := (hK₂cl N hNK₂).1
    have hNK₀ := hK₁sub N hNK₁
    have hpN : M.mem p N := hspK₁ N hNK₁ p ((hsp p).mpr rfl)
    obtain_dep ⟨q, hqp, hqmstr⟩ := hMaster N hNK₀ p hpN hp.1 hp.2.1
    have hqp₀ : Below_d M B R z q p₀ := below_trans_l O hp₀B hqp hp
    have hcov : ps_cover_d B R z b p₀ κ τ N δ := by
      intro ξ hξδ
      have hξκ := hκ.1.transitive δ hδκ ξ hξδ
      have hξN : M.mem ξ N := (htrace δ N hδC₀ hδN ξ hξκ).mpr hξδ
      let ρD : Env M 7 := (((((((⟨Fin.elim0, fun _ => B⟩ : Env M 0).push B).push R).push z).push
        b).push p₀).push κ).push τ
      let φD : UnarySchema 8 := {
        code := closedₛ ps_dense_elem_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3)
          (.bound 2) (.bound 1) .newest }
      obtain ⟨Dξ, hDξ⟩ := ZF.separation_exists_d hZF φD (ρD.push ξ) B
      have specDξ s : M.mem s Dξ ↔ M.mem s B ∧ ps_dense_elem_d B R z b p₀ κ τ ξ s := by
        refine (hDξ s).trans (and_congr_right fun _ => ?_)
        simp only [schema_read, φD, ρD, ps_dense_elem_sat_l hZF.1,
          Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
          Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push,
          Term.eval_bound_five_push, Term.eval_bound_six_push, Term.eval_bound_seven_push,
          eval_bound_eight_push]
      have hDξPB : M.mem Dξ PB := (hPB Dξ).mpr (fun s hs => ((specDξ s).mp hs).1)
      have hDξdef : ps_dense_def_d B R z b p₀ κ τ ξ Dξ := fun s =>
        (specDξ s).trans ⟨And.right, fun h => ⟨h.1, h⟩⟩
      obtain_dep ⟨D, hDN, hDφ⟩ := (hK₂cl N hNK₂).2 ξ ξ hξN hξN
        ⟨Dξ, hPBX Dξ hDξPB, (hφ₁ ξ ξ Dξ).mpr hDξdef⟩
      have hDdef := (hφ₁ ξ ξ D).mp hDφ
      have hDenseD : Dense_set_d M B R z D := by
        refine ⟨fun s hs => ⟨((hDdef s).mp hs).1, ((hDdef s).mp hs).2.1⟩, fun r hrB hrz => ?_⟩
        obtain_dep ⟨s, hsr, hs⟩ := hdenseElem ξ hξκ r hrB hrz
        exact ⟨s, hsr, (hDdef s).mpr hs⟩
      refine ⟨D, hDN, hDenseD, fun s hsD hsN => ?_⟩
      rcases ((hDdef s).mp hsD).2.2 with hncmp | ⟨hsp₀, η, hηκ, hξη, hcη, hfη⟩
      · exact Or.inl hncmp
      · obtain_dep ⟨η', hη'N, hwit'⟩ := (hK₃cl N hNK₃).2 s ξ hsN hξN
          ⟨η, hκX η hηκ, (hφ₂ s ξ η).mpr ⟨hηκ, hξη, hcη, hfη⟩⟩
        exact Or.inr ⟨hsp₀, η', hη'N, (hφ₂ s ξ η').mp hwit'⟩
    obtain_dep ⟨cδ, hcδ, hcδN, _⟩ := zf_check_l M hZF hbB δ
    have hqf : Mem_force_d M B R z q cδ τ := by
      let ρq : Env M 12 := (((((((((((((⟨Fin.elim0, fun _ => B⟩ : Env M 0).push B).push R).push
        z).push b).push p₀).push κ).push cκ).push δ).push cδ).push τ).push q).push N)
      let φt : Formula 1 2 := .mem (.bound 1) .newest
      let αq : Formula 1 12 := ps_alpha_valid_m (.bound 11) (.bound 10) (.bound 9) (.bound 8)
        (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) (.bound 0)
      let eqt : Fin 2 → Term 12 := Fin.cases (.bound 2) (fun _ => .bound 3)
      have hφtClosed : φt.FreeClosed := by simp only [φt, Definitional.Formula.FreeClosed]; exact ⟨rfl, rfl⟩
      have hαqClosed : αq.FreeClosed :=
        ps_alpha_valid_m_freeClosed _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have heqt : ∀ i, (eqt i).freeSupport = [] := Fin.cases rfl (fun _ => rfl)
      have hRaw : Formula.satisfies ρq αq := by
        refine (ps_alpha_valid_sat_l hZF.1 ρq (.bound 11) (.bound 10) (.bound 9) (.bound 8)
          (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1)
          (.bound 0)).mpr ?_
        refine_pack ⟨hbB, hp₀bB, hqp₀, hcκ, hcδ, hτN, ?_, hδκ, hδLim, fun ξ hξN hξκ =>
          (htrace δ N hδC₀ hδN ξ hξκ).mp hξN, hcov, hqmstr⟩
        exact (forces_env_l hZF.1 (oc_club_m (d := 2) (.bound 1) .newest)
          (by simp -implicitDefEqProofs) ρc _
          (fun i => by rcases i with ⟨_ | _ | _, hi⟩; rfl; rfl; omega) p₀).mp hp₀f
      have hValid : ∀ N' : SetTheory.Structure.{u}, ∀ hN' : N'.Models ZF, ∀ η : Env N' 12,
          Cond_order_d N' ((Term.bound 11).eval η) ((Term.bound 10).eval η) ((Term.bound 9).eval η) →
          (∀ i, Name_d N' ((Term.bound 11).eval η) ((eqt i).eval η)) →
          N'.mem ((Term.bound 1).eval η) ((Term.bound 11).eval η) →
          (Term.bound 1).eval η ≠ (Term.bound 9).eval η →
          Formula.satisfies η αq →
          ∀ U', Generic_d N' ((Term.bound 11).eval η) ((Term.bound 10).eval η) ((Term.bound 9).eval η) U' →
          U' ((Term.bound 1).eval η) →
          ∀ ξ : Env (extension_l N' hN' ((Term.bound 11).eval η) ((Term.bound 10).eval η)
            ((Term.bound 9).eval η) U') 2,
          (∀ i, Qval_d N' ((Term.bound 11).eval η) ((Term.bound 10).eval η) ((Term.bound 9).eval η)
            U' ((eqt i).eval η) (ξ.bound i)) →
          Formula.satisfies ξ φt := by
        intro N' hN' η L hnames hqB' hqz' hraw' U' hU' hqU' ξ hξ
        obtain_dep ⟨hbB', hp₀b', hqp₀', hcκ', hcδ', hτ', hp₀f', hδκ', hδLim', hNsub', hcov', hqmstr'⟩ :=
          (ps_alpha_valid_sat_l hN'.1 η (.bound 11) (.bound 10) (.bound 9) (.bound 8)
            (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1)
            (.bound 0)).mp hraw'
        have hp₀U' : U' (η.bound 7) := hU'.upward (η.bound 1) (η.bound 7) hqU' hp₀b'.1 hqp₀'.2.2
        have hbU' : U' (η.bound 8) := hU'.upward (η.bound 7) (η.bound 8) hp₀U' hbB' hp₀b'.2.2
        obtain_dep ⟨e', hv', he', hi'⟩ := check_map_l L hN' hU' hbU'
        obtain_dep ⟨D', hD'⟩ := name_value_l (R := η.bound 10) (z := η.bound 9) (U := U') hτ'
        let σc' : Env N' 2 := (⟨Fin.elim0, fun _ => η.bound 5⟩ : Env N' 0).push (η.bound 5) |>.push (η.bound 2)
        have hσc' : Forces_d N' (η.bound 11) (η.bound 10) (η.bound 9) (oc_club_m (d := 2) (.bound 1) .newest)
            σc' (η.bound 7) :=
          (forces_env_l hN'.1 (oc_club_m (d := 2) (.bound 1) .newest)
            (by simp -implicitDefEqProofs) _ σc'
            (fun i => by rcases i with ⟨_ | _ | _, hi⟩; rfl; rfl; omega) (η.bound 7)).mp hp₀f'
        let E' := extension_l N' hN' (η.bound 11) (η.bound 10) (η.bound 9) U'
        let ηc' : Env E' 2 := (⟨Fin.elim0, fun _ => e' (η.bound 6)⟩ : Env E' 0).push
          (e' (η.bound 6)) |>.push D'
        have hDc' : Oc_club_d (e' (η.bound 6)) D' :=
          (oc_club_sat_l ηc' (.bound 1) .newest).mp
            ((forcing_truth_l L hN' hU' (oc_club_m (.bound 1) .newest)
              (by simp -implicitDefEqProofs) σc' ηc' (fun v => by
                cases v with
                | free _ => exact hv' (η.bound 6) (η.bound 5) hcκ'
                | bound i =>
                  rcases i with ⟨_ | _ | _, hi⟩
                  · exact hD'
                  · exact hv' (η.bound 6) (η.bound 5) hcκ'
                  · omega)).mp
              ⟨η.bound 7, hp₀U', hσc'⟩)
        have he'δκ : E'.mem (e' (η.bound 4)) (e' (η.bound 6)) :=
          (he' (η.bound 6) (e' (η.bound 4))).mpr ⟨η.bound 4, hδκ', rfl⟩
        have he'δLim : E'.IsLimitOrdinal (e' (η.bound 4)) := by
          refine ⟨image_ordinal_l e' hi' he' hN'.1 (internal_foundation_l L hN' hU') hδLim'.1, ?_, ?_⟩
          · obtain ⟨ξ₀, hξ₀⟩ := hδLim'.2.1
            exact ⟨e' ξ₀, (he' (η.bound 4) (e' ξ₀)).mpr ⟨ξ₀, hξ₀, rfl⟩⟩
          · intro y hy
            obtain ⟨β₀, hβ₀, rfl⟩ := (he' (η.bound 4) y).mp hy
            obtain_dep ⟨γ₀, hγ₀, hβγ⟩ := hδLim'.2.2 β₀ hβ₀
            exact ⟨e' γ₀, (he' (η.bound 4) (e' γ₀)).mpr ⟨γ₀, hγ₀, rfl⟩,
              (he' γ₀ (e' β₀)).mpr ⟨β₀, hβγ, rfl⟩⟩
        have hmemδ : E'.mem (e' (η.bound 4)) D' := by
          refine Oc_club_d.mem_of_limit_subset_l hDc' he'δLim he'δκ (fun y hy => ?_)
          obtain ⟨ξ', hξ'δ, rfl⟩ := (he' (η.bound 4) y).mp hy
          obtain_dep ⟨D'', hD''N, hDenseD'', hstep⟩ := hcov' ξ' hξ'δ
          let ρED : Env N' 3 := ((⟨Fin.elim0, fun _ => η.bound 10⟩ : Env N' 0).push
            (η.bound 10)).push (η.bound 0) |>.push D''
          let φED : UnarySchema 3 := { code := closedₛ ps_ed_m (.bound 3) (.bound 2) (.bound 1) .newest }
          obtain_dep ⟨ED, hED⟩ := ZF.separation_exists_d hN' φED ρED (η.bound 11)
          have specED u : N'.mem u ED ↔ N'.mem u (η.bound 11) ∧
              ps_ed_d (η.bound 10) (η.bound 0) D'' u := by
            refine (hED u).trans (and_congr_right fun _ => ?_)
            simp only [schema_read, φED, ρED, ps_ed_sat_l hN'.1, Definitional.Term.eval_newest,
              Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
              Term.eval_bound_three_push]
          have hDenseED : Dense_d N' (η.bound 11) (η.bound 10) (η.bound 9)
              (fun u => N'.mem u ED) (η.bound 1) := by
            intro r hr
            obtain_dep ⟨s, hsD, hsN, u, hur, hus⟩ := hqmstr'.2.2 D'' hD''N hDenseD'' r hr
            exact ⟨u, hur, (specED u).mpr ⟨hur.1, s, hsD, hsN, hus⟩⟩
          obtain_dep ⟨u, huU', huED⟩ := hU'.meets (η.bound 1) hqU' ED hDenseED
          obtain_dep ⟨s, hsD, hsN, hus⟩ := ((specED u).mp huED).2
          have hsB' := (hDenseD''.1 s hsD).1
          have hsU' : U' s := hU'.upward u s huU' hsB' hus
          obtain_dep ⟨t, htU', hts, htp₀⟩ := hU'.directed s (η.bound 7) hsU' hp₀U'
          have htB' := (hU'.proper t htU').1
          have htz' := (hU'.proper t htU').2
          rcases hstep s hsD hsN with hncmp | ⟨_, η₀, hη₀N, hη₀κ, hξη₀, cη₀, hcη₀, hfη₀⟩
          · exact False.elim (hncmp ⟨t, ⟨htB', htz', hts⟩, htp₀⟩)
          · have hη₀δ : N'.mem η₀ (η.bound 4) := hNsub' η₀ hη₀N hη₀κ
            have he'η₀D' : E'.mem (e' η₀) D' :=
              (qval_mem_forcing_l L hN' hU' (hv' η₀ cη₀ hcη₀) hD').mp ⟨s, hsU', hfη₀⟩
            exact ⟨e' η₀, (he' (η.bound 4) (e' η₀)).mpr ⟨η₀, hη₀δ, rfl⟩,
              (he' η₀ (e' ξ')).mpr ⟨ξ', hξη₀, rfl⟩, he'η₀D'⟩
        have heq0 : ξ.bound 0 = D' := qval_unique_l (hξ 0) hD'
        have heq1 : ξ.bound 1 = e' (η.bound 4) :=
          qval_unique_l (hξ 1) (hv' (η.bound 4) (η.bound 3) hcδ')
        rw [Formula.satisfies_mem_iff]
        change (extension_l N' hN' ((Term.bound 11).eval η) ((Term.bound 10).eval η)
          ((Term.bound 9).eval η) U').mem (ξ.bound 1) (ξ.bound 0)
        dsimp only [E'] at hmemδ heq0 heq1
        rw [heq0, heq1]
        exact hmemδ
      have hFrc : Forces_d M B R z φt ⟨fun i => (eqt i).eval ρq, ρq.free⟩ q :=
        forces_of_generics_l φt hφtClosed αq hαqClosed eqt (.bound 11) (.bound 10) (.bound 9)
          (.bound 1) heqt rfl rfl rfl rfl hValid hZF ρq O
          (Fin.cases hτN (fun _ => hcδN)) hqp₀.1 hqp₀.2.1 hRaw
      exact (code_mem_l M hZF.1 B R z (.bound 1) .newest
        (⟨fun i => (eqt i).eval ρq, ρq.free⟩ : Env M 2) q).mp hFrc
    exact ⟨q, hqp, (specER q).mpr ⟨hqp.1, hqp₀, δ, hδS, cδ, hcδ, hqf⟩⟩
  obtain_dep ⟨r, hrU, hrER⟩ := hU.meets p₀ hp₀U ER hDenseER
  obtain_dep ⟨_, _, δ, hδS, cδ, hcδ, hqf⟩ := (specER r).mp hrER
  exact ⟨e δ, (he S (e δ)).mpr ⟨δ, hδS, rfl⟩,
    (qval_mem_forcing_l O hZF hU (hv δ cδ hcδ) hτval).mp ⟨r, hrU, hqf⟩⟩

/-- proper 强迫精确保持非平稳理想的地面迹：e(A) ∈ NS(e(ω₁)) ↔ A ∈ NS(ω₁)。 -/
theorem proper_ns_trace_l {M : SetTheory.Structure.{u}} {B R z : M.Domain}
    (O : Cond_order_d M B R z) (hZFC : M.Models ZFC) {U : M.Domain → Prop}
    (hU : Generic_d M B R z U) {ω κ b J_M : M.Domain} (hω : M.IsOmega ω)
    (hκ : M.IsHartogsNumber (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ ω)
    (hPr : Proper_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω B R z)
    (hb : U b)
    (e : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B R z U).Domain)
    (hi : Function.Injective e)
    (he : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y)
    (hv : ∀ a s, Check_d M b a s → Qval_d M B R z U s (e a))
    {J_E : (extension_l M (ZFC.models_zf_l hZFC) B R z U).Domain}
    (hJM : Ns_ideal_d κ J_M) (hJE : Ns_ideal_d (e κ) J_E)
    {A : M.Domain} (hA : M.MemberSubset A κ) :
    (extension_l M (ZFC.models_zf_l hZFC) B R z U).mem (e A) J_E ↔ M.mem A J_M := by
  let hZF := ZFC.models_zf_l hZFC
  let E := extension_l M hZF B R z U
  have hAE : E.MemberSubset (e A) (e κ) := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (he A y).mp hy
    exact (he κ (e x)).mpr ⟨x, hA x hx, rfl⟩
  have hst := proper_stationary_l O hZFC hU hω hκ hPr hb e hi he hv A
  constructor
  · intro hAJE
    apply Classical.byContradiction
    intro hn
    exact ((ns_pos_iff_stationary_l hJE (e A)).mpr
      (hst.mpr ((ns_pos_iff_stationary_l hJM A).mp ⟨hA, hn⟩))).2 hAJE
  · intro hAJM
    apply Classical.byContradiction
    intro hn
    exact ((ns_pos_iff_stationary_l hJM A).mpr
      (hst.mp ((ns_pos_iff_stationary_l hJE (e A)).mp ⟨hAE, hn⟩))).2 hAJM

/-- 可数闭强迫在 ω₁ = h(ω) 上精确保持与反射平稳性。 -/
theorem closed_stationary_l {M : SetTheory.Structure.{u}} {B R z : M.Domain}
    (O : Cond_order_d M B R z) (hZFC : M.Models ZFC) {U : M.Domain → Prop}
    (hU : Generic_d M B R z U) {ω κ b : M.Domain} (hω : M.IsOmega ω)
    (hκ : M.IsHartogsNumber (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ ω)
    (hc : Closed_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) B R z ω)
    (hb : U b)
    (e : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B R z U).Domain)
    (hi : Function.Injective e)
    (he : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y)
    (hv : ∀ a s, Check_d M b a s → Qval_d M B R z U s (e a)) (S : M.Domain) :
    Oc_stationary_d (e κ) (e S) ↔ Oc_stationary_d κ S :=
  proper_stationary_l O hZFC hU hω hκ
    (closed_proper_l ⟨O.refl, O.trans⟩ hZFC hω hc) hb e hi he hv S

end Proper

end YesMetaZFC.SetTheory.Ideal
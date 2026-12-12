import YesMetaZFC.Model.SetTheory.Internal.BoundedProgramAbsoluteness
import YesMetaZFC.Model.SetTheory.Internal.BoundedProgramBuild

/-! # 带谓词的内部 Σ₁ 公式码

在有界矩阵前追加内部有限个无界存在量词。仍用原程序求值，沿真实谓词迹
扩大传递载体时，把存在见证及其更新赋值一并搬运。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Ss1_roots_d / ss1_roots_m (F n T U) in M using I :=
  ⟪Sb_roots_d(F, n, T) ∧ U ⊆ n ∧ ∀ r ∈ U, r ∈ T ∨ (∃ i, ∃ q ∈ U, Sb_at_d[3] (F, r, i, q))⟫

set_predicate Ss1_formula_d / ss1_formula_m (ω a n F r) in M using I :=
  ⟪Sformula_d(ω, a, n, F, r) ∧ ∃ T U, Ss1_roots_d(F, n, T, U) ∧ r ∈ U⟫

theorem Sb_formula_d.sigma1_l {ω a n F r} (h : Sb_formula_d I ω a n F r) : Ss1_formula_d I ω a n F r := by
  obtain_dep ⟨T, hT, hr⟩ := h.2
  exact ⟨h.1, T, T, ⟨hT, hT.1, fun _ h => .inl h⟩, hr⟩

/-- 追加一个无界存在量词，保留原有界矩阵和原前缀。 -/
theorem ss1_ex_build_l (Z : M.Models ZF) {ω n F T U i q} (hw : M.IsOmega ω)
    (hF : Sfm_d I ω n F) (h : Ss1_roots_d I F n T U) (hi : M.mem i ω) (hq : M.mem q U) :
    ∃ m G V, Sbuild_d I ω n F m G n ∧ Ss1_roots_d I G m T V ∧ M.mem n V ∧ Sb_at_d I 3 G n i q := by
  obtain_dep ⟨m, G, g, e⟩ := sb_at_append_l I Z hw hF 3 (by decide) ⟨hi, h.2.1 q hq⟩
  obtain_dep ⟨V, hv⟩ := KP.exists_insert (ZF.modelsKP Z) U n
  have sub x (hx : M.mem x U) := (hv x).mpr (.inl hx)
  refine ⟨m, G, V, g, ⟨h.1.extend_l I g, fun x hx => ((hv x).mp hx).elim
    (fun hx => g.span x (h.2.1 x hx)) (fun e => e.symm ▸ g.root), ?_⟩, (hv n).mpr (.inr rfl), e⟩
  intro x hx
  rcases (hv x).mp hx with hx | rfl
  · rcases h.2.2 x hx with hx | ⟨i, q, hq, c, hc, op⟩
    · exact .inl hx
    · exact .inr ⟨i, q, sub q hq, c, ((g.cut.2 x c).mp hc).2, op⟩
  · exact .inr ⟨i, q, sub q hq, e⟩

/-- 绑定见证变量后，查询的外部更新值任意，原查询有见证当且仅当新查询为真。 -/
theorem ss1_witness_close_l (Z : M.Models ZF) {ω a n F r i} (hw : M.IsOmega ω)
    (ha : Ss1_formula_d I ω a n F r) (hi : M.mem i ω) :
    ∃ a' m G q, Ss1_formula_d I ω a' m G q ∧
      ∀ {c C A R u b s e}, Spred_d I c C A R → M.mem u C → M.mem b ω →
        M.IsSetFunctionFromTo I s b C → M.mem e C →
        (Ssk_wit_d I ω c C u a' i s e ↔ ∃ x, M.mem x C ∧ Ssk_wit_d I ω c C u a i s x) := by
  obtain_dep ⟨T, U, tu, rU⟩ := ha.2
  obtain_dep ⟨m, G, V, build, roots, nV, h⟩ := ss1_ex_build_l I Z hw ha.1.2.1 tu hi rU
  obtain_dep ⟨a', code⟩ := I.total G n
  have form : Sformula_d I ω a' m G n := ⟨code, build.program, build.root⟩
  refine ⟨a', m, G, n, ⟨form, T, V, roots, nV⟩, fun {c C A R u b s e} hs hu bw fn em => ?_⟩
  obtain_dep ⟨f, fill, ff⟩ := senv_fill_exists_l I Z fn hu (ω := ω)
  obtain_dep ⟨g, upd, gg⟩ := senv_update_exists_l I Z ff hi em
  obtain_dep ⟨E, hE⟩ := ZF.exists_functionSpace Z I ω C
  obtain_dep ⟨J, hJ⟩ := seval_exists_l I Z C R E G build.program.2.1.1
  obtain ⟨p, hp, op⟩ := h
  have read {x v} (uv : Senv_update_d I g i x v) :
      Ssat_d I C R E G m r v ↔ Ssk_wit_d I ω c C u a i s x := by
    have reset : Senv_update_d I f i x v := ⟨uv.1, fun j y => (uv.2 j y).trans
      (or_congr Iff.rfl (and_congr_right fun ne => (upd.2 j y).trans
        ⟨fun h => h.elim (fun e => (ne e.1).elim) And.right, fun h => .inr ⟨ne, h⟩⟩))⟩
    exact (build.sat_l I Z ha.1.2.1 ha.1.2.2 C R E v).symm.trans
      ((satisfies_decode_l I Z.1 hs.1 ha.1 hE).symm.trans
        (ssk_wit_decode_l I Z.1 bw fn fill reset).symm)
  rw [ssk_wit_decode_l I Z.1 bw fn fill upd, satisfies_decode_l I Z.1 hs.1 form hE,
    ssat_exists_l I Z build.program hJ hp op ((hE g).mpr gg)]
  constructor
  · rintro ⟨x, v, xC, uv, h⟩
    exact ⟨x, xC, (read uv).mp h⟩
  · rintro ⟨x, xC, hx⟩
    obtain_dep ⟨v, uv, _⟩ := senv_update_exists_l I Z gg hi xC
    exact ⟨x, v, xC, uv, (read uv).mpr hx⟩

private set_predicate Ss1_up_d / ss1_up_m (X R E Y S D F n U r) in M using I :=
  ⟪r ∈ U → ∀ f ∈ E, Ssat_d(X, R, E, F, n, r, f) → Ssat_d(Y, S, D, F, n, r, f)⟫

theorem ss1_upward_l (Z : M.Models ZF) {ω c X A R d Y B S E D n F T U r f : M.Domain}
    (hF : Sfm_d I ω n F) (h : Ss1_roots_d I F n T U) (hr : M.mem r U)
    (hX : Spred_d I c X A R) (hY : Spred_d I d Y B S)
    (tr : M.TransitiveSet X) (sub : M.MemberSubset X Y)
    (cut : ∀ x, M.mem x X → (M.mem x A ↔ M.mem x B))
    (hE : M.IsFunctionSpace I E ω X) (hD : M.IsFunctionSpace I D ω Y) (hf : M.mem f E) :
    Ssat_d I X R E F n r f → Ssat_d I Y S D F n r f := by
  let K := ZF.modelsKP Z
  obtain_dep ⟨H, hH⟩ := seval_exists_l I Z X R E F hF.2.1.1
  obtain_dep ⟨J, hJ⟩ := seval_exists_l I Z Y S D F hF.2.1.1
  let ρ : Env M 9 := ⟨fun i => [U, n, F, D, S, Y, E, R, X].get i, fun _ => X⟩
  let φ : UnarySchema 9 := {
    code := closedₛ ss1_up_m (𝒞 := 𝒞) (.bound 9) (.bound 8) (.bound 7)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat s : φ.denote ρ s ↔ Ss1_up_d I X R E Y S D F n U s := by
    simp only [φ, schema_read, ss1_up_sat_l I Z.1]; rfl
  apply (sat r).mp (sfm_induction_l I Z hF φ ρ ?_ (h.2.1 r hr)) hr f hf
  intro s _ ih
  apply (sat s).mpr
  intro hs u hu
  rcases h.2.2 s hs with ht | ⟨i, q, hq, e⟩
  · exact (sb_absolute_l I Z hF h.1 ht hX hY tr sub cut hE hD hu).mp
  · have fu := (hE u).mp hu
    have du := (hD u).mpr (fu.mono_target_l I sub)
    obtain_dep ⟨hi, hq'⟩ := e.refs_l I K hF
    obtain_dep ⟨a, ha, op⟩ := e
    rw [ssat_exists_l I Z hF hH ha op hu, ssat_exists_l I Z hF hJ ha op du]
    rintro ⟨x, g, hx, hg, hxg⟩
    exact ⟨x, g, sub x hx, hg, (sat q).mp (ih q hq') hq g ((hE g).mpr (hg.function_l I fu hi hx)) hxg⟩

theorem Ss1_formula_d.upward_l (Z : M.Models ZF) {ω a n F r c X A R d Y B S f : M.Domain}
    (h : Ss1_formula_d I ω a n F r) (hX : Spred_d I c X A R) (hY : Spred_d I d Y B S)
    (tr : M.TransitiveSet X) (sub : M.MemberSubset X Y)
    (cut : ∀ x, M.mem x X → (M.mem x A ↔ M.mem x B)) (hf : M.IsSetFunctionFromTo I f ω X) :
    Satisfies_d I ω c a f → Satisfies_d I ω d a f := by
  obtain_dep ⟨E, hE⟩ := ZF.exists_functionSpace Z I ω X
  obtain_dep ⟨D, hD⟩ := ZF.exists_functionSpace Z I ω Y
  obtain_dep ⟨T, U, hTU, hr⟩ := h.2
  rw [satisfies_decode_l I Z.1 hX.1 h.1 hE, satisfies_decode_l I Z.1 hY.1 h.1 hD]
  balance [ss1_upward_l, ((hE f).mpr hf), h.1.2.1]

end YesMetaZFC.SetTheory.Internal

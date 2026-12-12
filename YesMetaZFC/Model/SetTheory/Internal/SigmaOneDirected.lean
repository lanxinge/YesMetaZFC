import YesMetaZFC.Model.SetTheory.Internal.SigmaOneProgram

/-! # 内部 Σ₁ 真值在有向并中的回读

同一套内部公式码可以在并中读真值，也可以在某个实际成员中读真值。
归纳每个存在行时，把原参数和新见证一起放进更大的成员。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Ss1_reflect_d / ss1_reflect_m (ω A Y R E D F n U r) in M using I :=
  ⟪r ∈ U → ∀ W ∈ D, ∀ f, Formula.satisfies_isFunctionFromTo_iff(f, ω, W) → Ssat_d(Y, R, E, F, n, r, f) →
    ∃ X ∈ D, W ⊆ X ∧ ∃ d B S P, Spred_d(d, X, B, S) ∧ (∀ x ∈ X, x ∈ B ↔ x ∈ A) ∧
      st_space(P, ω, X) ∧ Ssat_d(X, S, P, F, n, r, f)⟫

theorem ss1_reflect_l (Z : M.Models ZF) {ω c A Y R E D n F T U r W f : M.Domain}
    (hF : Sfm_d I ω n F) (h : Ss1_roots_d I F n T U) (hr : M.mem r U)
    (hY : Spred_d I c Y A R) (hE : M.IsFunctionSpace I E ω Y) (hy : M.IsUnionOf Y D)
    (tr : ∀ X, M.mem X D → M.TransitiveSet X)
    (dir : ∀ X V, M.mem X D → M.mem V D → ∃ B, M.mem B D ∧ M.MemberSubset X B ∧ M.MemberSubset V B)
    (hw : M.mem W D) (hf : M.IsSetFunctionFromTo I f ω W) (p : Ssat_d I Y R E F n r f) :
    ∃ X, M.mem X D ∧ M.MemberSubset W X ∧ ∃ d B S P,
      Spred_d I d X B S ∧ (∀ x, M.mem x X → (M.mem x B ↔ M.mem x A)) ∧
      M.IsFunctionSpace I P ω X ∧ Ssat_d I X S P F n r f := by
  let K := ZF.modelsKP Z
  obtain_dep ⟨H, hH⟩ := seval_exists_l I Z Y R E F hF.2.1.1
  let ρ : Env M 9 := ⟨fun i => [U, n, F, D, E, R, Y, A, ω].get i, fun _ => Y⟩
  let φ : UnarySchema 9 := {
    code := closedₛ ss1_reflect_m (𝒞 := 𝒞) (.bound 9) (.bound 8) (.bound 7)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat s : φ.denote ρ s ↔ Ss1_reflect_d I ω A Y R E D F n U s := by
    simp only [φ, schema_read, ss1_reflect_sat_l I Z.1]; rfl
  have sub X (hx : M.mem X D) : M.MemberSubset X Y := fun z hz => (hy z).mpr ⟨X, hx, hz⟩
  apply (sat r).mp (sfm_induction_l I Z hF φ ρ ?_ (h.2.1 r hr)) hr W hw f hf p
  intro s _ ih
  apply (sat s).mpr
  intro hs X hx u fu p
  have eu := (hE u).mpr (fu.mono_target_l I (sub X hx))
  rcases h.2.2 s hs with ht | ⟨i, q, hq, e⟩
  · obtain_dep ⟨v, hv, _⟩ := fu.2.2 n hF.1
    obtain_dep ⟨A', hA'⟩ := KP.intersection_exists_d K X A
    obtain_dep ⟨d, S, hd⟩ := spred_exists_l I Z ⟨v, hv⟩ (fun z hz => ((hA' z).mp hz).1)
    obtain_dep ⟨P, hP⟩ := ZF.exists_functionSpace Z I ω X
    have cut z hz := (hA' z).trans (and_iff_right hz)
    exact ⟨X, hx, fun _ h => h, d, A', S, P, hd, cut, hP,
      (sb_absolute_l I Z hF h.1 ht hd hY (tr X hx) (sub X hx) cut hP hE ((hP u).mpr fu)).mpr p⟩
  · obtain_dep ⟨hi, lt⟩ := e.refs_l I K hF
    obtain_dep ⟨a, ha, op⟩ := e
    obtain_dep ⟨x, g, xy, hg, gq⟩ := (ssat_exists_l I Z hF hH ha op eu).mp p
    obtain_dep ⟨V, hv, xv⟩ := (hy x).mp xy
    obtain_dep ⟨B, hb, xb, vb⟩ := dir X V hx hv
    have gb := hg.function_l I (fu.mono_target_l I xb) hi (vb x xv)
    obtain_dep ⟨C, hc, bc, d, A', S, P, hd, cut, hP, gq'⟩ := (sat q).mp (ih q lt) hq B hb g gb gq
    have xc z hz := bc z (xb z hz)
    obtain_dep ⟨J, hJ⟩ := seval_exists_l I Z C S P F hF.2.1.1
    exact ⟨C, hc, xc, d, A', S, P, hd, cut, hP,
      (ssat_exists_l I Z hF hJ ha op ((hP u).mpr (fu.mono_target_l I xc))).mpr ⟨x, g, bc x (vb x xv), hg, gq'⟩⟩

/-- 以原公式码和原赋值图回读，不把并中的真值表当作阶段内对象。 -/
theorem Ss1_formula_d.reflect_l (Z : M.Models ZF) {ω a n F r c Y A R D W f : M.Domain}
    (h : Ss1_formula_d I ω a n F r) (hY : Spred_d I c Y A R) (hy : M.IsUnionOf Y D)
    (tr : ∀ X, M.mem X D → M.TransitiveSet X)
    (dir : ∀ X V, M.mem X D → M.mem V D → ∃ B, M.mem B D ∧ M.MemberSubset X B ∧ M.MemberSubset V B)
    (hw : M.mem W D) (hf : M.IsSetFunctionFromTo I f ω W) (p : Satisfies_d I ω c a f) :
    ∃ X, M.mem X D ∧ M.MemberSubset W X ∧ ∃ d B S,
      Spred_d I d X B S ∧ (∀ x, M.mem x X → (M.mem x B ↔ M.mem x A)) ∧ Satisfies_d I ω d a f := by
  obtain_dep ⟨T, U, hTU, hr⟩ := h.2
  obtain_dep ⟨E, hE⟩ := ZF.exists_functionSpace Z I ω Y
  obtain_dep ⟨X, hx, wx, d, B, S, P, hd, cut, hP, q⟩ := ss1_reflect_l I Z h.1.2.1 hTU hr hY hE hy tr dir hw hf
    ((satisfies_decode_l I Z.1 hY.1 h.1 hE).mp p)
  exact ⟨X, hx, wx, d, B, S, hd, cut, (satisfies_decode_l I Z.1 hd.1 h.1 hP).mpr q⟩

end YesMetaZFC.SetTheory.Internal

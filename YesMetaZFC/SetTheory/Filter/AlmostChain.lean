import YesMetaZFC.SetTheory.Combinatorics.FiniteError
import YesMetaZFC.Model.SetTheory.Multiverse.UltrafilterExtension

/-! # 自然数集上模有限下降链的滤子 -/

namespace YesMetaZFC.SetTheory.FilterZF
open Definitional.Project Combinatorics

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Fi_chain_base_d / fi_chain_base_m (ω S B) in M using I :=
  ⟪∃ A, (Formula.satisfies_extensionalEq_iff_eq(A, ω) ∨ A ∈ S) ∧ Fe_subset_d(ω, A, B)⟫

/-- 模有限下降链生成含有所有余有限集的真自由滤子，允许空链。 -/
theorem fi_almost_chain_filter_l (h : M.Models ZF) {ω S} (hw : M.IsOmega ω)
    (sets : ∀ A, M.mem A S → M.MemberSubset A ω ∧ ¬ Finite_d I ω A)
    (chain : ∀ A, M.mem A S → ∀ B, M.mem B S → Fe_subset_d I ω A B ∨ Fe_subset_d I ω B A) :
    ∃ p, IsFilter_d ω p ∧ Proper_d p ∧ M.MemberSubset S p ∧
      (∀ E, M.mem E p → ¬ Finite_d I ω E) ∧
      ∀ E, M.MemberSubset E ω → Fe_subset_d I ω ω E → M.mem E p := by
  let K := ZF.modelsKP h
  obtain ⟨P, hP⟩ := ZF.exists_powerSet h ω
  obtain ⟨O, emp⟩ := KP.exists_empty K
  let φ : UnarySchema 2 := {code := closedₛ (fi_chain_base_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push S
  have sat E : φ.denote ρ E ↔ Fi_chain_base_d I ω S E := readₛ fi_chain_base_sat_l I h.1 ..
  obtain ⟨p, pp⟩ := ZF.separation_exists_d h φ ρ P
  have read E : M.mem E p ↔ M.MemberSubset E ω ∧ Fi_chain_base_d I ω S E :=
    (pp E).trans (and_congr (hP E) (sat E))
  have mono {A B} (ab : M.MemberSubset A B) : Fe_subset_d I ω A B :=
    ⟨O, ZF.finite_empty_l I h hw emp, fun x hx => Or.inl (ab x hx)⟩
  have base A (ha : A = ω ∨ M.mem A S) : M.MemberSubset A ω ∧ ¬ Finite_d I ω A :=
    ha.elim (fun e => e.symm ▸ ⟨fun _ => id, fun ⟨n, nw, f, ff⟩ => ZF.omega_not_le_finite_l I h hw n nw ⟨f, ff⟩⟩) (sets A)
  have free E (ep : M.mem E p) (ef : Finite_d I ω E) : False := by
    obtain ⟨_, A, ha, F, hf, sub⟩ := (read E).mp ep
    obtain ⟨B, un⟩ := KP.exists_unionOfTwo K E F
    exact (base A ha).2 (ZF.finite_subset_l I h (ZF.finite_union_l I h hw ef hf un) (fun x hx => (un x).mpr (sub x hx)))
  have tails E (ew : M.MemberSubset E ω) (large : Fe_subset_d I ω ω E) : M.mem E p :=
    (read E).mpr ⟨ew, ω, Or.inl rfl, large⟩
  refine ⟨p, ⟨fun E ep => ((read E).mp ep).1, tails ω (fun _ => id) (mono (fun _ => id)), ?_, ?_⟩,
    ?_, fun A ha => (read A).mpr ⟨(sets A ha).1, A, Or.inr ha, mono (fun _ => id)⟩, free, tails⟩
  · intro E T ep et tw
    obtain ⟨_, A, ha, ae⟩ := (read E).mp ep
    exact (read T).mpr ⟨tw, A, ha, fe_subset_trans_l I h hw ae (mono et)⟩
  · intro E T ep tp
    obtain ⟨ew, A, ha, ae⟩ := (read E).mp ep
    obtain ⟨_, B, hb, bt⟩ := (read T).mp tp
    have cmp : Fe_subset_d I ω A B ∨ Fe_subset_d I ω B A := by
      rcases ha with e | ha'
      · exact Or.inr (mono (e.symm ▸ (base B hb).1))
      · rcases hb with e | hb'
        · exact Or.inl (mono (e.symm ▸ (sets A ha').1))
        · balance [chain]
    obtain ⟨C, hc, ce, ct⟩ : ∃ C, (C = ω ∨ M.mem C S) ∧ Fe_subset_d I ω C E ∧ Fe_subset_d I ω C T :=
      cmp.elim (fun ab => ⟨A, ha, ae, fe_subset_trans_l I h hw ab bt⟩)
        (fun ba => ⟨B, hb, fe_subset_trans_l I h hw ba ae, bt⟩)
    obtain ⟨D, dd⟩ := KP.intersection_exists_d K E T
    obtain ⟨F, hf, viewE⟩ := ce
    obtain ⟨G, hg, viewT⟩ := ct
    obtain ⟨V, vu⟩ := KP.exists_unionOfTwo K F G
    have cd : Fe_subset_d I ω C D := ⟨V, ZF.finite_union_l I h hw hf hg vu, fun x hx =>
      (viewE x hx).elim (fun xe => (viewT x hx).imp ((dd x).mpr ⟨xe, ·⟩) (fun xg => (vu x).mpr (Or.inr xg)))
        (fun xf => Or.inr ((vu x).mpr (Or.inl xf)))⟩
    exact ⟨D, (read D).mpr ⟨fun x hx => ew x ((dd x).mp hx).1, C, hc, cd⟩,
      fun x hx => ((dd x).mp hx).1, fun x hx => ((dd x).mp hx).2⟩
  · intro E ep
    exact Classical.byContradiction fun no => free E ep (ZF.finite_empty_l I h hw (fun x hx => no ⟨x, hx⟩))

/-- 下降链的内部自由超滤扩张。 -/
theorem fi_almost_chain_ultrafilter_l (Z : M.Models ZFC) {ω S} (hw : M.IsOmega ω)
    (sets : ∀ A, M.mem A S → M.MemberSubset A ω ∧ ¬ Finite_d I ω A)
    (chain : ∀ A, M.mem A S → ∀ B, M.mem B S → Fe_subset_d I ω A B ∨ Fe_subset_d I ω B A) :
    ∃ U, Maximal_d ω U ∧ (∀ E, M.mem E U → ¬ Finite_d I ω E) ∧ M.MemberSubset S U := by
  let h := ZFC.models_zf_l Z
  obtain ⟨p, hp, prop, inc, _, tail⟩ := fi_almost_chain_filter_l I h hw sets chain
  obtain ⟨U, hu, pu⟩ := uf_extend_l Z hw hp prop
  refine ⟨U, hu, ?_, fun A ha => pu A (inc A ha)⟩
  intro E eu ef
  obtain ⟨T, tt⟩ := KP.difference_exists_d (ZF.modelsKP h) E ω
  have tp := tail T (fun x hx => ((tt x).mp hx).1)
    ⟨E, ef, fun x hx => (Classical.em (M.mem x E)).elim Or.inr (fun no => Or.inl ((tt x).mpr ⟨hx, no⟩))⟩
  obtain ⟨A, au, ae, at'⟩ := hu.1.2.2.2 E T eu (pu T tp)
  obtain ⟨x, hx⟩ := hu.2.1 A au
  exact ((tt x).mp (at' x hx)).2 (ae x hx)

end YesMetaZFC.SetTheory.FilterZF

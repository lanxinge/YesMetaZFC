import YesMetaZFC.SetTheory.Combinatorics.IntervalWindow
import YesMetaZFC.SetTheory.Combinatorics.Dominating
import YesMetaZFC.SetTheory.Combinatorics.NextPoint
import YesMetaZFC.SetTheory.Descriptive.Game.GameShift
import YesMetaZFC.SetTheory.Combinatorics.Splitting

/-! # 支配族经交替区间给出分裂族 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project Descriptive
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Ev_color_at_d / ev_color_at_m (ω a x) in M using I :=
  ⟪∃ n, Ev_block_at_d(a, x, n) ∧ Gm_even_d(ω, n)⟫

private set_predicate Ev_split_color_d / ev_split_color_m (ω h A) in M using I :=
  ⟪∃ a, Ev_bounds_d(ω, h, a) ∧ ∀ x, x ∈ A ↔ x ∈ ω ∧ Ev_color_at_d(ω, a, x)⟫

private theorem ev_split_color_l (Z : M.Models ZFC) {ω h} (hw : M.IsOmega ω) (hh : M.IsSetFunctionFromTo I h ω ω) :
    ∃ A, Ev_split_color_d I ω h A := by
  let z := ZFC.models_zf_l Z
  obtain ⟨a, ha⟩ := ev_boundaries_l I Z hw hh
  let φ : UnarySchema 2 := {code := closedₛ (ev_color_at_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push a
  obtain ⟨A, hA⟩ := ZF.separation_exists_d z φ ρ ω
  exact ⟨A, a, ha, fun x => (hA x).trans (and_congr_right fun _ => by exact readₛ ev_color_at_sat_l I z.1 ..)⟩

/-- 支配 next_X 的函数所定的每个充分靠右的区间都遇到 X。 -/
private theorem ev_color_splits_l (h : M.Models ZF) {ω h₀ A X t} (hw : M.IsOmega ω)
    (color : Ev_split_color_d I ω h₀ A) (hf : M.IsSetFunctionFromTo I h₀ ω ω) (xw : M.MemberSubset X ω)
    (next : M.IsSetFunctionFromTo I t ω ω) (nt : ∀ i x, M.PairMember I i x t ↔ Bg_next_d X i x)
    (dom : Ev_le_d I ω t h₀) : Sp_split_d I ω X A := by
  let K := ZF.modelsKP h
  let o := hw.isOrdinal K
  obtain ⟨a, ha, color⟩ := color
  obtain ⟨p, pf, _, block⟩ := ev_block_index_l I h hw ha
  obtain ⟨k₀, k₀w, dominates⟩ := dom
  have interval n (nw : M.mem n ω) (kn : Ev_ord_le_d k₀ n) : ∃ x, M.mem x X ∧ M.mem n x ∧ Ev_block_at_d I a x n := by
    obtain ⟨j, nj, jw⟩ := hw.1.2 n nw
    obtain ⟨u, uw, nu⟩ := ha.1.2.2 n nw
    obtain ⟨v, vw, jv⟩ := ha.1.2.2 j jw
    have nu' := ev_boundaries_cofinal_l I h hw ha n u nu
    have notu : ¬ M.mem u k₀ := by
      intro uk
      have nk := ev_ord_le_lt_l (o.mem k₀w) nu' uk
      exact kn.elim (fun kn => KP.mem_irrefl_d K k₀ ((o.mem k₀w).transitive n nk k₀ kn))
        (fun e => KP.mem_irrefl_d K k₀ (e.symm ▸ nk))
    obtain ⟨x, _, ux⟩ := next.2.2 u uw
    obtain ⟨b, _, ub⟩ := hf.2.2 u uw
    have hit := (nt u x).mp ux
    have bv := ha.2.2.2 n j u v nj nu jv u b (Or.inr rfl) ub
    exact ⟨x, hit.1, ev_ord_le_lt_l (o.mem (xw x hit.1)) nu' hit.2.1, j, u, v, nj, nu, jv,
      Or.inl hit.2.1, ev_ord_le_lt_l (o.mem vw) (dominates u uw notu x b ux ub) bv⟩
  have both k (kw : M.mem k ω) : (∃ x, M.mem x X ∧ M.mem k x ∧ M.mem x A) ∧
      ∃ x, M.mem x X ∧ M.mem k x ∧ ¬ M.mem x A := by
    obtain ⟨n, nw, kn, k₀n⟩ : ∃ n, M.mem n ω ∧ Ev_ord_le_d k n ∧ Ev_ord_le_d k₀ n := by
      rcases o.compare_eq_l h.1 kw k₀w with e | lt | lt
      · exact ⟨k₀, k₀w, Or.inr e, Or.inr rfl⟩
      · exact ⟨k₀, k₀w, Or.inl lt, Or.inr rfl⟩
      · exact ⟨k, kw, Or.inr rfl, Or.inl lt⟩
    obtain ⟨j, nj, jw⟩ := hw.1.2 n nw
    have k₀j : Ev_ord_le_d k₀ j := Or.inl (ev_ord_le_lt_l (o.mem jw) k₀n nj.predecessor_mem)
    have kj : Ev_ord_le_d k j := Or.inl (ev_ord_le_lt_l (o.mem jw) kn nj.predecessor_mem)
    have pick {i x} (xx : M.mem x X) (bi : Ev_block_at_d I a x i) : M.mem x A ↔ Gm_even_d I ω i := by
      refine ⟨fun hx => ?_, fun he => (color x).mpr ⟨xw x xx, i, bi, he⟩⟩
      obtain ⟨xw, j, bj, he⟩ := (color x).mp hx
      exact (pf.1.2 x j i ((block x j).mpr ⟨xw, bj⟩) ((block x i).mpr ⟨xw, bi⟩)) ▸ he
    obtain ⟨x, xx, nx, bx⟩ := interval n nw k₀n
    obtain ⟨y, yy, jy, by'⟩ := interval j jw k₀j
    have kx := ev_ord_le_lt_l (o.mem (xw x xx)) kn nx
    have ky := ev_ord_le_lt_l (o.mem (xw y yy)) kj jy
    classical
    by_cases even : Gm_even_d I ω n
    · exact ⟨⟨x, xx, kx, (pick xx bx).mpr even⟩,
      y, yy, ky, fun hy => ((gm_even_successor_l I h hw nw nj).mp ((pick yy by').mp hy)) even⟩
    · exact ⟨⟨y, yy, ky, (pick yy by').mpr ((gm_even_successor_l I h hw nw nj).mpr even)⟩,
      x, xx, kx, fun hx => even ((pick xx bx).mp hx)⟩
  have avoidF {F} (hf : Finite_d I ω F) : ∃ k, M.mem k ω ∧ ∀ x, M.mem x ω → M.mem k x → ¬ M.mem x F := by
    obtain ⟨D, hD⟩ := KP.intersection_exists_d K F ω
    obtain ⟨k, kw, bound⟩ := (fe_fin_iff_bound_l I h hw (fun x hx => ((hD x).mp hx).2)).mp
      (ZF.finite_subset_l I h hf (fun x hx => ((hD x).mp hx).1))
    exact ⟨k, kw, fun x xw kx xf => KP.mem_irrefl_d K k ((o.mem kw).transitive x
      (bound x ((hD x).mpr ⟨xf, xw⟩)) k kx)⟩
  exact ⟨fun ⟨F, hf, cover⟩ => by
    obtain ⟨k, kw, avoid⟩ := avoidF hf
    obtain ⟨x, xx, kx, xa⟩ := (both k kw).1
    exact avoid x (xw x xx) kx (cover x xx xa), fun ⟨F, hf, cover⟩ => by
    obtain ⟨k, kw, avoid⟩ := avoidF hf
    obtain ⟨x, xx, kx, xa⟩ := (both k kw).2
    exact avoid x (xw x xx) kx ((cover x xx).resolve_left xa)⟩

/-- s ≤ d，使用支配族产生的交替区间分裂族。 -/
theorem ev_s_le_d_l (Z : M.Models ZFC) {ω P N s d} (hw : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hN : M.IsFunctionSpace I N ω ω)
    (sc : M.IsCardinal I s) (dc : M.IsCardinal I d) (split : Sp_s_d I ω P s) (hd : Ev_d_d I ω N d) :
    M.CardinalLessOrEqual I s d := by
  let h := ZFC.models_zf_l Z
  obtain ⟨D, dom, ds⟩ := hd.1
  let φ : BinarySchema 1 := {code := closedₛ (ev_split_color_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  have sat f A : φ.denote ρ f A ↔ Ev_split_color_d I ω f A := readₛ ev_split_color_sat_l I h.1 ..
  obtain ⟨_, g, hg, read⟩ := ZFC.collect_choice_l I Z φ ρ D (fun f hf =>
    (ev_split_color_l I Z hw ((hN f).mp (dom.1 f hf))).imp fun A ha => (sat f A).mpr ha)
  obtain ⟨S, hS⟩ := ZF.exists_range_of_setFunction h I hg.1 hg.2.1
  have gs : M.IsSetFunctionFromTo I g D S := ⟨hg.1, hg.2.1, fun f hf =>
    (hg.2.2 f hf).imp fun A ha => ⟨(hS A).mpr ⟨f, ha.2⟩, ha.2⟩⟩
  have size := ZF.ordinal_image_bound_l I h dc.1 ds gs (fun A ha =>
    ((hS A).mp ha).imp fun f fa => ⟨hg.input_mem_of_pairMember fa, fa⟩)
  have Ssplit : Sp_size_d I ω P d := by
    refine ⟨S, fun A ha => (hP A).mpr (by
      obtain ⟨f, fa⟩ := (hS A).mp ha
      obtain ⟨_, _, hc⟩ := (sat f A).mp (read f A fa)
      exact fun x hx => ((hc x).mp hx).1), ?_, size⟩
    intro X xw xi
    obtain ⟨t, tf, next⟩ := bg_next_function_l I h hw xw xi
    obtain ⟨f, fd, tf'⟩ := dom.2 t ((hN t).mpr tf)
    obtain ⟨A, ha, fa⟩ := gs.2.2 f fd
    exact ⟨A, ha, ev_color_splits_l I h hw ((sat f A).mp (read f A fa)) ((hN f).mp (dom.1 f fd)) xw tf next tf'⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP h) sc.1 dc.1 with e | sd | ds
  · exact ZF.exists_inclusionInjection h I (e ▸ fun _ h => h)
  · balance [ZF.exists_inclusionInjection, dc.1.transitive]
  · exact (split.2 d ds Ssplit).elim

end YesMetaZFC.SetTheory.Combinatorics

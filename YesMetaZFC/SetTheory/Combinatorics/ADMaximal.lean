import YesMetaZFC.SetTheory.Combinatorics.FiniteError
import YesMetaZFC.SetTheory.ChoiceMaximal

/-! # 规定载体内的极大几乎不交族 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem fe_orth_almost_left_l (h : M.Models ZF) {ω X Y A} (hw : M.IsOmega ω)
    (xy : Fe_subset_d I ω X Y) (ya : Fe_orth_d I ω Y A) : Fe_orth_d I ω X A := by
  obtain ⟨F, ff, sub⟩ := xy
  obtain ⟨G, gg, orth⟩ := ya
  obtain ⟨U, un⟩ := KP.exists_unionOfTwo (ZF.modelsKP h) F G
  exact ⟨U, ZF.finite_union_l I h hw ff gg un, fun x hx ha =>
    (un x).mpr ((sub x hx).elim (fun hy => Or.inr (orth x hy ha)) Or.inl)⟩

/-- 每个容许无限集都与极大族中的某一成员有无限交。 -/
theorem fe_ad_max_in_l (Z : M.Models ZFC) {ω X}
    (sets : ∀ a, M.mem a X → M.MemberSubset a ω ∧ ¬ Finite_d I ω a) :
    ∃ R, M.MemberSubset R X ∧ Fe_ad_d I ω R ∧
      ∀ A, M.mem A X → ∃ B, M.mem B R ∧ ¬ Fe_orth_d I ω A B := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨P, pp⟩ := ZF.exists_powerSet h X
  let φ : UnarySchema 1 := {code := closedₛ (fe_ad_m (𝒞 := 𝒞) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  have sat A : φ.denote ρ A ↔ Fe_ad_d I ω A := readₛ fe_ad_sat_l I h.1 ..
  obtain ⟨Q, qq⟩ := ZF.separation_exists_d h φ ρ P
  have ad A : M.mem A Q ↔ M.MemberSubset A X ∧ Fe_ad_d I ω A :=
    (qq A).trans (and_congr (pp A) (sat A))
  obtain ⟨R, hr, max⟩ := ZFC.ch_max_subset_l I Z (X := X) (Q := Q)
    (fun A B hb sub => (ad A).mpr ⟨fun x hx => ((ad B).mp hb).1 x (sub x hx),
      fun x hx => ((ad B).mp hb).2.1 x (sub x hx),
      fun x hx y hy => ((ad B).mp hb).2.2 x (sub x hx) y (sub y hy)⟩)
    (fun A B ca hb => by
      have bound x (hx : M.mem x B) : M.mem x X := by
        obtain ⟨S, hs, hx⟩ := (hb x).mp hx
        exact ((ad S).mp (ca.1 S hs)).1 x hx
      refine (ad B).mpr ⟨bound, fun x hx => sets x (bound x hx), ?_⟩
      intro x hx y hy ne
      obtain ⟨S, hs, hx⟩ := (hb x).mp hx
      obtain ⟨T, ht, hy⟩ := (hb y).mp hy
      exact (ca.2 S hs T ht).elim (fun sub => ((ad T).mp (ca.1 T ht)).2.2 x (sub x hx) y hy ne)
        (fun sub => ((ad S).mp (ca.1 S hs)).2.2 x hx y (sub y hy) ne))
    (fun A ha => ((ad A).mp ha).1)
  obtain ⟨sub, ra⟩ := (ad R).mp hr
  refine ⟨R, sub, ra, ?_⟩
  intro A ax
  apply Classical.byContradiction
  intro no
  have orth B (br : M.mem B R) : Fe_orth_d I ω A B := Classical.byContradiction (fun h => no ⟨B, br, h⟩)
  obtain ⟨T, tt⟩ := KP.exists_insert K R A
  have tq : M.mem T Q := by
    have tx B (bt : M.mem B T) := ((tt B).mp bt).elim (sub B) (fun e => e.symm ▸ ax)
    refine (ad T).mpr ⟨tx, fun B bt => sets B (tx B bt), ?_⟩
    intro B bt C ct ne
    rcases (tt B).mp bt with br | rfl <;> rcases (tt C).mp ct with cr | rfl
    · balance [ra.2]
    · exact fe_orth_symm_l I (orth B br)
    · exact orth C cr
    · exact (ne rfl).elim
  have ar := max T tq (fun x hx => (tt x).mpr (Or.inl hx)) A ((tt A).mpr (Or.inr rfl))
  obtain ⟨V, vf, av⟩ := orth A ar
  exact (sets A ax).2 (ZF.finite_subset_l I h vf (fun x hx => av x hx hx))

end YesMetaZFC.SetTheory.Combinatorics

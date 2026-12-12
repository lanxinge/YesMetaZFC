import YesMetaZFC.SetTheory.Topology.Vietoris
import YesMetaZFC.SetTheory.Card.FiniteImage

/-! # 有限括号邻域与上下 Vietoris 子基的对应 -/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Descriptive
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Vt_bracket_d / vt_bracket_m (G F) in M :=
  ⟪(∀ x ∈ F, ∃ U ∈ G, x ∈ U) ∧ ∀ U ∈ G, ∃ x ∈ F, x ∈ U⟫

private set_predicate Vt_inter_d / vt_inter_m (O V W) in M :=
  ⟪∀ x, x ∈ W ↔ x ∈ O ∧ x ∈ V⟫

theorem vt_bracket_to_basic_l {G O F : M.Domain} (hO : M.IsUnionOf O G) : Vt_bracket_d G F ↔ Vt_test_d O G F := by
  exact and_congr_left fun _ => ⟨fun h x hx => (hO x).mpr (h x hx), fun h x hx => (hO x).mp (h x hx)⟩

/-- 上方包含与有限下方命中条件，在非空闭点上等于一个有限括号邻域。 -/
theorem vt_basic_to_bracket_l (Z : M.Models ZF) {ω X τ O G} (hω : M.IsOmega ω)
    (hτ : Top_d X τ) (ho : M.mem O τ) (hg : Finite_d I ω G) (hG : M.MemberSubset G τ) :
    ∃ D, Finite_d I ω D ∧ M.MemberSubset D τ ∧
      ∀ F, (∃ x, M.mem x F) → (Vt_test_d O G F ↔ Vt_bracket_d D F) := by
  let φ : BinarySchema 1 := {code := closedₛ vt_inter_m (.bound 2) (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => O, fun _ => O⟩
  have r V W : φ.denote ρ V W ↔ Vt_inter_d O V W := readₛ vt_inter_sat_l _ _ _ _
  have total V (hv : M.mem V G) : ∃ W, φ.denote ρ V W := by
    obtain ⟨W, hW, _⟩ := hτ.2.2.2.1 O V ho (hG V hv)
    exact ⟨W, (r V W).mpr hW⟩
  have unique V (_ : M.mem V G) W W' (h : φ.denote ρ V W) (h' : φ.denote ρ V W') : W = W' :=
    Z.1.eq_of_same_members W W' (fun x => (((r V W).mp h) x).trans (((r V W').mp h') x).symm)
  obtain ⟨C, hC⟩ := ZF.exists_functionalImageOn Z φ ρ G total unique
  obtain ⟨D, hD⟩ := KP.exists_insert (ZF.modelsKP Z) C O
  refine ⟨D, ZF.finite_insert_l I Z hω (ZF.finite_defined_image_l I Z hω hg φ ρ total unique hC) hD,
    ?_, fun F hne => ?_⟩
  · intro W hw
    rcases (hD W).mp hw with hw | rfl
    · obtain ⟨V, hv, h⟩ := (hC W).mp hw
      obtain ⟨W', hW', hw'⟩ := hτ.2.2.2.1 O V ho (hG V hv)
      exact unique V hv W' W ((r V W').mpr hW') h ▸ hw'
    · exact ho
  · constructor
    · intro h
      refine ⟨fun x hx => ⟨O, (hD O).mpr (Or.inr rfl), h.1 x hx⟩, fun W hw => ?_⟩
      rcases (hD W).mp hw with hw | rfl
      · obtain ⟨V, hv, hvw⟩ := (hC W).mp hw
        obtain ⟨x, hx, hxv⟩ := h.2 V hv
        exact ⟨x, hx, (((r V W).mp hvw) x).mpr ⟨h.1 x hx, hxv⟩⟩
      · exact hne.imp (fun x hx => ⟨hx, h.1 x hx⟩)
    · intro h
      refine ⟨fun x hx => ?_, fun V hv => ?_⟩
      · obtain ⟨W, hw, hxw⟩ := h.1 x hx
        rcases (hD W).mp hw with hw | rfl
        · obtain ⟨V, _, h⟩ := (hC W).mp hw
          exact ((((r V W).mp h) x).mp hxw).1
        · exact hxw
      · obtain ⟨W, hw⟩ := total V hv
        obtain ⟨x, hx, hxw⟩ := h.2 W ((hD W).mpr (Or.inl ((hC W).mpr ⟨V, hv, hw⟩)))
        exact ⟨x, hx, ((((r V W).mp hw) x).mp hxw).2⟩

end YesMetaZFC.SetTheory.Topology

import YesMetaZFC.SetTheory.Topology.Basic

/-! # 内部闭包及闭集有限并 -/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Descriptive
universe u
variable {M : Structure.{u}}

set_predicate Tp_closure_point_d / tp_closure_point_m (τ E x) in M :=
  ⟪∀ U ∈ τ, x ∈ U → ∃ y ∈ E, y ∈ U⟫

private set_predicate Tp_disjoint_d / tp_disjoint_m (E U) in M :=
  ⟪∀ y ∈ E, ¬ y ∈ U⟫

/-- 闭包以邻域命中刻画，同时证明它是内部闭集。 -/
theorem tp_closure_l (Z : M.Models ZF) {X τ E} (hτ : Top_d X τ) (hE : M.MemberSubset E X) :
    ∃ L, Tp_closed_d X τ L ∧ M.MemberSubset E L ∧
      ∀ x, M.mem x L ↔ M.mem x X ∧ Tp_closure_point_d τ E x := by
  let φ : UnarySchema 2 := {code := closedₛ tp_closure_point_m (.bound 2) (.bound 1) .newest}
  let ρ := (⟨fun _ => τ, fun _ => τ⟩ : Env M 1).push E
  obtain ⟨L, hL⟩ := ZF.separation_exists_d Z φ ρ X
  have l x : M.mem x L ↔ M.mem x X ∧ Tp_closure_point_d τ E x :=
    (hL x).trans (and_congr_right fun _ => by exact readₛ tp_closure_point_sat_l _ _ _ _)
  let ψ : UnarySchema 1 := {code := closedₛ tp_disjoint_m (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => E, fun _ => E⟩
  obtain ⟨G, hG⟩ := ZF.separation_exists_d Z ψ η τ
  have g U : M.mem U G ↔ M.mem U τ ∧ Tp_disjoint_d E U :=
    (hG U).trans (and_congr_right fun _ => by exact readₛ tp_disjoint_sat_l _ _ _)
  obtain ⟨O, hO, ho⟩ := hτ.2.2.2.2 G (fun U hu => ((g U).mp hu).1)
  refine ⟨L, ⟨fun x hx => ((l x).mp hx).1, O, ho, fun x => ?_⟩,
    fun x hx => (l x).mpr ⟨hE x hx, fun U _ hu => ⟨x, hx, hu⟩⟩, l⟩
  constructor
  · intro hx
    obtain ⟨U, hU, hxU⟩ := (hO x).mp hx
    obtain ⟨hu, hd⟩ := (g U).mp hU
    exact ⟨hτ.1 U hu x hxU, fun h => by
      obtain ⟨y, hy, hyU⟩ := ((l x).mp h).2 U hu hxU
      exact hd y hy hyU⟩
  · rintro ⟨hx, h⟩
    exact Classical.byContradiction (fun hn => h ((l x).mpr ⟨hx, fun U hu hxU =>
      Classical.byContradiction (fun h' => hn ((hO x).mpr
        ⟨U, (g U).mpr ⟨hu, fun y hy hyU => h' ⟨y, hy, hyU⟩⟩, hxU⟩))⟩))

/-- 两个内部闭集的并仍闭。 -/
theorem tp_closed_union_l {X τ F G U : M.Domain} (hτ : Top_d X τ)
    (hF : Tp_closed_d X τ F) (hG : Tp_closed_d X τ G) (hU : M.IsUnionOfTwo U F G) : Tp_closed_d X τ U := by
  obtain ⟨hf, O, ho, hO⟩ := hF
  obtain ⟨hg, V, hv, hV⟩ := hG
  obtain ⟨W, hW, hw⟩ := hτ.2.2.2.1 O V ho hv
  refine ⟨fun x hx => ((hU x).mp hx).elim (hf x) (hg x), W, hw, fun x => ?_⟩
  exact (hW x).trans ⟨fun ⟨hx, hx'⟩ => ⟨((hO x).mp hx).1,
    fun h => ((hU x).mp h).elim ((hO x).mp hx).2 ((hV x).mp hx').2⟩,
    fun ⟨hx, h⟩ => ⟨(hO x).mpr ⟨hx, fun h' => h ((hU x).mpr (Or.inl h'))⟩,
      (hV x).mpr ⟨hx, fun h' => h ((hU x).mpr (Or.inr h'))⟩⟩⟩

end YesMetaZFC.SetTheory.Topology

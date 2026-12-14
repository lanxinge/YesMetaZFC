import YesMetaZFC.SetTheory.InnerModel.DoddJensen.TowerOperation

/-! # 可搬运二元关系的复合与布尔运算
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ L U δ V j X Y H : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable {P Q : M.Domain → M.Domain → Prop} (t : Dj_tower_d k ω κ L U δ V j X Y H)


theoremₛ Dj_rel_d.congr_l (h : Dj_rel_d k ω L δ j H P)
    (eq : ∀ x, M.mem x L → ∀ y, M.mem y L → (P x y ↔ Q x y)) : Dj_rel_d k ω L δ j H Q := by
  obtain_dep ⟨R, r, read⟩ := h
  exact ⟨R, r, fun x xl y yl => (read x xl y yl).trans (eq x xl y yl)⟩

include t

theoremₛ Dj_tower_d.law_l {a b : Dj_node_m ω H} {T T' : M.Domain} (ab : M.SuccessorOf b.i a.i)
    (src : Dj_on_d a.D T P) (dst : Dj_on_d b.D T' Q)
    (tr : ∀ ξ, M.mem ξ δ → ∀ f, M.mem f a.G → ∀ g, M.mem g a.G → ∀ u v,
      Dj_realize_d a.F f ξ u → Dj_realize_d a.F g ξ v → Dj_at_seed_d j ξ fun i =>
        ∀ x y, Rd_entry_d i x f → Rd_entry_d i y g → (P x y ↔ Q u v)) :
    Dj_law_d δ j a.G a.F T T' := by
  intro ξ xd f fg g gg u v fu gv
  have s := (t.step a b ab).ext
  have sub := t.range_l Z a
  have ud := s.bound_l Z (x := ⟨f, ξ, fg, xd⟩) fu
  have vd := s.bound_l Z (x := ⟨g, ξ, gg, xd⟩) gv
  exact (tr ξ xd f fg g gg u v fu gv).mono_l fun i h x y ix iy =>
    (src x (sub _ ((s.functions _ fg).bound_l ix).2) y (sub _ ((s.functions _ gg).bound_l iy).2)).trans
      ((h x y ix iy).trans (dst u ud v vd).symm)

namespace Dj_rel_d
variable (h : Dj_rel_d k ω L δ j H P)
include h

theoremₛ comp_l (q : Dj_rel_d k ω L δ j H Q) :
    Dj_rel_d k ω L δ j H (fun x y => ∃ z, M.mem z L ∧ P x z ∧ Q z y) := by
  obtain_dep ⟨R, r, first⟩ := h
  obtain_dep ⟨S, s, last⟩ := q
  let φ : Delta0BinarySchema 5 := {
    code := closedₛ dj_middle_m (.bound 2) (.bound 4) (.bound 5) (.bound 1) .newest
    delta0 := deltaₛ dj_middle_delta_l .. }
  have out : Dj_rel_d k ω L δ j H (Dj_middle_d L R S) := by
    apply t.operate_l Z r s (t.index_l Z) φ (fun D _ A B _ => Dj_middle_d D A B)
    · intro D W A B c x y
      exact readₛ dj_middle_sat_l Z.1 ..
    · intro a b u v uv x y z w xz yw
      exact t.middle_l Z uv.succ u.left u.right uv.left uv.right v.left v.right xz yw
    · intro a b c u v w uv vw T T' ct src dst
      have min := t.minima_l Z uv.succ u.left u.right uv.left uv.right v.left v.right
      exact t.composition_l Z vw.succ v.first v.second ct min src dst vw.left vw.right
  exact out.congr_l Z fun x xl y yl => exists_congr fun z => and_congr_right fun zl =>
    and_congr (first x xl z zl) (last z zl y yl)

theoremₛ and_l (q) : Dj_rel_d k ω L δ j H (fun x y => P x y ∧ Q x y) := by
  obtain_dep ⟨R, r, first⟩ := h
  obtain_dep ⟨S, s, last⟩ := q
  let φ : Delta0BinarySchema 5 := {
    code := closedₛ .conj (rd_entry0_m (.bound 1) .newest (.bound 4)) (rd_entry0_m (.bound 1) .newest (.bound 5))
    delta0 := deltaₛ .conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..) }
  have out : Dj_rel_d k ω L δ j H (fun x y => Rd_entry_d x y R ∧ Rd_entry_d x y S) := by
    apply t.operate_l Z r s (t.index_l Z) φ (fun _ _ A B _ x y => Rd_entry_d x y A ∧ Rd_entry_d x y B)
    · intro D W A B c x y
      simp only [φ, schema_eval, Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1]; rfl
    · intro a b u v _ x y z w xz yw
      exact and_congr (v.left x y z w xz yw) (v.right x y z w xz yw)
    · intro a b c u v w _ vw T T' _ src dst
      refine t.law_l Z vw.succ src dst ?_
      intro ξ xd f fg g gg x y fx gy
      exact (t.root.inter_l Z (vw.left.at_l xd fg gg fx gy) (vw.right.at_l xd fg gg fx gy)).mono_l
        fun i h x y ix iy => and_congr (h.1 x y ix iy) (h.2 x y ix iy)
  exact out.congr_l Z fun x xl y yl => and_congr (first x xl y yl) (last x xl y yl)

theoremₛ neg_l : Dj_rel_d k ω L δ j H (fun x y => ¬ P x y) := by
  obtain_dep ⟨R, r, read⟩ := h
  let φ : Delta0BinarySchema 5 := {
    code := closedₛ .neg (rd_entry0_m (.bound 1) .newest (.bound 4))
    delta0 := deltaₛ .neg (rd_entry0_delta_l ..) }
  have out : Dj_rel_d k ω L δ j H (fun x y => ¬ Rd_entry_d x y R) := by
    apply t.operate_l Z r r (t.index_l Z) φ (fun _ _ A _ _ x y => ¬ Rd_entry_d x y A)
    · intro D W A B c x y
      simp only [φ, schema_eval, Formula.satisfies_neg_iff, rd_entry0_sat_l Z.1]; rfl
    · intro a b u v _ x y z w xz yw
      exact not_congr (v.left x y z w xz yw)
    · intro a b c u v w _ vw T T' _ src dst
      refine t.law_l Z vw.succ src dst ?_
      intro ξ xd f fg g gg x y fx gy
      exact (vw.left.at_l xd fg gg fx gy).mono_l fun i h x y ix iy => not_congr (h x y ix iy)
  exact out.congr_l Z fun x xl y yl => not_congr (read x xl y yl)

theoremₛ flip_l : Dj_rel_d k ω L δ j H (fun x y => P y x) := by
  obtain_dep ⟨R, r, read⟩ := h
  let φ : Delta0BinarySchema 5 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 4)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  have out : Dj_rel_d k ω L δ j H (fun x y => Rd_entry_d y x R) := by
    apply t.operate_l Z r r (t.index_l Z) φ (fun _ _ A _ _ x y => Rd_entry_d y x A)
    · intro D W A B c x y
      exact readₛ rd_entry0_sat_l Z.1 ..
    · intro a b u v _ x y z w xz yw
      exact v.left y x w z yw xz
    · intro a b c u v w _ vw T T' _ src dst
      refine t.law_l Z vw.succ src dst ?_
      intro ξ xd f fg g gg x y fx gy
      exact (vw.left.at_l xd gg fg gy fx).mono_l fun i h x y ix iy => h y x iy ix
  exact out.congr_l Z fun x xl y yl => read y yl x xl

end Dj_rel_d

end YesMetaZFC.SetTheory.InnerModel

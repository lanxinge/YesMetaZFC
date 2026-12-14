import YesMetaZFC.SetTheory.InnerModel.DoddJensen.TowerRelation

/-! # 相邻扩张中带有初段限制的见证反射
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {Λ ω κ L U δ V j X Y H : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_base_d.predecessors_l {a b α β R S x u} (p : Dj_base_d k κ L U δ Y V j)
    (oa : M.IsOrdinal a) (la : Ja_value_d U a L) (ob : M.IsOrdinal b) (lb : Ja_value_d V b Y)
    (op : M.IsOrdinal α) (ol : Ra_order_value_d U α L R) (oq : M.IsOrdinal β) (oy : Ra_order_value_d V β Y S)
    (xu : Rd_entry_d x u j) :
    ∃ P T, Rd_entry_d P T j ∧ (∀ z, M.mem z P ↔ Rd_entry_d z x R) ∧ (∀ z, M.mem z T ↔ Rd_entry_d z u S) := by
  obtain_dep ⟨_, _, _, _, src, dst, m⟩ := p.graph
  obtain_dep ⟨A, D, B, E, xa, i, i', ab, de⟩ := m.order_segment_l Z oa la ob lb op ol oq oy src dst
    (m.inject.1.input_mem_of_pairMember xu)
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ (x y : M.Domain) : Env M 2 := ⟨Fin.cases x (fun _ => y), fun _ => x⟩
  have read x y z : φ.denote (ρ x y) z ↔ Rd_entry_d z x y := readₛ rd_entry0_sat_l Z.1 ..
  obtain_dep ⟨P, T, pt, first, last⟩ := (p.frame_l Z).separate_l Z ab φ (ρ x D) (ρ u E) (Fin.cases xu (fun _ => de))
  have ub := (p.mem_iff_l Z xu ab).mp xa
  exact ⟨P, T, pt, fun z => (first z).trans ((and_congr_right fun _ => read x D z).trans (i.2 z x xa).symm),
    fun z => (last z).trans ((and_congr_right fun _ => read u E z).trans (i'.2 z u ub).symm)⟩

namespace Dj_tower_d
variable (t : Dj_tower_d k Λ ω κ L U δ V j X Y H)
include t

variable {a b : Dj_node_m ω H} (ab : M.SuccessorOf b.i a.i)
include ab

theoremₛ constant_l {x u ξ} (xd : M.mem ξ δ) (xu : Rd_entry_d x u b.p) :
    ∃ y f, Rd_entry_d x y a.p ∧ M.mem f a.G ∧ Rs_const_d κ y f ∧ Dj_realize_d a.F f ξ u := by
  have step := t.step a b ab
  obtain_dep ⟨y, _, xy⟩ := ((t.base_l Z a).inject_l Z).1.2.2 x
    (((t.base_l Z b).inject_l Z).1.input_mem_of_pairMember xu)
  have yu := t.forward_l Z a b ab xy xu
  obtain_dep ⟨f, fg, c, _⟩ := ((step.main.2 y u).mp yu).2
  exact ⟨y, f, xy, fg, c, step.ext.const_at_l Z step.main xd fg c yu⟩

/-- 见证可以含新坐标。把原参数和任一初段界作成该坐标上的常值项，
在共同命中集上读出一个旧见证，并保留它满足的初段限制。 -/
theoremₛ reflect_l {R S P Q R' S' x y u v z d e}
    (l : Dj_transport_d a.p R P) (r : Dj_transport_d a.p S Q)
    (hl : Dj_law_d δ j a.G a.F P R') (hr : Dj_law_d δ j a.G a.F Q S')
    (xu) (yv : Rd_entry_d y v b.p) (de : Rd_entry_d d e b.p)
    (zd : M.mem z b.D) (uz : Rd_entry_d u z R') (zv : Rd_entry_d z v S') :
    ∃ w, M.mem w L ∧ Rd_entry_d x w R ∧ Rd_entry_d w y S ∧ (M.mem z e → M.mem w d) := by
  have step := t.step a b ab
  have s := step.ext
  obtain_dep ⟨h, hz⟩ := s.onto_l Z zd
  obtain_dep ⟨x', f, xx, fg, c, fu⟩ := t.constant_l Z ab h.index xu
  obtain_dep ⟨y', g, yy, gg, c', gv⟩ := t.constant_l Z ab h.index yv
  obtain_dep ⟨d', q, dd, qg, cq, qe⟩ := t.constant_l Z ab h.index de
  have left := hl.at_l h.index fg h.member fu hz
  have right := hr.at_l h.index h.member gg hz gv
  let t' : Dj_term_m a.G δ := ⟨q, h.pt, qg, h.index⟩
  have test := s.simultaneous_l Z (x := h) (y := t') h.index rfl rfl (s.member _ _ h.member qg)
  obtain_dep ⟨i, ik, hx, hy, hd⟩ := s.realize_l Z (s.principal_l Z h.index)
    (s.inter_l Z left (s.inter_l Z right test))
  obtain_dep ⟨w', wa, iw⟩ := (s.functions _ h.member).2.1 i ik
  obtain_dep ⟨w, ww⟩ := (((t.present_l Z a).base_l Z).2.2.2.2.2 w').mp wa
  have p := t.base_l Z a
  exact ⟨w, (p.inject_l Z).1.input_mem_of_pairMember ww,
    (l x w x' w' xx ww).mpr ((hx x' w' (c i ik) iw).mpr uz),
    (r w y w' y' ww yy).mpr ((hy w' y' iw (c' i ik)).mpr zv),
    fun ze => (p.mem_iff_l Z ww dd).mpr ((hd w' d' iw (cq i ik)).mpr
      ((s.member_l Z (x := h) (y := t') hz qe).mp ze))⟩

end Dj_tower_d

end YesMetaZFC.SetTheory.InnerModel

import YesMetaZFC.SetTheory.InnerModel.DoddJensen.TowerRows

/-! # 二元关系运算沿扩张序列的统一实现
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ L U δ V j X Y H : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 当前行的两项关系解释和一个固定参数的像。 -/
structure Dj_input_m (k : M.Models KP) {ω H : M.Domain} (R S d : M.Domain) (a : Dj_node_m ω H) where
  P : M.Domain
  Q : M.Domain
  c : M.Domain
  left : Dj_transport_d a.p R P
  right : Dj_transport_d a.p S Q
  par : Rd_entry_d d c a.p
  first : Dj_core_d k ω P
  second : Dj_core_d k ω Q

structure Dj_adjacent_d (δ j : M.Domain) {k : M.Models KP} {R S d ω H : M.Domain} {a b : Dj_node_m ω H}
    (u : Dj_input_m k R S d a) (v : Dj_input_m k R S d b) : Prop where
  succ : M.SuccessorOf b.i a.i
  left : Dj_law_d δ j a.G a.F u.P v.P
  right : Dj_law_d δ j a.G a.F u.Q v.Q

def Dj_on_d (D T : M.Domain) (f : M.Domain → M.Domain → Prop) : Prop :=
  ∀ x, M.mem x D → ∀ y, M.mem y D → (Rd_entry_d x y T ↔ f x y)

namespace Dj_tower_d
variable (t : Dj_tower_d k ω κ L U δ V j X Y H)
include t


theoremₛ index_l : M.mem κ L := by
  obtain_dep ⟨_, _, iw⟩ := t.omega.1.1
  obtain_dep ⟨a, _⟩ := t.log.node_l Z iw
  have p := t.base_l Z a
  exact (p.inject_l Z).1.input_mem_of_pairMember p.move

/-- 解释公式、分离关系和沿 ω 收集的部分与各运算的数学证明分开。
在当前行保留前驱，以便复合运算反射存在见证。 -/
theoremₛ operate_l {R S d} (r : Dj_good_d k ω δ j H R) (s : Dj_good_d k ω δ j H S)
    (dl : M.mem d L) (φ : Delta0BinarySchema 5)
    (f : M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → Prop)
    (read : ∀ D W P Q c x y, φ.denote (dj_row_env_l D W P Q c) x y ↔ f D W P Q c x y)
    (tr : ∀ {a b : Dj_node_m ω H} {u : Dj_input_m k R S d a} {v : Dj_input_m k R S d b},
      Dj_adjacent_d δ j u v → ∀ x y z w, Rd_entry_d x z b.p → Rd_entry_d y w b.p →
        (f L U R S d x y ↔ f b.D b.W v.P v.Q v.c z w))
    (law : ∀ {a b c : Dj_node_m ω H} {u : Dj_input_m k R S d a} {v : Dj_input_m k R S d b}
      {w : Dj_input_m k R S d c}, Dj_adjacent_d δ j u v → Dj_adjacent_d δ j v w →
      ∀ T T', Dj_core_d k ω T → Dj_on_d b.D T (f b.D b.W v.P v.Q v.c) →
        Dj_on_d c.D T' (f c.D c.W w.P w.Q w.c) → Dj_law_d δ j b.G b.F T T') :
    Dj_rel_d k ω L δ j H (f L U R S d) := by
  obtain_dep ⟨n, B, C, l, h⟩ := t.align_l Z r s
  obtain_dep ⟨m, mn, mw⟩ := t.omega.1.2 n l.start
  obtain_dep ⟨E, rows⟩ := t.rows_l Z l h dl φ
  obtain_dep ⟨D, _, sep⟩ := ZF.exists_setRelationOn_of_denote Z I φ.toBinarySchema (dj_row_env_l L U R S d) L
  have base : Dj_on_d L D (f L U R S d) := fun x xl y yl =>
    (sep x y).trans ((and_iff_right xl).trans ((and_iff_right yl).trans (read L U R S d x y)))
  refine ⟨D, (dj_good_iff_l Z).mpr ⟨m, E, mw, ?_⟩, base⟩
  have data (a : Dj_node_m ω H) (an : ¬ M.mem a.i n) :
      ∃ u : Dj_input_m k R S d a, Dj_slot_d a.i u.P B ∧ Dj_slot_d a.i u.Q C := by
    obtain_dep ⟨P, lp, cp, left, _⟩ := l.row a an
    obtain_dep ⟨Q, rq, cq, right, _⟩ := h.row a an
    obtain_dep ⟨c, _, dc⟩ := ((t.base_l Z a).inject_l Z).1.2.2 d dl
    exact ⟨⟨P, Q, c, left, right, dc, cp, cq⟩, lp, rq⟩
  have link {a b : Dj_node_m ω H} {u : Dj_input_m k R S d a} {v : Dj_input_m k R S d b}
      (an : ¬ M.mem a.i n) (ab : M.SuccessorOf b.i a.i) (up : Dj_slot_d a.i u.P B) (uq : Dj_slot_d a.i u.Q C)
      (vp : Dj_slot_d b.i v.P B) (vq : Dj_slot_d b.i v.Q C) : Dj_adjacent_d δ j u v := by
    obtain_dep ⟨_, lp, _, _, left⟩ := l.row a an
    obtain_dep ⟨_, rq, _, _, right⟩ := h.row a an
    obtain rfl := lp.eq_l up
    obtain rfl := rq.eq_l uq
    exact ⟨ab, left b.i b.iw ab _ vp.1, right b.i b.iw ab _ vq.1⟩
  have out (a : Dj_node_m ω H) (an : ¬ M.mem a.i n) (u : Dj_input_m k R S d a)
      (p : Dj_slot_d a.i u.P B) (q : Dj_slot_d a.i u.Q C) :
      ∃ T, Dj_slot_d a.i T E ∧ Dj_core_d k ω T ∧ Dj_on_d a.D T (f a.D a.W u.P u.Q u.c) := by
    obtain_dep ⟨T, e, ct, ht⟩ := rows a an u.P u.Q u.c p q u.par
    exact ⟨T, e, ct, fun x xd y yd => (ht x xd y yd).trans (read _ _ _ _ _ x y)⟩
  intro b bm
  obtain_dep ⟨a, ab, an⟩ := t.previous_l Z l.start mn bm
  have bn := t.later_l Z l.start an ab
  obtain_dep ⟨u, up, uq⟩ := data a an
  obtain_dep ⟨v, vp, vq⟩ := data b bn
  have uv := link (u := u) (v := v) an ab up uq vp vq
  obtain_dep ⟨T, e, ct, ht⟩ := out b bn v vp vq
  refine ⟨T, e, ct, ?_, ?_⟩
  · intro x y z w xz yw
    have fn := ((t.base_l Z b).inject_l Z).1
    exact (base x (fn.input_mem_of_pairMember xz) y (fn.input_mem_of_pairMember yw)).trans
      ((tr uv x y z w xz yw).trans (ht z (fn.output_mem_of_pairMember xz) w (fn.output_mem_of_pairMember yw)).symm)
  · intro i iw ib T' it
    obtain_dep ⟨c, rfl⟩ := t.log.node_l Z iw
    have cn := t.later_l Z l.start bn ib
    obtain_dep ⟨w, wp, wq⟩ := data c cn
    obtain_dep ⟨_, e', _, ht'⟩ := out c cn w wp wq
    obtain rfl := e'.2 T' it
    exact law uv (link (u := v) (v := w) bn ib vp vq wp wq) T _ ct ht ht'

end Dj_tower_d

end YesMetaZFC.SetTheory.InnerModel

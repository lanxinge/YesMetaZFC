import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLimitCone

/-! # 极限模型的测度序数

各阶段测度序数沿过渡图相容，故在直极限中给出同一个元素。传递性及
有限序数关系在共同阶段读取，从而识别这个元素本身为序数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

theorem dj_lim_index_l (Z : M.Models ZF) {α L Q G A p H R q C S E Y F V P K : M.Domain}
    (h : It_rel_diagram_d (kp_pair_l (ZF.modelsKP Z)) α L Q G)
    (ne : ∃ i, M.mem i α) (linear : ∀ i j, M.mem i α → M.mem j α → Rd_entry_d i j L ∨ Rd_entry_d j i L)
    (stages : ∀ i c X W, Rd_entry_d i c Q → Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X W →
      ∃ U, Spred_d (kp_pair_l (ZF.modelsKP Z)) c X U W)
    (kd : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α K)
    (indices : ∀ i b c X W, Rd_entry_d i b K → Rd_entry_d i c Q → Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X W →
      M.IsOrdinal b ∧ M.mem b X)
    (compat : ∀ i j f b d, It_map_d G i j f → Rd_entry_d i b K → Rd_entry_d j d K → Rd_entry_d b d f)
    (sys : It_system_d α L Q G A p H R) (lim : Di_limit_d A p H R q C S)
    (mem : Di_mem_d C S E) (iso : Wc_iso_d C E Y F) (mark : Di_mark_d S Y F V)
    (cone : Dj_lim_cone_d (kp_pair_l (ZF.modelsKP Z)) α Q G q F Y P) :
    ∃ d, M.mem d Y ∧ M.IsOrdinal d ∧
      ∀ i b f, Rd_entry_d i b K → Rd_entry_d i f P → Rd_entry_d b d f := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨D, hq⟩ := it_model_family_l k h.model_function h.model_domain
  have proj {i b f} (ib : Rd_entry_d i b K) (ip : Rd_entry_d i f P) :
      ∃ c X W, ∃ ic : Rd_entry_d i c Q, ∃ st : Smdl_d I c X W,
        M.mem b X ∧ M.IsSetInjectionFromTo I f X Y ∧
        ∀ x y, Rd_entry_d x y f ↔ M.mem x X ∧ Dj_lim_rep_d q F i x y := by
    obtain_dep ⟨c, ic⟩ := (h.model_domain i).mp ((kd i).mpr ⟨b, ib⟩)
    obtain_dep ⟨X, W, st⟩ := h.models i c ic
    exact ⟨c, X, W, ic, st, (indices i b c X W ib ic st).2, cone.projection i f c X W ip ic st⟩
  obtain_dep ⟨i, hi⟩ := ne
  obtain_dep ⟨b, ib⟩ := (kd i).mp hi
  obtain_dep ⟨f, fi⟩ := (cone.domain i).mp hi
  obtain_dep ⟨_, _, _, _, _, hb, inj, _⟩ := proj ib fi
  obtain_dep ⟨d, hd, bd⟩ := inj.1.2.2 b hb
  have agree : ∀ j e g, Rd_entry_d j e K → Rd_entry_d j g P → Rd_entry_d e d g := by
    intro j e g je jg
    have hj := (kd j).mpr ⟨e, je⟩
    obtain_dep ⟨_, _, _, _, _, he, hjg, _⟩ := proj je jg
    obtain_dep ⟨v, _, ev⟩ := hjg.1.2.2 e he
    rcases linear i j hi hj with ij | ji
    · obtain_dep ⟨r, rij, rr⟩ := ij
      obtain_dep ⟨t, rt⟩ := (h.map_domain r).mp rr
      have move : It_map_d G i j t := ⟨r, rij, rt⟩
      have bv := cone.commute i j t f g move fi jg b e v (compat i j t b e move ib je) ev
      exact inj.1.1.2 b v d bv bd ▸ ev
    · obtain_dep ⟨r, rji, rr⟩ := ji
      obtain_dep ⟨t, rt⟩ := (h.map_domain r).mp rr
      have move : It_map_d G j i t := ⟨r, rji, rt⟩
      exact cone.commute j i t g f move jg fi e b d (compat j i t e b move je ib) bd
  have localTest {n} (y : Fin n → M.Domain) (hy : ∀ r, M.mem (y r) Y) :
      ∃ B, M.IsOrdinal B ∧ ∃ x : Fin n → M.Domain,
        (∀ r, M.mem (x r) B ↔ M.mem (y r) d) ∧
        (∀ r s, M.mem (x r) (x s) ↔ M.mem (y r) (y s)) ∧
        (∀ r s, x r = x s → y r = y s) := by
    obtain_dep ⟨j, c, X, W, ij, jc, sm, x, records⟩ := dj_lim_common_l k sys lim iso hq hi h.models y hy
    have hj := (h.order.bound i j ij).2
    obtain_dep ⟨U, st⟩ := stages j c X W jc sm
    obtain_dep ⟨B, jB⟩ := (kd j).mp hj
    obtain_dep ⟨g, jg⟩ := (cone.domain j).mp hj
    obtain ⟨ob, hB⟩ := indices j B c X W jB jc sm
    obtain ⟨ginj, graph⟩ := cone.projection j g c X W jg jc sm
    have br := ((graph B d).mp (agree j B g jB jg)).2
    have rel {a b u v} (ra : Dj_lim_rep_d q F j a u) (rb : Dj_lim_rep_d q F j b v) :=
      (dj_lim_atom_l k sys lim mem iso mark hq jc st ra rb).1
    refine ⟨B, ob, x, fun r => rel (records r).2 br, fun r s => rel (records r).2 (records s).2, ?_⟩
    intro r s eq
    exact ginj.1.1.2 (x r) (y r) (y s) ((graph _ _).mpr (records r)) (eq.symm ▸ (graph _ _).mpr (records s))
  refine ⟨d, hd, (KP.ord0_iff_l k).mp ⟨?_, ?_, ?_⟩, agree⟩
  · intro x hx y hy
    have hxY := iso.transitive d hd x hx
    have hyY := iso.transitive x hxY y hy
    obtain_dep ⟨B, ob, t, atB, rel, _⟩ := localTest (Fin.cases x (fun _ : Fin 1 => y)) (Fin.cases hxY (fun _ => hyY))
    exact (atB 1).mp (ob.transitive (t 0) ((atB 0).mpr hx) (t 1) ((rel 1 0).mpr hy))
  · intro x hx y hy z hz
    have hxY := iso.transitive d hd x hx
    have hyY := iso.transitive x hxY y hy
    have hzY := iso.transitive y hyY z hz
    let ξ : Fin 3 → M.Domain := Fin.cases x (Fin.cases y (fun _ => z))
    have inY (r : Fin 3) : M.mem (ξ r) Y := Fin.cases hxY (Fin.cases hyY (fun _ => hzY)) r
    obtain_dep ⟨B, ob, t, atB, rel, _⟩ := localTest ξ inY
    exact (rel 2 0).mp ((ob.mem ((atB 0).mpr hx)).transitive (t 1) ((rel 1 0).mpr hy) (t 2) ((rel 2 1).mpr hz))
  · intro x hx y hy
    obtain_dep ⟨B, ob, t, atB, rel, eq⟩ := localTest (Fin.cases x (fun _ : Fin 1 => y))
      (Fin.cases (iso.transitive d hd x hx) (fun _ => iso.transitive d hd y hy))
    exact (ob.wellOrder.linear.compare (t 0) ((atB 0).mpr hx) (t 1) ((atB 1).mpr hy)).imp
      (fun e => eq 0 1 (Z.1.eq_of_same_members _ _ e)) (Or.imp (rel 0 1).mp (rel 1 0).mp)

end YesMetaZFC.SetTheory.InnerModel

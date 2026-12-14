import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderClosure

/-! # 带测度截面的扩张及闭性
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X U δ Y V j A G T F : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_present_d.cut_family_l {L D W p g} (hw : M.IsOmega ω)
    (ok : M.IsOrdinal κ) (pres : Dj_present_d k ω κ L U δ D W p A)
    (pool : Dj_pool_d k ω κ A G) (gg : M.mem g G) :
    ∃ h, M.mem h G ∧ ∀ i x y, Rd_entry_d i x g → Rd_entry_d i y h → Ra_cut_d W x y := by
  obtain ⟨m, level, cd, cw, _, ran⟩ := pres.base_l Z
  obtain_dep ⟨_, _, _, _, src, dst, j'⟩ := m.graph
  obtain_dep ⟨_, oa, ll⟩ := m.level
  obtain ⟨fg, cg⟩ := (pool _).mp gg
  have cut i x (ix : Rd_entry_d i x g) : ∃ y, M.mem y A ∧ Ra_cut_d W x y := by
    obtain_dep ⟨u, ux⟩ := (ran x).mp (fg.bound_l ix).2
    obtain_dep ⟨v, cv⟩ := ra_cut_exists_l k U u
    have vl := (ja_value_closed_l K oa ll).2 u (j'.inject.1.input_mem_of_pairMember ux) v cv
    obtain_dep ⟨y, _, vy⟩ := j'.inject.1.2.2 v vl
    exact ⟨y, (ran y).mpr ⟨v, vy⟩,
      (j'.cut_l I k src dst (ja_value_trans_l K ll) m.trans ux vy).mp cv⟩
  have sub : M.MemberSubset A D := fun y ya => ((ran y).mp ya).elim fun _ xy =>
    j'.inject.1.output_mem_of_pairMember xy
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2)
      (.conj (rd_entry0_m (.bound 2) .newest (.bound 4)) (ra_cut_m (.bound 5) .newest (.bound 1)))
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (ra_cut_delta_l ..)) }
  let ρ : Env M 3 := ⟨Fin.cases D (Fin.cases g (fun _ => W)), fun _ => D⟩
  have read i y : φ.denote ρ i y ↔ ∃ x, M.mem x D ∧ Rd_entry_d i x g ∧ Ra_cut_d W x y := by
    simp only [φ, schema_read, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1, ra_cut_sat_l]
    rfl
  have sat {i x y} (ix : Rd_entry_d i x g) (h : φ.denote ρ i y) : Ra_cut_d W x y := by
    obtain_dep ⟨v, _, iv, val⟩ := (read i y).mp h
    exact (fn0_function_l k fg).1.2 i v x iv ix ▸ val
  obtain_dep ⟨h, ch, fh, spec⟩ := (dj_core_ordinal_l Z (ω := ω) κ ok).graph_l Z hw cd φ ρ
    (Fin.cases cd (Fin.cases cg (fun _ => cw))) (by
      intro i ik
      obtain_dep ⟨x, xa, ix⟩ := fg.2.1 i ik
      obtain_dep ⟨y, ya, val⟩ := cut i x ix
      exact ⟨y, sub y ya, (read i y).mpr ⟨x, sub x xa, ix, val⟩⟩) (by
      intro i ik _ _ _ _ hi hj
      obtain_dep ⟨_, _, ix⟩ := fg.2.1 i ik
      exact ra_cut_unique_l Z.1 (sat ix hi) (sat ix hj))
  refine ⟨h, (pool h).mpr ⟨fh.retarget_l ?_, ch⟩, fun i _ y ix iy => sat ix (spec i y iy)⟩
  intro i y iy
  obtain_dep ⟨_, _, ix⟩ := fg.2.1 i (fh.bound_l iy).1
  obtain_dep ⟨_, va, val⟩ := cut i _ ix
  exact ra_cut_unique_l Z.1 val (sat ix (spec i y iy)) ▸ va

namespace Dj_extension_d
variable (s : Dj_extension_d k ω κ X U δ Y V j A G T F)
  {Q L D W p : M.Domain} (pool : Dj_pool_d k ω κ A G) (sq : M.IsCartesianProduct I Q κ κ)
  (full : ∀ R, M.MemberSubset R Q → Dj_core_d k ω R → M.mem R X)
  (choice : Dj_choice_d κ X G) (origin : ∀ a, M.mem a U → M.MemberSubset a κ)
  (target : ∀ a, M.mem a V → M.MemberSubset a δ) (pres : Dj_present_d k ω κ L U δ D W p A)
include s pool sq full choice origin target pres

/-- 若同坐标的两个代表逐点给出谓词截面，坍塌后仍是截面。 -/
theoremₛ cut_l {ξ f g x y} (xd : M.mem ξ δ) (fg : M.mem f G) (gg)
    (fx : Dj_realize_d F f ξ x) (gy : Dj_realize_d F g ξ y)
    (pt : Dj_at_seed_d j ξ fun i => ∀ a b, Rd_entry_d i a f → Rd_entry_d i b g → Ra_cut_d W a b) :
    Ra_cut_d V x y := by
  let t : Dj_term_m G δ := ⟨f, ξ, fg, xd⟩
  let u : Dj_term_m G δ := ⟨g, ξ, gg, xd⟩
  have check z (zt : M.mem z T) : M.mem z y ↔ M.mem z x ∧ M.mem z V := by
    obtain_dep ⟨w, wz⟩ := s.onto_l Z zt
    obtain_dep ⟨η, l, r, yd, xl, wr⟩ := s.directed_l Z s.omega s.limit xd w.index
    obtain_dep ⟨a, ag, fa⟩ := s.reduce_l Z (x := t) s.project xl
    obtain_dep ⟨b, bg, gb⟩ := s.reduce_l Z (x := u) s.project xl
    obtain_dep ⟨c, cg, wc, cz⟩ := s.reindex_l Z yd w.index wr w.member wz
    have left := s.truth_l Z (x := w) (y := t) yd wr xl (s.member _ _ w.member fg) wc fa
    have right := s.truth_l Z (x := w) (y := u) yd wr xl (s.member _ _ w.member gg) wc gb
    have measure := s.measure_l Z pool sq full choice origin target pres (x := ⟨c, η, cg, yd⟩) cz
    obtain_dep ⟨i, ⟨v, iv, val⟩, he, hp, hm⟩ :=
      s.realize_l Z (s.pull_l Z yd xl pt) (s.inter_l Z left (s.inter_l Z right measure))
    obtain_dep ⟨x', _, vx⟩ := (s.functions _ fg).2.1 v (xl.1.bound_l iv).2
    obtain_dep ⟨y', _, vy⟩ := (s.functions _ gg).2.1 v (xl.1.bound_l iv).2
    obtain_dep ⟨z', _, iz⟩ := wc.1.2.1 i (xl.1.bound_l iv).1
    have ix := (fa.value_l xl.1 (s.functions _ fg) iv).mpr vx
    have iy := (gb.value_l xl.1 (s.functions _ gg) iv).mpr vy
    rw [s.member_l Z (y := u) wz gy, s.member_l Z (y := t) wz fx, ← he z' x' iz ix, ← hp z' y' iz iy,
      ← hm z' iz]
    exact ra_cut_iff_l.mp (val x' y' vx vy) z'
  refine ra_cut_iff_l.mpr fun z => ⟨fun zy => ?_, fun h => ?_⟩
  · exact (check z (s.trans_l Z y (s.bound_l Z (x := u) gy) z zy)).mp zy
  · exact (check z (s.trans_l Z x (s.bound_l Z (x := t) fx) z h.1)).mpr h

theoremₛ closed_l : Ra_closed_d V T := by
  refine ⟨s.rud_l Z pres pool choice, ?_⟩
  intro x xt y cut
  obtain_dep ⟨t, tx⟩ := s.onto_l Z xt
  obtain_dep ⟨g, gg, all⟩ := pres.cut_family_l Z s.omega s.limit.1 pool t.member
  obtain_dep ⟨v, vt, gv⟩ := s.value_l Z ⟨g, t.pt, gg, t.index⟩
  have val := s.cut_l Z pool sq full choice origin target pres t.index t.member gg tx gv
    ((s.principal_l Z t.index).mono_l fun i _ => all i)
  exact ra_cut_unique_l Z.1 val cut ▸ vt

end Dj_extension_d

end YesMetaZFC.SetTheory.InnerModel

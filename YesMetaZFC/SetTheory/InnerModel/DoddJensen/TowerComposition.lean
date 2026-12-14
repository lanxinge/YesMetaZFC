import YesMetaZFC.SetTheory.InnerModel.DoddJensen.TowerChoice

/-! # 共同坐标上的存在投影律
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ L U δ V j X Y H : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Dj_tower_d
variable (t : Dj_tower_d k ω κ L U δ V j X Y H)
include t

variable {a b : Dj_node_m ω H}

theoremₛ decide_l {ξ f g P} (xd : M.mem ξ δ) (fg : M.mem f a.G) (gg : M.mem g a.G) (cp : Dj_core_d k ω P) :
    Dj_at_seed_d j ξ (fun i => ∃ x y, Rd_entry_d i x f ∧ Rd_entry_d i y g ∧ Rd_entry_d x y P) ∨
    Dj_at_seed_d j ξ (fun i => ¬ ∃ x y, Rd_entry_d i x f ∧ Rd_entry_d i y g ∧ Rd_entry_d x y P) := by
  obtain ⟨ff, cf⟩ := (t.pool_l Z a f).mp fg
  obtain ⟨gf, cg⟩ := (t.pool_l Z a g).mp gg
  have cd := ((t.present_l Z a).base_l Z).2.2.1
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 2)
      (.conj (rd_entry0_m (.bound 2) (.bound 1) (.bound 4))
        (.conj (rd_entry0_m (.bound 2) .newest (.bound 5)) (rd_entry0_m (.bound 1) .newest (.bound 6)))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))) }
  let ρ : Env M 4 := ⟨Fin.cases a.D (Fin.cases f (Fin.cases g (fun _ => P))), fun _ => δ⟩
  obtain_dep ⟨T, ct, sep⟩ := (dj_core_ordinal_l Z (ω := ω) κ t.limit.1).sep_l Z t.omega φ ρ
    (Fin.cases cd (Fin.cases cf (Fin.cases cg (fun _ => cp))))
  apply t.root.dichotomy_l Z xd (t.power T (fun i hi => ((sep i).mp hi).1) ct)
  intro i
  refine (sep i).trans (and_congr_right fun _ => ?_)
  simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1]
  exact ⟨fun ⟨x, _, y, _, h⟩ => ⟨x, y, h⟩, fun ⟨x, y, ix, iy, h⟩ =>
    ⟨x, t.range_l Z a x (ff.bound_l ix).2, y, t.range_l Z a y (gf.bound_l iy).2, ix, iy, h⟩⟩

def Dj_composite_d (D R S P : M.Domain) : Prop :=
  ∀ x, M.mem x D → ∀ y, M.mem y D → (Rd_entry_d x y P ↔ Dj_middle_d D R S x y)

/-- 原坐标不一定承载新见证。把三项拉回同一更强坐标即可排除原坐标上的否定。
反方向用 K 内统一的最小见证函数，不需要变换坐标。 -/
theoremₛ composition_l {R S R' S' P Q} (ab : M.SuccessorOf b.i a.i)
    (cr : Dj_core_d k ω R) (cs : Dj_core_d k ω S) (cp)
    (mins : Dj_minima_d k ω a.D a.A R S)
    (src : Dj_composite_d a.D R S P) (dst : Dj_composite_d b.D R' S' Q)
    (l : Dj_law_d δ j a.G a.F R R') (r : Dj_law_d δ j a.G a.F S S') :
    Dj_law_d δ j a.G a.F P Q := by
  have s := (t.step a b ab).ext
  have sub := t.range_l Z a
  intro ξ xd f fg g gg u v fu gv
  have ff := s.functions f fg
  have gf := s.functions g gg
  have ud := s.bound_l Z (x := ⟨f, ξ, fg, xd⟩) fu
  have vd := s.bound_l Z (x := ⟨g, ξ, gg, xd⟩) gv
  by_cases uv : Rd_entry_d u v Q
  · obtain_dep ⟨z, zd, uz, zv⟩ := (dst u ud v vd).mp uv
    obtain_dep ⟨h, hz⟩ := s.onto_l Z zd
    suffices hit : Dj_at_seed_d j ξ (fun i => ∃ x y, Rd_entry_d i x f ∧ Rd_entry_d i y g ∧ Rd_entry_d x y P) by
      refine hit.mono_l ?_
      rintro i ⟨x, y, ix, iy, xy⟩ x' y' ix' iy'
      exact iff_of_true ((fn0_function_l k ff).1.2 i x x' ix ix' ▸
        (fn0_function_l k gf).1.2 i y y' iy iy' ▸ xy) uv
    apply (t.decide_l Z xd fg gg cp).resolve_right
    intro no
    obtain_dep ⟨η, p, q, yd, xp, hq⟩ := s.directed_l Z t.omega t.limit xd h.index
    obtain_dep ⟨f', f'g, pf, f'u⟩ := s.reindex_l Z yd xd xp fg fu
    obtain_dep ⟨g', g'g, pg, g'v⟩ := s.reindex_l Z yd xd xp gg gv
    obtain_dep ⟨h', h'g, _, h'z⟩ := s.reindex_l Z yd h.index hq h.member hz
    obtain_dep ⟨i, ⟨d, id', miss⟩, left, right⟩ := s.realize_l Z (s.pull_l Z yd xp no)
      (s.inter_l Z (l.at_l yd f'g h'g f'u h'z) (r.at_l yd h'g g'g h'z g'v))
    have ik := (xp.1.bound_l id').1
    obtain_dep ⟨x, xa, ix⟩ := pf.1.2.1 i ik
    obtain_dep ⟨y, ya, iy⟩ := pg.1.2.1 i ik
    obtain_dep ⟨w, wa, iw⟩ := (s.functions _ h'g).2.1 i ik
    exact miss ⟨x, y, (pf.value_l xp.1 ff id').mp ix, (pg.value_l xp.1 gf id').mp iy,
      (src x (sub x xa) y (sub y ya)).mpr ⟨w, sub w wa, (left x w ix iw).mpr uz, (right w y iw iy).mpr zv⟩⟩
  · obtain_dep ⟨h, hg, pick⟩ := t.select_l Z cr cs mins fg gg
    obtain_dep ⟨z, zd, hz⟩ := s.value_l Z ⟨h, ξ, hg, xd⟩
    refine (s.inter_l Z (l.at_l xd fg hg fu hz) (r.at_l xd hg gg hz gv)).mono_l ?_
    intro i hit x y ix iy
    refine iff_of_false (fun xy => ?_) uv
    obtain_dep ⟨w, _, iw⟩ := (s.functions _ hg).2.1 i (ff.bound_l ix).1
    have mid := (src x (sub _ (ff.bound_l ix).2) y (sub _ (gf.bound_l iy).2)).mp xy
    obtain ⟨xw, wy⟩ := pick i x y w ix iy iw mid
    exact uv ((dst u ud v vd).mpr ⟨z, zd, (hit.1 x w ix iw).mp xw, (hit.2 w y iw iy).mp wy⟩)

end Dj_tower_d

end YesMetaZFC.SetTheory.InnerModel

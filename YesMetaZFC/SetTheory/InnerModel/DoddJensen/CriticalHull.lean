import YesMetaZFC.SetTheory.InnerModel.DoddJensen.WeakMouse
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerPower
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreUniverse
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureShift

/-! # 由整个临界点生成的层仍在核心模型中

允许生成界等于临界点。先把临界点迭代到更高处，在目标层里原来的
序数就是真正的低参数。由目标壳的传递坍塌同时恢复原载体和测度迹。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω κ X U : M.Domain}

theorem Dj_iterable_d.critical_hull_l {ν L T p : M.Domain} (hw : M.IsOmega ω)
    (it : Dj_iterable_d k κ X U) (ux : M.MemberSubset U X)
    (on' : M.IsOrdinal ν) (order : Ra_order_value_d U ν X L)
    (seed : ∀ x, M.mem x T ↔ M.mem x κ ∨ x = p) (hull : Ra_sw_hull_d k ω U X L T X) :
    ∃ s, Dj_mouse_code_d k ω s ∧ Dj_mouse_construct_d s X ∧ Dj_mouse_construct_d s U := by
  have st := it.stage_l Z
  obtain_dep ⟨a, oa, lx⟩ := st.level
  obtain_dep ⟨δ, Y, V, _, _, kd, lim, move, _, _⟩ := dj_compare_l Z st.ordinal it it
  have dest := move.iterable_l Z it
  obtain_dep ⟨α, L', Q, G, D, P, d, S, suc, rec', sd⟩ := move
  have h := (dj_history0_iff_l k).mp rec'
  obtain_dep ⟨o, zero⟩ := KP.exists_empty k
  obtain_dep ⟨c, R, so⟩ := h.root_at_l ⟨δ, suc.predecessor_mem⟩ zero
  have od := lim.1.empty_mem_of_nonempty k lim.2.1 zero
  obtain_dep ⟨f, leg⟩ := h.map_l (h.diagram.order.ordinal.transitive δ suc.predecessor_mem o od)
    suc.predecessor_mem (.inr od)
  have src := (h.trace_model_l Z ux so).2
  have dst := (h.trace_model_l Z ux sd).2
  have m := (h.elementary_l Z).arrows o δ f c X U R d Y V S leg so.2.2.1 sd.2.2.1 src dst
  have fix i (ik : M.mem i κ) := h.fixed_l Z leg so.1 ik
  have px := hull.1 p ((seed p).mpr (.inr rfl))
  obtain_dep ⟨q, qy, pq⟩ := m.inject.1.2.2 p px
  obtain_dep ⟨b, ob, ly⟩ := (dest.stage_l Z).level
  obtain_dep ⟨β, J, oβ, ord⟩ := ja_order_rep_l Z ob ly
  obtain_dep ⟨T', add⟩ := KP.exists_insert k κ q
  have seeds y : M.mem y T' ↔ ∃ x, M.mem x T ∧ Rd_entry_d x y f := by
    refine (add y).trans ⟨?_, ?_⟩
    · rintro (lo | rfl)
      · exact ⟨y, (seed y).mpr (.inl lo), fix y lo⟩
      · exact ⟨p, (seed p).mpr (.inr rfl), pq⟩
    · rintro ⟨x, xt, xy⟩
      rcases (seed x).mp xt with lo | rfl
      · exact .inl (m.inject.1.1.2 x x y (fix x lo) xy ▸ lo)
      · exact .inr (m.inject.1.1.2 _ y q xy pq)
  obtain_dep ⟨H, big, im⟩ := hull.image_l Z hw oa lx ob ly on' order oβ ord src dst m seeds
  have g := m.s0_l I
  obtain_dep ⟨A, F, ran, iso, inv⟩ := g.range_collapse_l Z src dst
  have eq : A = H := Z.1.eq_of_same_members A H fun y => (ran y).trans
    ((exists_congr fun _ => ⟨fun e => ⟨m.inject.1.input_mem_of_pairMember e, e⟩, And.right⟩).trans (im y).symm)
  subst A
  refine dest.hull_collapse_l Z hw dst.2.1 kd qy oβ ord add big (ja_value_trans_l K lx) iso ?_
  intro x
  constructor
  · intro xu
    obtain_dep ⟨y, _, xy⟩ := m.inject.1.2.2 x (ux x xu)
    exact ⟨y, (g.pred_l k src dst xy).mp xu, (inv x y).mpr xy⟩
  · rintro ⟨y, yv, yx⟩
    exact (g.pred_l k src dst ((inv x y).mp yx)).mpr yv

/-- 同一可迭代层在临界点上的所有子集都在 K，不要求该层由低序数生成。 -/
theorem Dj_iterable_d.subset_core_l {x : M.Domain} (hw : M.IsOmega ω) (it : Dj_iterable_d k κ X U)
    (xx : M.mem x X) (sub : M.MemberSubset x κ) : Dj_core_d k ω x := by
  have ok := (it.stage_l Z).ordinal
  obtain_dep ⟨_, Y, _, _, _, kd, _, move, _, _⟩ := dj_compare_l Z ok it it
  obtain_dep ⟨d, B, W, m, _, xb, _⟩ := (move.iterable_l Z it).ordinal_subset_mouse_l Z hw kd
    ((move.subsets_l Z sub).mp xx) sub
  obtain_dep ⟨s, code⟩ := pc_triple_exists_l k d B W
  exact dj_core_of_single_l Z (.inr ⟨s, ⟨d, B, W, code, m⟩,
    (Dj_mouse_construct_d.coordinates_l Z code).2.1.transitive_l Z xb⟩)

end YesMetaZFC.SetTheory.InnerModel

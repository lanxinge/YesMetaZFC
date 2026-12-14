import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRetarget
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLowClosure

/-! # 短函数封闭初段的超幂复制满射
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {D X U Y : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

/-- 把代表函数在界外的值替换成界内元素，在测度一集上不改变代表。 -/
private theoremₛ dj_bound_rep_l {f}
    (st : Dj_stage_d D X U) (yx : M.mem Y X) (dy : M.mem D Y)
    (fx : M.mem f X) (fn : Fn0_d D X f)
    (large : Dj_large_d U (fun i => ∃ v, M.mem v Y ∧ Rd_entry_d i v f)) :
    ∃ g, M.mem g X ∧ Fn0_d D Y g ∧ Rp_eq_d X U f g := by
  obtain_dep ⟨a, oa, lx⟩ := st.level
  obtain_dep ⟨g, gx, fg, keep⟩ := ja_retarget_l Z oa lx st.index yx ⟨D, dy⟩ fx fn
  obtain_dep ⟨A, au, hit⟩ := large
  refine ⟨g, gx, fg, A, au, fun i ia => ?_⟩
  obtain_dep ⟨w, wy, iw⟩ := hit i ia
  exact ⟨w, (fn.bound_l iw).2, iw, keep i (fn.bound_l iw).1 w wy iw⟩

/-- 初段中已经有新的代表，故复制箭头打满大超幂中原初段的像。 -/
theoremₛ Dj_succ_copy_d.covers_l {B Y' X' j q δ U' i T}
    (st yx dy)
    (closed : Dj_low_closed_d D Y X) (fixed : ∀ x, M.mem x Y → Rd_entry_d x x j)
    (copy : Dj_succ_copy_d D Y B Y' D X U X' j q) (next : Dj_succ_d D X U δ X' U' i)
    (yt : Rd_entry_d Y T i) : ∀ y, M.mem y T → ∃ x, Rd_entry_d x y q := by
  obtain_dep ⟨a, oa, lx⟩ := st.level
  obtain_dep ⟨p₀, F₀, p, F, src, dst, _, read⟩ := copy
  obtain_dep ⟨_, _, G₀, _, _, raw₀, iso₀⟩ := src
  obtain_dep ⟨_, _, _, _, _, raw, iso⟩ := dst
  obtain_dep ⟨_, _, _, _, _, _, _, r, s, _, fn', _, const⟩ := next
  obtain ⟨_, _, _, rfl, rfl, rfl⟩ := raw.unique_l k r
  obtain rfl := iso.graph_unique_l Z s
  have m := (rp_model0_iff_l k).mp r.2.2.2
  have n := (rp_model0_iff_l k).mp raw₀.2.2.2
  intro y hy
  obtain_dep ⟨f, fg, rep⟩ := dj_real_rep_exists_l Z m.map s (s.transitive T
    (fn'.bound_l yt).2 y hy)
  obtain ⟨fx, fn⟩ := (r.2.2.1 f).mp fg
  have large := (dj_real_mem_const_l Z oa lx st.index st.ultra r.2.2.1 m r.2.1 s rep
    ((const Y T).mp yt).2).mp hy
  obtain_dep ⟨g, gx, gn, eq⟩ := dj_bound_rep_l Z st yx dy fx fn large
  have gy := closed g gx (.inr gn)
  obtain_dep ⟨A, _, ga⟩ := m.map.projection.2.2 g
    ((r.2.2.1 g).mpr ⟨gx, gn.mono_target_l (ja_value_trans_l K lx Y yx)⟩)
  obtain_dep ⟨B', fb, by'⟩ := rep
  have ba := (rp_kernel_l I Z.1 st.ultra.base m.map fb ga).mpr eq
  obtain_dep ⟨C, cc, gc⟩ := n.map.projection.2.2 g ((raw₀.2.2.1 g).mpr ⟨gy, gn⟩)
  obtain_dep ⟨x, _, cx⟩ := iso₀.function.2.1 C cc
  exact ⟨x, (read x y).mpr ⟨g, g, ⟨C, gc, cx⟩, fixed g gy, A, ga, ba ▸ by'⟩⟩

end YesMetaZFC.SetTheory.InnerModel

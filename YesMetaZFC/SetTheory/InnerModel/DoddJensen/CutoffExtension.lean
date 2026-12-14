import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderPresentation
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CutoffPlacement

/-! # 从覆盖反例的实际历史构造外部函数扩张
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω U V b Y : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l


/-- 底层的迭代决定支撑。上层的表示只用于取像内代表，二者不必是同一张图。 -/
theoremₛ Dj_cutoff_d.extension_l {d} {δ T W' j X L P σ i A G H F}
    (wk : M.mem ω d.val) (card : D.IsCardinal J d)
    (cut : Dj_cutoff_d k ω d.val U V b Y)
    (leg : Dj_leg_d k d.val Y V δ T W' j)
    (present : Dj_present_d k ω d.val X V σ L P i A)
    (pool : Dj_pool_d k ω d.val A G) (raw : Dj_ext_raw_d k d.val δ j G H F) :
    Dj_extension_d k ω d.val Y V δ T W' j A G H F := by
  have st := cut.iterable.stage_l Z
  have ok := st.ordinal
  have base := (leg.base_l Z (fun x xv => (cut.trace.1 x xv).1)).1
  obtain ⟨s, ll, cl, cp, _, ran⟩ := present.base_l Z
  have al : M.MemberSubset A L := fun y ya => ((ran y).mp ya).elim fun _ xy =>
    (s.inject_l Z).1.output_mem_of_pairMember xy
  obtainₛ Q, sq := ⟪d.val ×ₖ d.val⟫
  have ext := pool.extender_l Z hw st.limit_l base sq
    (fun R rq => (cut.relation_l C hw wk card sq rq).mpr) cl al
  have proj := pool.reindex_l Z hw ok cl al (fun _ => cut.inner_l C)
  have dist := s.distinguish_l Z hw ll cl cp ok ran pool
  exact ⟨ext, proj, dist, raw⟩

theoremₛ Dj_cutoff_d.extend_l ..
    (wk card cut) (cc : Dj_cc_d ω d.val V)
    (leg present) :
    ∃ G H F, Dj_pool_d k ω d.val A G ∧ Dj_extension_d k ω d.val Y V δ T W' j A G H F := by
  obtain_dep ⟨G, pool⟩ := dj_pool_exists_l Z ω d.val A
  have root := leg
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, hist, zero, first, last, map⟩ := leg
  obtain_dep ⟨H, F, raw⟩ := ((dj_history0_iff_l k).mp hist).external_map_l C hw zero first last map
    cc (fun g hg => ((pool g).mp hg).1)
  exact ⟨G, H, F, pool, cut.extension_l C hw wk card root present pool raw⟩

end YesMetaZFC.SetTheory.InnerModel

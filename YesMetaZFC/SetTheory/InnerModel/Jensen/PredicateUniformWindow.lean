import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeOrder
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformCheck

/-! # 由低码取得有序核验域
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R S d f i a b A V n v α β B U σ κ K : M.Domain}

variable (k : M.Models KP) in
set_predicate Rk_domain_d / rk_domain_m (ω V κ) in M using k :=
  ⟪rd_closed_sat_l(V) ∧ ω ⊆ V ∧ ∀ i ∈ V, KP.ord0_sat_l(i) → i ∈ κ⟫

theoremₛ rk_domain_delta_l {n} (ω V κ : Term n) : (rk_domain_m ω V κ).IsDelta0 :=
  .conj (rd_step_delta_l ..) (.conj (.atom ..) (.forallMem _ (.imp (KP.ord0_delta_l ..) (.mem ..))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 任何低码都落在一个真正的构造序初段。取它的序数高度作编号界，
同时保证其中出现的查询界严格低于当前投射。 -/
theoremₛ rk_domain_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (lim : M.IsLimitOrdinal β) (lu : Ja_value_d A β U) (ht : Ra_height_d σ U)
    (ux : M.MemberSubset U X) (au : M.mem a U) :
    ∃ V S κ f, M.mem V X ∧ M.mem S X ∧ M.mem κ σ ∧ M.mem f X ∧ M.mem a V ∧
      Rs_segment_d A V S ∧ Rk_domain_d ω V κ ∧ Co_inj0_d V κ f := by
  haveₛ⟨b,bb,V,lv,av⟩ := (ja_limit_l K lim lu _).mp au
  have ob := lim.1.mem bb
  have vu := ja_value_mem_l K bb lv lu
  have vx := ux _ vu
  haveₛ⟨κ,ku,hv⟩ := ja_ordinal_part_l Z lim.1 lu vu
  have height : Ra_height_d κ V := hv
  have lk := height.nonempty_limit_l Z ob lv av
  haveₛ⟨f,fx,inj⟩ := ja_level_number_l Z hw ob lv lk height oa lx vx
  haveₛ⟨d,S,od,ord⟩ := ja_order_rep_l Z ob lv
  have seg : Rs_segment_d A V S := ⟨d,od,ord⟩
  refine ⟨V,S,κ,f,vx,seg.mem_l Z oa lx vx,(ht _).mpr ⟨ku,lk.1⟩,fx,av,seg,
    ⟨(ja_value_closed_l K ob lv).1,ja_nat_subset_l Z hw lv av,?_⟩,(co_inj0_iff_l k).mpr inj⟩
  exact fun i iv oi => (height i).mpr ⟨iv,oi⟩

theoremₛ rk_window_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (hs : Spred_d I c X B R)
    (old : Rs_def_d hs (n := 2) (fun v => Ra_cut_d A (v 0) (v 1))) (wx : M.mem ω X) :
    Rs_def_d hs (n := 3) (fun v => Rs_segment_d A (v 0) (v 1) ∧ Rk_domain_d ω (v 0) (v 2)) := by
  have cap : Rs_def_d hs (n := 3) (fun v => Rk_domain_d ω (v 0) (v 2)) :=
    rs_delta_l Z hs (ja_value_trans_l K lx) envₛ[ω] (by rowₛ)
      (set! (V _ b ω) ⟪⌜rk_domain_m⌝ₚ(ω,V,b)⟫)
      (rk_domain_delta_l ..) (by closedₛ) (fun _ => rk_domain_sat_l k ..)
  exact ((rs_segment_l Z oa lx hs old).reindex_l Fin.castSucc).and_l cap

end YesMetaZFC.SetTheory.InnerModel

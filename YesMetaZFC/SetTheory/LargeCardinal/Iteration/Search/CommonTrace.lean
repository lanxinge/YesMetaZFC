import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.StableSuccessor

/-! # 每个晚站的谓词截面都回到共同载体
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S d γ f P i x b r δ A V z h H D α β : M.Domain}
variable {μ E B B' Q T U W G θ K O C : M.Domain}

variable (k₀ : M.Models KP) in
/-- 同一后继层 H 上的实际谓词截面。集合 D 属于本站，且用 D 本身
作谓词时仍计算出同一层。 -/
set_predicate Itv_slice_d / itv_slice_m (O P i θ H D) in M using k₀,k₀.1 :=
  ⟪∃ b W S, rd_entry0_sat_l(i,b,O) ∧ kpair0_sat_l(b,W,S) ∧ Ra_card_d(θ,W) ∧
    H ∈ W ∧ D ∈ W ∧ InnerModel.ja_value_sat_l(D,θ,H) ∧
    ∀ x, x ∈ D ↔ x ∈ H ∧ rd_entry0_sat_l(i,x,P)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (sel : Itp_selected_parent_d ω α T O G R)
include sel
variable (ordered : Itp_length_order_d O R)
include ordered
variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include root lim lx acc
variable (empty : ∀ x, ¬ M.mem x z) (pred : Itp_predicate_d α z O G A P)
include empty pred
variable (branch : It_branch_d α T B) (other : It_branch_d α T B') (diff : B ≠ B')
    (all : Itp_delta_d R δ)
include branch other diff all
local_alias "K" => ZF.models_kpi_l Z

/-- 截面不仅在晚站中成集，还属于共同载体。用高于 θ 的稳定点 μ
给 H 编号，先证明截面在本站遗传大小至多 μ，再把这件事送回稳定站。 -/
theoremₛ Itv_stable_d.slice_l (sv : Itv_stable_d ω T O G R δ d V)
    (sm : Itv_stable_d ω T O G R δ μ U) (tm : M.mem θ μ)
    (hit : Itp_reach_d ω T O G R r μ) (ri : M.mem r i)
    (level : Ek_level_d ω C d θ H) (eq : ∀ x, M.mem x H ↔ Ra_hered_d d V x)
    (common : Itv_common_d ω T O G R δ C) (ia : M.mem i α) :
    ∃ D, M.mem D C ∧ Itv_slice_d O P i θ H D := by
  haveₛ⟨b,bi⟩ := (tree.diagram.model_domain _).mp ia
  haveₛ⟨W,S,_,mw,src⟩ := (tree.sources _ _ bi).mem_l Z (models _ _ bi)
  have cm := sm.later_card_l CM tree models sel ordered hit ri bi mw.1.1
  have dm := cm.2.1.transitive _ tm _ level.lt
  haveₛ⟨E,γ,node,og,lw,ct,hw,lh⟩ := sv.same_level_l CM tree models sel ordered root lim lx acc
    empty pred branch other diff all sm dm hit ri level eq bi mw.1.1
  haveₛ⟨D,cut⟩ := ra_cut_exists_l k E H
  have dw := (ja_value_closed_l K og lw).2 _ hw _ cut
  have lm := cm.limit_l Z tree.omega og lw sm.2.2.1
  haveₛ⟨_,source⟩ := src.rebase_l cm.1 (cm.2.1.transitive _ sm.2.2.1)
    (sc_ordinal_small_l Z tree.omega src.transitive mw src.theory cm.1 cm.2.1)
  haveₛ⟨f,fw,inj⟩ := ja_level_number_l Z tree.omega level.limit.1 lh level.limit level.height og lw hw
  have num : M.IsSetInjectionFromTo I f H μ :=
    ⟨inj.1.mono_target_l I (cm.2.1.transitive _ tm),inj.2⟩
  have small := source.hered_l Z lm hw level.transitive fw num dw fun _ h => (cut.1 _ h).1
  have back := sm.later_hered_l CM tree models sel ordered root lim lx acc
    branch other diff all hit ri bi mw.1.1 D
  refine ⟨D,(common D).mpr ⟨μ,U,sm,back.mpr small⟩,b,W,S,bi,mw.1.1,ct,hw,dw,
    ja_value_trace_l K level.limit.1 lh cut,?_⟩
  intro x
  exact (ra_cut_iff_l.mp cut x).trans (and_congr_right fun xh =>
    (node.label_l k (src.transitive _ hw _ xh)).symm)

end YesMetaZFC.SetTheory.LargeCardinal

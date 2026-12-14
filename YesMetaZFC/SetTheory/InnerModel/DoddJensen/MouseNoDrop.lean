import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseCopyOrder
import YesMetaZFC.SetTheory.Ord.CardinalTail

/-! # 同一鼠模型的比较层不能映进自己的严格初段

在 θ 以外的正则基数处同步比较。去掉初始 θ 步的尾列仍有原长度，
因此复制图的源恰是尾迭代的终点。严格初段保持给出的序数缺口与复制图不相容。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z
variable {ω θ F D X U a ρ p ν : M.Domain} (hw : M.IsOmega ω) (tn : M.mem θ ν)
  (reg : M.IsRegularCardinal I ν) (m : Dj_mouse1_d k ω D X U) (key : Dj_key_d k ω θ F D X U a ρ p)

include tn reg m key in
theoremₛ Dj_key_d.no_initial_l {Y V f}
    (it : Dj_iterable_d k θ Y V) (vy : M.MemberSubset V Y)
    (emb : Spred_s1_emb_d I X U Y V f) (dt : Rd_entry_d D θ f)
    {b} (ob : M.IsOrdinal b) (ly : Ja_value_d F b Y) (cut : Ra_cut_d F Y V) :
    ¬ M.mem b a := by
  intro ba
  obtain_dep ⟨α, L, Q, G, R, W, suc, h⟩ := m.2.1.at_l reg.isCardinal.1
  have ni := suc.predecessor_mem
  have ti := (suc θ).mpr (.inl tn)
  obtain_dep ⟨_, z, _, T, A, _, _, _, zero, _, at', _, ct, lt⟩ := key.read_in_l Z h ti
  have init := dj_initial_of_cut_l Z ob key.1 (key.1.transitive b ba) ly lt cut ct
  have yt := ja_value_mem_l K₀ ba ly lt
  have ne : Y ≠ T := fun eq => KP.mem_irrefl_d k T (Eq.mp (congrArg (fun t => M.mem t T) eq) yt)
  obtain_dep ⟨e, re, nn⟩ := ot_cardinal_tail_l I Z reg tn suc
  obtain_dep ⟨_, _, _, _, _, tail', tailMap⟩ := h.tail_l Z re at'
  obtain_dep ⟨_, S, _, _, _, end'⟩ := h.at_l ni
  obtain_dep ⟨l, q, g, r, w, hist⟩ := it α h.diagram.order.ordinal
  have h' := (dj_history0_iff_l k).mp hist
  obtain_dep ⟨_, B, _, _, _, last⟩ := h'.at_l ni
  obtain_dep ⟨ξ, oξ, ξs, miss⟩ :=
    dj_initial_strict_iterates_l Z h' tail' init ne last ((tailMap.at_l nn).mpr end')
  have zn := reg.isCardinal.1.empty_mem_of_nonempty k ⟨θ, tn⟩ zero
  have zi := (suc z).mpr (.inl zn)
  obtain_dep ⟨_, ij⟩ := h.map_l zi ni (.inr zn)
  obtain_dep ⟨_, ij'⟩ := h'.map_l zi ni (.inr zn)
  obtain_dep ⟨j, _, sx, sy, cp⟩ := h.copy_leg_l Z h' m.2.2.1 vy emb dt zero ij ij' end' last
  obtain_dep ⟨_, _, ls⟩ := (h.stages _ _ _ _ _ _ end').1.level
  obtain_dep ⟨_, _, lb⟩ := (h'.stages _ _ _ _ _ _ last).1.level
  have tb := ja_value_trans_l K₀ lb
  obtain_dep ⟨v, vb, xv⟩ := cp.inject.1.2.2 ξ ξs
  rcases cp.ordinal_progress_l Z sx sy (ja_value_trans_l K₀ ls) tb oξ xv with eq | lt
  · exact miss (eq.symm ▸ vb)
  · balance [miss, tb]

include hw tn reg m key in
/-- 任取把临界点送到 θ 的嵌入。标准参数在该图下的像不早于规范迭代像。 -/
theoremₛ Dj_key_d.no_parameter_l {Y V f u q}
    (lev : Ja_value_d F a Y) (cut emb dt)
    (std : Dj_std1_d k ω D X U ρ u) (uq : Rd_entry_d u q f) : ¬ Op_lt_d q p := by
  intro early
  obtain_dep ⟨α, L, Q, G, R, W, suc, h⟩ := m.2.1.at_l reg.isCardinal.1
  have ni := suc.predecessor_mem
  have ti := (suc θ).mpr (.inl tn)
  obtain_dep ⟨v, z, fo, T, A, c, S, canon, zero, initial, at', vp, ct, lt⟩ := key.read_in_l Z h ti
  obtain rfl := ja_value_unique_l K₀ lev lt
  obtain rfl := ra_cut_unique_l Z.1 cut ct
  obtain ⟨_, rfl⟩ := std.unique_l (m.2.1.stage_l Z).ordinal canon
  obtain_dep ⟨e, re, nn⟩ := ot_cardinal_tail_l I Z reg tn suc
  obtain_dep ⟨_, _, _, _, _, tail', tailMap⟩ := h.tail_l Z re at'
  obtain_dep ⟨d, B, P, c', S', end'⟩ := h.at_l ni
  have last := (tailMap.at_l nn).mpr end'
  have zn := reg.isCardinal.1.empty_mem_of_nonempty k ⟨θ, tn⟩ zero
  have zi := (suc z).mpr (.inl zn)
  obtain_dep ⟨t, _, zt⟩ := re.inject.1.2.2 z zi
  obtain rfl := re.root_l ti zero zt
  obtain_dep ⟨_, _, root⟩ := h.root_at_l ⟨ν, ni⟩ zero
  obtain_dep ⟨j, leg⟩ := h.map_l zi ni (.inr zn)
  obtain_dep ⟨g, next⟩ := tail'.map_l zi ni (.inr zn)
  have forward := (tailMap.maps z ν θ ν g zt nn).mp next
  have vy : M.MemberSubset V Y := fun x hx => (cut.1 x hx).1
  obtain_dep ⟨w, sq, src, dst, cp⟩ := h.copy_leg_l Z tail' m.2.2.1 vy emb dt zero leg next end' last
  obtain_dep ⟨r, _, _, _, _, _, _, _, ur, fin, ord, _⟩ := h.generator_range_l Z hw leg root end' std.1
  obtain_dep ⟨_, _, _, _, _, _, g'⟩ := emb
  obtain_dep ⟨s, _, qs⟩ := (h.arrow_function_l forward at' end').2.2 q (g'.inject.1.output_mem_of_pairMember uq)
  have rs := sq _ _ _ _ uq ur qs
  obtain_dep ⟨r', _, pr'⟩ := (h.arrow_function_l forward at' end').2.2 p
    ((h.arrow_function_l initial root at').output_mem_of_pairMember vp)
  have eq := (h.arrow_function_l leg root end').1.2 u r' r (h.diagram.comp _ _ _ _ _ _ initial forward leg u p r' vp pr') ur
  subst r'
  have sy := (h.trace_model_l Z m.2.2.1 at').2
  have sb := (h.trace_model_l Z m.2.2.1 end').2
  have arrow := (h.elementary_l Z).arrows θ ν g c Y V S c' B P S' forward at'.2.2.1 end'.2.2.1 sy sb
  obtain_dep ⟨_, _, lb⟩ := (h.stages _ _ _ _ _ _ end').1.level
  have tb := ja_value_trans_l K₀ lb
  have rel := ((arrow.s0_l I).parameter_order_l k sy sb (ja_value_trans_l K₀ lev) tb qs pr').mp early
  exact cp.parameter_progress_l Z hw src dst tb tb fin ord rs rel

end YesMetaZFC.SetTheory.InnerModel

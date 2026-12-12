import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerPowerHeight
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerHullRecovery
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseLocal

/-! # 小鼠模型的比较高度严格低于收齐低部幂集的层

在 κ 这一迭代步，临界点至少为 κ，载体大小至多为 κ。此后迭代保留所有
κ 子集，所以终点的 κ 子集仍然少。每只小鼠模型因此都在小传递部分。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω κ θ F P b B V H s D X U a Y W ρ q : M.Domain} (C : M.Models ZFC)
open Ideal
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω κ) (next : M.IsHartogsNumber I θ κ)
  (level : Dj_low_level_d k κ θ F P b B V) (big : ¬ M.CardinalLessOrEqual I P κ)

theorem Dj_low_level_d.high_l (level : Dj_low_level_d k κ θ F P b B V) :
    Ra_high_d k κ F b B := ⟨level.limit, level.high, level.level⟩

include hw inf next level big

theorem Dj_low_level_d.strict_l (it : Dj_iterable_d k D X U) (small : M.CardinalLessOrEqual I X κ)
    (move : Dj_iterate_d k D X U θ θ Y W) (oa : M.IsOrdinal a) (ly : Ja_value_d F a Y) :
    M.mem a b := by
  have reg := ZFC.hartogs_regular_l I C hw inf next
  have wt := (next.2 ω (hw.isOrdinal k)).mpr inf.2
  have kt := (next.2 κ inf.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ p => p))
  obtain_dep ⟨α, L, Q, G, R, M', c, S, suc, rec', end'⟩ := move
  have h := (dj_history0_iff_l k).mp rec'
  obtain_dep ⟨d, T, A, e, Z', st⟩ := h.at_l ((suc κ).mpr (.inl kt))
  obtain_dep ⟨ν, nt, _, inj⟩ := h.small_stage_l C hw wt reg kt small kt st
  have kd := h.index_bound_l Z it st.1
  have bad (ba : M.MemberSubset b a) : False := by
    have pt : M.MemberSubset P T := by
      intro x xp
      obtain ⟨xk, xb⟩ := (level.subsets x).mp xp
      exact (h.subsets_l Z (.inr kt) st end' (fun i hi => kd i (xk i hi))).mpr
        (ja_value_mono_l K ba level.level ly x xb)
    obtain_dep ⟨_, inc⟩ := ZF.exists_inclusionInjection Z I pt
    obtain_dep ⟨_, low⟩ := (next.2 ν (next.1.mem nt)).mp nt
    obtain_dep ⟨_, pn⟩ := ZF.exists_compositionInjection Z I inc inj
    exact big (ZF.exists_compositionInjection Z I pn low)
  rcases KP.ordinal_trichotomy_l k oa level.limit.1 with eq | lt | gt
  · exact (bad (eq ▸ fun _ h => h)).elim
  · exact lt
  · exact (bad (oa.transitive b gt)).elim

theorem Dj_key_d.inside_l (part : Ra_part_d k κ B H)
    (code : Rd_triple_d s D X U) (m : Dj_mouse1_d k ω D X U) (small : M.CardinalLessOrEqual I X κ)
    (key : Dj_key_d k ω θ F D X U a ρ q) : M.mem a b ∧ M.mem s H := by
  obtain_dep ⟨oa, _, _, p, α, L, Q, G, R, A, o, f, T, P', c, S, std, suc, rec', zero,
    leg, st, pq, cut, lt⟩ := key
  have move : Dj_iterate_d k D X U θ θ T P' := ⟨α, L, Q, G, R, A, c, S, suc, rec', st⟩
  have ab := level.strict_l C hw inf next big m.2.1 small move oa lt
  have tb := ja_value_mem_l K ab lt level.level
  have pb := (ja_value_closed_l K level.limit.1 level.level).2 T tb P' cut
  have h := (dj_history0_iff_l k).mp rec'
  obtain_dep ⟨d, Z', root⟩ := h.root_at_l ⟨θ, suc.predecessor_mem⟩ zero
  have sx := h.trace_model_l Z m.2.2.1 root
  have sy := h.trace_model_l Z m.2.2.1 st
  have ff := (h.elementary_l Z).arrows o θ f d X U Z' c T P' S leg root.2.2.1 st.2.2.1 sx.2 sy.2
  have dt := h.critical o θ f D θ leg root.1 st.1
  have od := (m.2.1.stage_l Z).ordinal
  have rt := (h.mem_iff_l leg (h.fixed_l Z leg root.1 std.1.1) dt).mp std.1.1
  have orig : Dj_origin_d k ω θ T P' ρ q s :=
    ⟨D, X, U, p, f, code, m.2.1.stage_l Z, m.2.2.1, std.1, ⟨d, Z', c, S, sx.2, sy.2, ff⟩,
      dt, pq, fun x hx => h.fixed_l Z leg root.1 (od.transitive ρ std.1.1 x hx)⟩
  exact ⟨ab, orig.inside_l C hw inf next (level.high_l C) part move.stage_l tb pb rt⟩

theorem Dj_low_level_d.mouse_l (part : Ra_part_d k κ B H) (club : Oc_club_filter_d θ F)
    (sm : Hmem_d I θ s) (mouse : Dj_mouse_code_d k ω s) : M.mem s H := by
  obtain_dep ⟨T, ν, tc, nt, _, inj⟩ := sm
  obtain_dep ⟨d, X, U, code, m⟩ := mouse
  have xt := (rd_triple_mem_l code tc.1 tc.2.1).2.1
  obtain_dep ⟨_, inc⟩ := ZF.exists_inclusionInjection Z I (tc.1 X xt)
  obtain_dep ⟨_, nk⟩ := (next.2 ν (next.1.mem nt)).mp nt
  obtain_dep ⟨_, xn⟩ := ZF.exists_compositionInjection Z I inc inj
  have small := ZF.exists_compositionInjection Z I xn nk
  have wt := (next.2 ω (hw.isOrdinal k)).mpr inf.2
  have kt := (next.2 κ inf.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ p => p))
  obtain_dep ⟨_, _, _, key⟩ := m.regular_key_l C hw wt (ZFC.hartogs_regular_l I C hw inf next) kt small club
  exact (key.inside_l C hw inf next level big part code m small).2

end YesMetaZFC.SetTheory.InnerModel

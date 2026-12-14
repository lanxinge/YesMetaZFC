import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerPowerHeight
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerHullRecovery
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseMinimal
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreHeight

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

/-- 有高共尾度的带测度层。比较高度是否有界由另一条独立条件给出。 -/
structure Dj_high_level_d (l : M.Models KP) (κ θ F b B V : M.Domain) : Prop extends Ra_high_d l κ F b B where
  cut : Ra_cut_d F B V
  iterable : Dj_iterable_d l θ B V

def Dj_strict_d (l : M.Models KP) (ω θ F b : M.Domain) : Prop :=
  ∀ ⦃s a⦄, Dj_mheight_d l ω θ F s a → M.mem a b

theoremₛ Dj_low_level_d.high_l (level : Dj_low_level_d k κ θ F P b B V) :
    Dj_high_level_d k κ θ F b B V :=
  ⟨⟨level.limit, level.high, level.level⟩, level.cut, level.iterable⟩

include hw inf next level big in
theoremₛ Dj_low_level_d.strict_l (it : Dj_iterable_d k D X U) (small : M.CardinalLessOrEqual I X κ)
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
    obtainₛ _, inc := ⟪P ↪ T⟫ using I via pt
    obtain_dep ⟨_, low⟩ := (next.2 ν (next.1.mem nt)).mp nt
    obtain_dep ⟨_, pn⟩ := ZF.exists_compositionInjection Z I inc inj
    exact big (ZF.exists_compositionInjection Z I pn low)
  rcases KP.ordinal_trichotomy_l k oa level.limit.1 with eq | lt | gt
  · exact (bad (eq ▸ fun _ h => h)).elim
  · exact lt
  · exact (bad (oa.transitive b gt)).elim

include hw inf next level big in
theoremₛ Dj_low_level_d.bound_l : Dj_strict_d k ω θ F b := by
  intro s a height
  obtain_dep ⟨_, _, _, ⟨_, _, _, code, m, ⟨ν, nt, _, inj⟩, _, _, _, tag, key⟩, tag'⟩ := height
  obtain ⟨rfl, _, _⟩ := rd_triple_injective_l tag' tag
  obtain_dep ⟨_, nm⟩ := (next.2 ν (next.1.mem nt)).mp nt
  obtain_dep ⟨_, _, ly, _, move, _⟩ := key.origin_l Z code m
  exact level.strict_l C hw inf next big m.2.1 (ZF.exists_compositionInjection Z I inj nm) move key.1 ly

variable {ζ : M.Domain} (next' : M.IsHartogsNumber I ζ κ)
  (zt : M.MemberSubset ζ θ) (upper : Dj_high_level_d k κ θ F b B V)
include hw inf next' zt upper

theoremₛ Dj_key_d.inside_l (sm : Hmem_d I ζ s) (part : Ra_part_d k κ B H)
    (code : Rd_triple_d s D X U) (m : Dj_mouse1_d k ω D X U)
    (key : Dj_key_d k ω θ F D X U a ρ q) (ab : M.mem a b) : M.mem s H := by
  obtain_dep ⟨T, A, lt, cut, move, rt, _, orig⟩ := key.origin_l Z code m
  have tb := ja_value_mem_l K ab lt upper.level
  have pb := (ja_value_closed_l K upper.limit.1 upper.level).2 T tb A cut
  exact orig.inside_l C hw inf next' zt sm upper.toRa_high_d part move.stage_l tb pb rt

theoremₛ Dj_high_level_d.mouse_l (strict : Dj_strict_d k ω θ F b) (part)
    (reg : M.IsRegularCardinal I θ) (club : Oc_club_filter_d θ F)
    (sm) (mouse : Dj_mouse_code_d k ω s) :
    M.mem s H ∧ ∃ v, M.mem v B ∧ Dj_mouse_key_d k ω θ F s v := by
  have small' := sm
  obtain_dep ⟨T, ν, tc, nt, _, inj⟩ := sm
  obtain_dep ⟨d, X, U, code, m⟩ := mouse
  have xt := (rd_triple_mem_l code tc.1 tc.2.1).2.1
  obtainₛ _, inc := ⟪X ↪ T⟫ using I via (tc.1 X xt)
  obtain_dep ⟨_, nk⟩ := (next'.2 ν (next'.1.mem nt)).mp nt
  obtain_dep ⟨_, xn⟩ := ZF.exists_compositionInjection Z I inc inj
  have small := ZF.exists_compositionInjection Z I xn nk
  have wt := zt ω ((next'.2 ω (hw.isOrdinal k)).mpr inf.2)
  have kt := zt κ ((next'.2 κ inf.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ p => p)))
  obtain_dep ⟨a, ρ, q, key⟩ := m.regular_key_l C hw wt reg kt small club
  obtain_dep ⟨v, tag⟩ := pc_triple_exists_l k a ρ q
  have record : Dj_mouse_key_d k ω θ F s v := ⟨d, X, U, code, m, ⟨κ, kt, small⟩, a, ρ, q, tag, key⟩
  have ab := strict (s := s) (a := a) ⟨v, ρ, q, record, tag⟩
  have sh := key.inside_l C hw inf next' zt upper small' part code m ab
  obtain_dep ⟨Y, W, ly, _, move, rt, qy, _⟩ := key.origin_l Z code m
  have tr := ja_value_trans_l K upper.level
  have yb := ja_value_mem_l K ab ly upper.level
  have rb := tr θ (tr Y yb θ move.stage_l.index) ρ rt
  have vb := (ja_value_closed_l K upper.limit.1 upper.level).1 .triple a ρ q
    (ja_value_ordinals_l K upper.limit.1 upper.level a ab) rb (tr Y yb q qy) v (rd_triple_value_l Z.1 tag)
  exact ⟨sh, v, vb, record⟩

end YesMetaZFC.SetTheory.InnerModel

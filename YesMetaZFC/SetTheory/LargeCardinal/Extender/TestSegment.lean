import YesMetaZFC.SetTheory.LargeCardinal.Extender.LastTestLevel

/-! # 供体与前驱的最大共同测试域
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y R S d γ f x a b A V n h H D η B L U W N θ : M.Domain}
variable {K C : M.Domain}

/-- 供体的 d⁺ 层 H 同时是作用段的初段，且包含两边的全部 d 子集。
作用段可以是整个前驱，也可以是其某个真初段。 -/
structure Eg_floor_d (D B N d a U θ H : M.Domain) : Prop where
  limit : M.IsLimitOrdinal θ
  above : M.mem d θ
  card : Ra_card_d θ N
  source : InnerModel.Ja_value_d D θ H
  owner : InnerModel.Ja_value_d B θ H
  height : Ra_height_d θ H
  size : Ra_local_size_d d θ H
  low : Ra_agree_d d H N
  agree : Ra_agree_d d H U
  cut : Ra_power_cut_d D θ H d a U

/-- 前驱 V 被截到 U。U 的下一层既出现新测试又有 U 到 d 的单射。
其中的 H 是由供体 N 计算出的 d⁺ 层，适合限制索引图。 -/
structure Eg_segment_d (l : M.Models KP) (ω D V B N d L C η a U W : M.Domain) : Prop where
  source : InnerModel.Ja_value_d D η V
  proper : M.mem a η
  inner : M.mem U V
  level : InnerModel.Ja_value_d D L C
  first : Ra_first_power_d D L C d a U W
  collapse : ∃ f, M.mem f W ∧ M.IsSetInjectionFromTo (kp_pair_l l) f U d
  tests : Ea_agree_d ω d N U
  greatest : ∀ b Y, M.IsOrdinal b → InnerModel.Ja_value_d D b Y → Ea_agree_d ω d N Y →
    M.MemberSubset b a
  floor : ∃ θ H, Eg_floor_d D B N d a U θ H

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 只要共同层 C 已经含有作用段 U 的全部 d 子集，供体计算的 d⁺
便给出可在两种呈示中同时使用的同一个 Jensen 层。 -/
theoremₛ eg_floor_l (hw : M.IsOmega ω) (ld : M.IsLimitOrdinal d)
    (ol : M.IsOrdinal L) (dl : M.mem d L) (lc : InnerModel.Ja_value_d D L C)
    (ht : Ra_height_d L C) (cut : Ra_power_cut_d D L C d a U)
    (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d B γ N) (an : Ra_acceptable_d k B γ)
    (inside : M.mem L N) (large : ¬ Ra_number_d d N L)
    (same : ∀ x, M.mem x C → (M.mem x D ↔ M.mem x B)) :
    Ea_agree_d ω d C N ∧ ∃ θ H, Eg_floor_d D B N d a U θ H := by
  have lc' := ja_value_congr_l K ol lc same
  haveₛ⟨_,cn,θ,H,lt,tl,lh,hc,low,high,dt,ct,small,hh⟩ :=
    eg_test_level_l Z hw ld ol dl lc' ht og ln inside an large
  have cu := ja_value_mono_l K cut.above lc cut.level
  have hn := ja_value_trans_l K ln _ cn
  have local' := ja_value_congr_l K lt.1 lh (B := D) fun _ h => (same _ (hc _ h)).symm
  have old R (ru : M.mem R U) (rd : M.MemberSubset R d) :=
    low.power _ (hn _ (cut.old _ ru rd)) rd
  exact ⟨high,θ,H,lt,dt,ct,local',lh,hh,small,low,
    ⟨low.index,fun _ h => cu _ (hc _ h),low.small,old⟩,
    cut.ordinal,fun _ h => cut.above _ (tl _ h),cut.level,old⟩

/-- 两边都不能把共同层的层号压进 d 时，可以在整个前驱上工作。 -/
theoremₛ eg_full_floor_l (hw : M.IsOmega ω) (ld : M.IsLimitOrdinal d)
    (ol : M.IsOrdinal L) (dl : M.mem d L) (lc : InnerModel.Ja_value_d D L C) (ht : Ra_height_d L C)
    (oe : M.IsOrdinal η) (lv : InnerModel.Ja_value_d D η V) (av : Ra_acceptable_d k D η)
    (here : M.mem L V) (big : ¬ Ra_number_d d V L)
    (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d B γ N) (an : Ra_acceptable_d k B γ)
    (inside : M.mem L N) (large : ¬ Ra_number_d d N L)
    (same : ∀ x, M.mem x C → (M.mem x D ↔ M.mem x B)) :
    Ea_agree_d ω d N V ∧ ∃ θ H, Eg_floor_d D B N d η V θ H := by
  haveₛ⟨le,_,_,_,_,_,_,hc,low,left,_⟩ := eg_test_level_l Z hw ld ol dl lc ht oe lv here av big
  have cut : Ra_power_cut_d D L C d η V :=
    ⟨oe,oe.transitive _ le,lv,fun _ h sub => hc _ (low.power _ h sub)⟩
  haveₛ⟨right,floor⟩ := eg_floor_l Z hw ld ol dl lc ht cut og ln an inside large same
  exact ⟨fun n S A nw sp sub => (right n S A nw sp sub).symm.trans (left n S A nw sp sub),floor⟩

/-- 共同段以上首次增加 d 子集的前一层，就是对 N 的最大测试一致段。
供体与前驱可以使用不同的谓词，只在共同段内要求它们一致。 -/
theoremₛ eg_segment_l (hw : M.IsOmega ω) (ld : M.IsLimitOrdinal d)
    (dl : M.mem d L) (lc : InnerModel.Ja_value_d D L C) (ht : Ra_height_d L C)
    (oe : M.IsOrdinal η) (lv : InnerModel.Ja_value_d D η V) (av : Ra_acceptable_d k D η)
    (inside : M.mem L V) (num : Ra_number_d d V L)
    (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d B γ N) (an : Ra_acceptable_d k B γ)
    (card : Ra_card_d L N) (same : ∀ x, M.mem x C → (M.mem x D ↔ M.mem x B)) :
    ∃ a U W, Eg_segment_d k ω D V B N d L C η a U W := by
  have ol := card.2.1
  haveₛ⟨a,U,W,ae,first,comp,old,last⟩ := eg_last_tests_l Z hw ld ol dl lc ht oe lv av inside num
  haveₛ⟨high,floor⟩ := eg_floor_l Z hw ld ol dl lc ht first.toRa_power_cut_d og ln an
    card.1 (card.2.2 _ dl) same
  refine ⟨a,U,W,lv,ae,ja_value_mem_l K ae first.level lv,lc,first,comp,
    (fun n S A nw sp sub => (high _ _ _ nw sp sub).symm.trans (old _ _ _ nw sp sub)),?_,floor⟩
  intro b Y ob ly agree
  rcases KP.ordinal_trichotomy_l k ob ol with eq | bl | lb
  · exact eq.symm ▸ first.above
  · exact fun _ h => first.above _ (ol.transitive _ bl _ h)
  exact (last b Y ob (ob.transitive _ lb) ly).mp fun n S A nw sp sub =>
    (high _ _ _ nw sp sub).trans (agree _ _ _ nw sp sub)

end YesMetaZFC.SetTheory.LargeCardinal

import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageDiagonal
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverInitialMice

/-! # 比较两个不同首偏离层

η 层 E 里有一枚真正的 κ 子集，任何 X 的迭代都没有它。
若 κ+1 界的首缺口前驱是 X 的迭代，则其后继已落在 η 首缺口
前驱里，或 K 内已有不在低部的 δ 子集。两缺口不作无条件合并。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ η τ B j A Q U S P E F X Y T : M.Domain}
  {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "ι" => (Subtype.val : D.Domain → M.Domain)
variable (od : M.IsOrdinal δ) (ot : M.IsOrdinal τ)
local_alias "d" => (⟨δ,dj_core_ordinal_l Z δ od⟩ : D.Domain)
local_alias "t" => (⟨τ,dj_core_ordinal_l Z τ ot⟩ : D.Domain)
variable (g : Dj_reduction_d Z hw od ot μ κ η B j A Q U S P E F Φ)
include od ot hw g

theoremₛ Dj_reduction_d.separate_l {y : D.Domain} {σ R a N V u H H'}
    (ct : D.IsCardinal J t) (small : D.CardinalLessOrEqual J y d)
    (xy : Rd_entry_d X y.val j) (ks : M.SuccessorOf σ κ)
    (gate : Ra_first_gap_d R σ X a N V)
    (gap : Ra_first_gap_d R η E u H H')
    (test : Dj_floor_test_d Z hw t R δ η E S j) :
    (M.mem a u ∧ M.mem N H ∧ M.MemberSubset V H ∧
      ∀ z, M.mem z V → Ra_bounded_d κ z → M.mem z E) ∨
    ((∃ x, ∃ z : D.Domain, M.mem x E ∧ M.MemberSubset x κ ∧ ¬ M.mem x H ∧
      Rd_entry_d x z.val j ∧ M.MemberSubset z.val δ ∧ ¬ D.mem z y ∧ ¬ Dj_lower_d l z) ∧
      Dj_high_escape_d Z hw t) := by
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨x,xe,xk,xx⟩ := g.diagonal_l Z hw od ot ct small xy
  by_cases xh : M.mem x H
  · have au : M.mem a u := by
      rcases KP.ordinal_trichotomy_l k gate.ordinal gap.ordinal with eq | lt | gt
      · subst u
        have e := ja_value_unique_l K gap.level gate.level
        exact (xx (gate.old ks.predecessor_mem (e ▸ xh) (.inl xk))).elim
      · exact lt
      · have hn := ja_value_mono_l K (gate.ordinal.transitive u gt) gap.level gate.level
        exact (xx (gate.old ks.predecessor_mem (hn x xh) (.inl xk))).elim
    obtain_dep ⟨b,_,ab⟩ := KP.ordinal_successor_l k gate.ordinal
    obtain_dep ⟨D',dv⟩ := ja_value_exists_l K R b
    obtain rfl := ja_step_unique_l K gate.step (ja_successor_l K gate.ordinal ab gate.level dv)
    have bu : M.MemberSubset b u := fun t bt =>
      ((ab t).mp bt).elim (gap.ordinal.transitive a au t)
        (fun e => (Z.1.eq_of_same_members t a e).symm ▸ au)
    have vh := ja_value_mono_l K bu dv gap.level
    exact .inl ⟨au,ja_value_mem_l K au gate.level gap.level,vh,
      fun z zv rel => gap.old g.above (vh z zv) rel⟩
  right
  have m := g.toLr_map_d
  obtain_dep ⟨z,xz⟩ := m.value_l (g.subLevel _ (g.subPart _ xe))
  obtain_dep ⟨_,_,_,_,_,tr,src,dst,f,_⟩ := m.graph
  have zd := (f.subset_l Z hw m.trans tr src dst xz g.move).mp xk
  let z' : D.Domain := ⟨z,g.target x z (g.subPart _ xe) xz⟩
  have miss : ¬ Dj_lower_d l z' := fun low => xh ((test gap).2.1 x z' xe xz low)
  exact ⟨⟨x,z',xe,xk,xh,xz,zd,fun hy => xx ((m.mem_l Z hw xz xy).mpr hy),miss⟩,
    ((test gap).2.2.resolve_left (fun e => xh (e.1 x xe))).2⟩

end YesMetaZFC.SetTheory.InnerModel

/-! # 真正的 δ 子集逃逸给出相邻层上的种子

K 的 (δ⁺) 处如有共同测度层，则 K 中每个 δ 子集已在 K 的低部。
否则在不放大对象理论的情况下，把种子重新编号到 δ，包括等号情形。
这里没有把大小恰为 δ 说成严格小于 δ。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "o" => (⟨ω,dj_core_ordinal_l Z ω (hw.isOrdinal k)⟩ : D.Domain)
local_alias "ι" => (Subtype.val : D.Domain → M.Domain)
include hw


theoremₛ dj_subset_escape_seed_l {d c z : D.Domain}
    (inf : D.IsInfiniteCardinal J o d) (next : D.IsHartogsNumber J c d)
    (sub : D.MemberSubset z d) (miss : ¬ Dj_lower_d l z) :
    ∃ T, Dj_local_seed_d k ω d.val c.val T := by
  have ho := dj_core_omega_l Z hw
  have im := dj_core_inner_l Z ω
  have dc : D.mem d c := (next.2 d inf.1.1).mpr
    (ZF.exists_inclusionInjection W J (fun _ h => h))
  have wc := (next.2 o (ho.isOrdinal l)).mpr inf.2
  have reg := ZFC.hartogs_regular_l J (dj_core_zfc_l C hw) ho inf next
  rcases dj_local_structure_l C hw (t := c) wc reg with ⟨i,T,ic,seed⟩ | ⟨Y,U,stage⟩
  · have oc := (KP.kp_ord_image_l l k ι im.inj im.full).mp next.1
    let v : D.Domain := ⟨i,dj_core_ordinal_l Z i (oc.mem ic)⟩
    have ov := (KP.kp_ord_image_l l k ι im.inj im.full (a := v)).mpr (oc.mem ic)
    let y : D.Domain := ⟨T,seed.2.1.1⟩
    obtain_dep ⟨_,f⟩ := dj_small_core_l Z hw (a := y) (d := v) seed.2.1
    obtain_dep ⟨_,g⟩ := (next.2 v ov).mp ic
    exact ⟨T,seed.1,dj_core_small_l Z hw (ZF.exists_compositionInjection W J f g),seed.2.2⟩
  obtain_dep ⟨H,hh⟩ := ZF.h_exists_l J W reg.isCardinal
  have dh := ZF.h_ordinal_l J W reg.isLimitOrdinal hh dc
  have zh := (dj_region_l Z hw hh z.val).mp (ZF.h_subsets_l J W reg.isLimitOrdinal hh dh z sub)
  let B : D.Domain := ⟨Y,stage.1⟩
  let V : D.Domain := ⟨U,stage.2.1⟩
  have it := (dj_core_iterable_iff_l Z hw (d := c) (x := B) (u := V)).mpr stage.2.2.1
  exact (miss (it.subset_lower_l W (stage.2.2.2 z.val zh)
    (fun x h => next.1.transitive d dc x (sub x h)))).elim

end YesMetaZFC.SetTheory.InnerModel

/-! # K 后继处分层初段与全层相等 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "o" => (⟨ω,dj_core_ordinal_l Z ω (hw.isOrdinal k)⟩ : D.Domain)
local_alias "ι" => (Subtype.val : D.Domain → M.Domain)
include hw


variable {μ δ κ B j X Y V R : M.Domain} {Φ : List Lr_formula}
  (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
local_alias "t" => (⟨δ,dj_core_ordinal_l Z δ hd.1⟩ : D.Domain)
include inf hd


theoremₛ Dj_local_stage_d.level_eq_l {a b L X U}
    {v : D.Domain} (iv : D.IsInfiniteCardinal J o v) (next : D.IsHartogsNumber J t v)
    (s : Dj_local_stage_d k ω δ X U) (it : Dj_iterable_d k δ Y V)
    (vy : M.MemberSubset V Y) (oa : M.IsOrdinal a) (ob : M.IsOrdinal b)
    (ab : M.MemberSubset a b) (lx : Ja_value_d L a X) (ly : Ja_value_d L b Y) :
    a = b ∧ X = Y := by
  let K := ZF.models_kpi_l Z
  have eq : a = b := by
    rcases KP.ordinal_trichotomy_l k oa ob with e | lt | gt
    · exact e
    · exact (s.no_extension_l C hw inf hd iv next it vy
        (ja_value_mono_l K ab lx ly) (ja_value_mem_l K lt lx ly)).elim
    exact (KP.mem_irrefl_d k b (ab b gt)).elim
  exact ⟨eq,ja_value_unique_l K (eq ▸ lx) ly⟩

end YesMetaZFC.SetTheory.InnerModel

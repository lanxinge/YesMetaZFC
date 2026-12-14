import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageLowObject

/-! # 同时适用于后继和极限点的预选子层

先在 K 中确定一个仍然包含 Hδ 的初段与实际编号。若 δ 是 K 的后继，
编号的初段已由单个迭代覆盖；否则保留 K 中没有无限前驱基数这一事实。
前者的层号和谓词也在背景的同一 club 滤子下识别。 -/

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

theoremₛ Dj_club_top_d.pick_l {t G b Y V : D.Domain}
    (wt : M.mem ω t.val) (reg : D.IsRegularCardinal J t)
    (club : Oc_club_filter_d t G) (top : Dj_club_top_d l t G b Y V)
    (stage : Dj_local_stage_d k ω t.val Y.val V.val) :
    ∃ c B U f : D.Domain, D.IsOrdinal c ∧ D.MemberSubset c b ∧
      Ja_value_d G c B ∧ Ra_cut_d G B U ∧ D.MemberSubset B Y ∧
      D.IsSetInjectionFromTo J f B t ∧ Dj_local_stage_d k ω t.val B.val U.val ∧
      M.IsSetInjectionFromTo I f.val B.val t.val ∧
      (Dj_relays_d k t.val B.val f.val ∨
        ¬ ∃ v : D.Domain, D.IsInfiniteCardinal J o v ∧ D.IsHartogsNumber J t v) := by
  by_cases pred : ∃ v : D.Domain, D.IsInfiniteCardinal J o v ∧ D.IsHartogsNumber J t v
  · obtain_dep ⟨v,inf,next⟩ := pred
    obtain_dep ⟨_,c,B,U,f,_,low,cb,by',inj,s,num,all⟩ :=
      top.first_relays_l C hw inf next club stage
    exact ⟨c,B,U,f,low.limit.1,cb,low.level,low.cut,by',inj,s,num,.inl all⟩
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨f,num⟩ := (top.cardinal_l (κ := t) (dj_core_zfc_l C hw) (dj_core_omega_l Z hw)
    wt reg club).2.symm W J
  exact ⟨b,Y,V,f,top.1,fun _ h => h,top.2.1,top.2.2.1,fun _ h => h,num.1,stage,
    KP.kp_injection_image_l l k ι im.inj im.full num.1,.inr pred⟩

theoremₛ dj_pick_club_l {G Y V c B U : D.Domain} {L : M.Domain}
    (cut : Ra_cut_d G Y V) (same : Ra_cut_d L Y.val V.val)
    (oc : D.IsOrdinal c) (by' : D.MemberSubset B Y)
    (lev : Ja_value_d G c B) (sub : Ra_cut_d G B U) :
    M.IsOrdinal c.val ∧ Ja_value_d L c.val B.val ∧ Ra_cut_d L B.val U.val ∧
    M.MemberSubset B.val Y.val ∧ M.MemberSubset U.val B.val := by
  have im := dj_core_inner_l Z ω
  have raw : Ra_cut_d G.val Y.val V.val :=
    Ra_cut_d.image_l (M := D) (N := M) ι im.inj im.full (U := G) (X := Y) (A := V) cut
  have trace : Ra_cut_d G.val B.val U.val :=
    Ra_cut_d.image_l (M := D) (N := M) ι im.inj im.full (U := G) (X := B) (A := U) sub
  have ord : M.IsOrdinal c.val := (KP.kp_ord_image_l l k ι im.inj im.full (a := c)).mp oc
  have le : M.MemberSubset B.val Y.val := KP.kp_sub_image_l ι im.full by'
  have iff' a (ab : M.mem a B.val) : M.mem a G.val ↔ M.mem a L :=
    ⟨fun h => (same.1 a (raw.2 a (le a ab) h)).2,
      fun h => (raw.1 a (same.2 a (le a ab) h)).2⟩
  have val : Ja_value_d G.val c.val B.val :=
    Ja_value_d.image_l (M := D) (N := M) ι im.inj im.full (A := G) (a := c) (Y := B) lev
  have ambient : Ja_value_d L c.val B.val := ja_value_congr_l (ZF.models_kpi_l Z) ord val iff'
  exact ⟨ord,ambient,⟨fun a au => ⟨(trace.1 a au).1,
    (iff' a (trace.1 a au).1).mp (trace.1 a au).2⟩,
    fun a ab al => trace.2 a ab ((iff' a ab).mpr al)⟩,le,fun a au => (trace.1 a au).1⟩

end YesMetaZFC.SetTheory.InnerModel

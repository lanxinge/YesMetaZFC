import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageComparison
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMapTrace
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerClubBound

/-! # 共同层上的逆坍塌图本身属于 K

目标层在 K 中有 δ 大小。即使反例高度并非 K 中的 δ 后继，目标的
实际编号仍在 H(τ) 中，因而源片段也有相应编号。以下只对确有该编号
的载体恢复限制图，不把这条结论外推到 η。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A Q U S P E F X V : M.Domain}
  {Φ : List Lr_formula}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (od : M.IsOrdinal δ) (ot : M.IsOrdinal τ)
  (g : Dj_reduction_d Z hw od ot μ κ η B j A Q U S P E F Φ)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "d" => (⟨δ,dj_core_ordinal_l Z δ od⟩ : D.Domain)
local_alias "t" => (⟨τ,dj_core_ordinal_l Z τ ot⟩ : D.Domain)
include hw od ot g

theoremₛ Dj_reduction_d.small_trace_l
    (wd : M.mem ω δ) (ct : D.IsCardinal J t)
    {y v : D.Domain} (tr : D.TransitiveSet y) (small : D.CardinalLessOrEqual J y d)
    (sub : D.MemberSubset v y) (xv : Rd_entry_d X v.val j) :
    M.mem X E ∧ Dj_small_d k ω κ X ∧
      ∃ r, Dj_core_d k ω r ∧ M.IsRestrictionOf I r j X := by
  have im := dj_core_inner_l Z ω
  have m := g.toLr_map_d
  obtain_dep ⟨_,_,_,_,lim,dt,_⟩ := g.slice
  have lt := (KP.kp_limit_image_l l k Subtype.val im.inj im.full (a := t)).mpr lim
  obtainₛ w, wo := ⟪ωₛ[D]⟫ via W
  have eq := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full wo hw
  have ow : D.mem w d := Eq.mpr (congrArg (fun u => M.mem u δ) eq) wd
  obtain_dep ⟨H,hh⟩ := ZF.h_exists_l J W ct
  have same : F = H.val := Z.1.eq_of_same_members _ _ fun x =>
    (g.targetPart x).trans (dj_region_l Z hw hh x).symm
  have vh := (hh v).mpr (ZF.hmem_of_subset_l J W lt tr sub (μ := d) dt small)
  have xe := (m.mem_l Z hw xv g.part).mpr (same.symm ▸ vh)
  obtainₛ R, sq := ⟪v ×ₖ d⟫ via l
  have rh := ZF.h_product_limit_l W wo lt (ct.1.transitive d dt w ow) hh vh
    (ZF.h_ordinal_l J W lt hh (show D.mem d t from dt)) sq
  obtain_dep ⟨_,inc⟩ := ZF.exists_inclusionInjection W J sub
  obtain_dep ⟨f,num⟩ := small
  obtain_dep ⟨e,inj⟩ := ZF.exists_compositionInjection W J inc num
  have eh := ZF.h_subsets_l J W lt hh rh e fun p hp =>
    (sq p).mpr ((fn0_of_function_l l inj.1).1 p hp)
  have out := dj_pull_number_l Z hw m g.part g.move xv
    ⟨e.val,same.symm ▸ eh,KP.kp_injection_image_l l k Subtype.val im.inj im.full inj⟩
  obtain_dep ⟨c,ce,ci⟩ := out
  exact ⟨xe,⟨g.smallPart.transitive_l Z xe,c,g.smallPart.transitive_l Z ce,ci⟩,
    g.elementary.trace_l Z hw g.sourceTrans g.targetTrans g.smallPart g.largePart g.critical
      g.move g.fixed xe ⟨c,ce,ci⟩⟩

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
include hw

/-- 背景中小的 K 传递集的每个 K 子集均在目标共同层。
K 内的大小界来自重选的基数代表，不能把背景的单射直接搬进 K。 -/
theoremₛ Dj_local_stage_d.contains_l {Y U₀ H T}
    (hd : M.IsHartogsNumber I δ μ) (reg : M.IsRegularCardinal I δ)
    (s : Dj_local_stage_d k ω δ Y U₀)
    (ch : Dj_core_d k ω H) (tr : M.TransitiveSet H)
    (size : M.CardinalLessOrEqual I H μ) (ct : Dj_core_d k ω T)
    (sub : M.MemberSubset T H) : M.mem T Y := by
  have im := dj_core_inner_l Z ω
  let d : D.Domain := ⟨δ,dj_core_ordinal_l Z δ hd.1⟩
  let h : D.Domain := ⟨H,ch⟩
  let t : D.Domain := ⟨T,ct⟩
  obtain_dep ⟨a,ca,f,bij⟩ := ZFC.cardinal_rep_l J (dj_core_zfc_l C hw) h
  have oa := (KP.kp_ord_image_l l k Subtype.val im.inj im.full).mp ca.1
  have inj := KP.kp_injection_image_l l k Subtype.val im.inj im.full bij.1
  obtain_dep ⟨_,num⟩ := size
  have ad : D.mem a d := (hd.2 a.val oa).mpr (ZF.exists_compositionInjection Z I inj num)
  have small : D.CardinalLessOrEqual J h a := by
    obtain_dep ⟨_,back⟩ := ZF.exists_inverseBijection W J bij
    exact ⟨_,back.1⟩
  have rd := dj_core_regular_l C hw (v := d) reg
  obtain_dep ⟨R,hh⟩ := ZF.h_exists_l J W rd.isCardinal
  have th : D.TransitiveSet h := fun u p v q => tr u.val p v.val q
  have th' : D.MemberSubset t h := fun u p => sub u.val p
  exact s.2.2.2 _ ((dj_region_l Z hw hh T).mp ((hh t).mpr
    (ZF.hmem_of_subset_l J W rd.isLimitOrdinal th th' ad small)))

variable {T : M.Domain} (inf : M.IsInfiniteCardinal I ω μ)
  (hd : M.IsHartogsNumber I δ μ) (bad : Dj_failure_d k ω μ τ T)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
local_alias "d" => (⟨δ,dj_core_ordinal_l Z δ hd.1⟩ : D.Domain)
include inf hd bad g

theoremₛ Dj_reduction_d.stage_graph_l {b G Y H : D.Domain}
    (club : Oc_club_filter_d d G) (top : Dj_club_top_d l d G b Y H)
    (s : Dj_local_stage_d k ω δ Y.val H.val)
    (xy : Rd_entry_d X Y.val j) (vh : Rd_entry_d V H.val j) :
    M.mem A Y.val ∧ M.mem E Y.val ∧
    (M.mem X E ∧ Dj_small_d k ω κ X ∧ ∃ r, Dj_core_d k ω r ∧ M.IsRestrictionOf I r j X) ∧
    (M.mem V E ∧ Dj_small_d k ω κ V ∧ ∃ r, Dj_core_d k ω r ∧ M.IsRestrictionOf I r j V) := by
  have reg := ZFC.hartogs_regular_l I C hw inf hd
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  have rd := dj_core_regular_l C hw (v := d) reg
  obtain_dep ⟨_,num⟩ := (top.cardinal_l (κ := d) (dj_core_zfc_l C hw) (dj_core_omega_l Z hw)
    wd rd club).2.symm W J
  have low : D.CardinalLessOrEqual J Y d := ⟨_,num.1⟩
  have tr := ja_value_trans_l (ZF.models_kpi_l W) top.2.1
  have ct := bad.cardinal_l Z hw inf.1.1
  obtainₛ _,ab := ⟪A ↪ B⟫ using I via g.subLevel
  obtain_dep ⟨_,sz⟩ := g.size
  have enter {x} (cx : Dj_core_d k ω x) (xa : M.MemberSubset x A) : M.mem x Y.val :=
    s.contains_l C hw hd reg g.level g.transLevel (ZF.exists_compositionInjection Z I ab sz) cx xa
  exact ⟨enter g.level (fun _ h => h),enter g.smallPart g.subPart,
    g.small_trace_l Z hw hd.1 bad.ordinal wd ct tr low (v := Y) (fun _ h => h) xy,
    g.small_trace_l Z hw hd.1 bad.ordinal wd ct tr low (v := H)
      (fun x h => (top.2.2.1.1 x h).1) vh⟩

end YesMetaZFC.SetTheory.InnerModel

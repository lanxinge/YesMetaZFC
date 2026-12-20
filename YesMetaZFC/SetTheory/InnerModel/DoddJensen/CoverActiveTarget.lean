import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveLos

/-! # 两类代表上的目标谓词与真实 Jensen 层

零级取前驱层自己的函数。此时常值图共尾，任一点的谓词判定可在
一个常值界内完成。正等级情形由逐点 Σ₁ 见证和目标层生成证书完成。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω R η B a W N j Ξ V d U Y P : M.Domain}

structure Dj_layer_lift_d {k : M.Models KP} (t : Dj_collapse_m k R η B a W N j Ξ)
    (V : M.Domain) : Prop where
  sub : M.MemberSubset V t.U
  level : Ra_level_d V t.U
  map : Spred_s1_emb_d (kp_pair_l k) W R t.U V t.g
  mark : ∀ (s : Dj_site_m t) (x : Dj_val_m s), x.on_d fun w => M.mem w R ↔ M.mem x.val V

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Dj_collapse_m

theoremₛ at_constant_l (t : Dj_collapse_m k R η B a W N j Ξ)
    {s : Dj_site_m t} (x : Dj_val_m s) {C D} (cd : Rd_entry_d C D t.g) :
    x.on_d (fun z => M.mem z C ↔ M.mem x.val D) := by
  obtain_dep ⟨f,fw,fd,con⟩ := t.constant_l Z s cd
  let y : Dj_val_m s := ⟨f,D,fw,fd⟩
  exact (s.win.inter_l Z (s.win.principal_l Z s.coord) (x.member_l Z y)).mono_l
    fun i hit z iz => hit.2 z C iz (con i hit.1)

theoremₛ ordinary_layer_l (t : Dj_collapse_m k R η B a W N j W)
    (hw : M.IsOmega ω) (sub : M.MemberSubset R W) :
    ∃ V, Dj_layer_lift_d t V ∧ Ra_fin_map_d k W R t.U V t.g ∧ Dj_small_cofinal_d k η t.U t.g := by
  obtain ⟨co,small⟩ := t.main.cofinal_image_l Z t.iso t.family t.quotient t.read
  have b := t.family
  obtain_dep ⟨i,ie⟩ := b.limit.2.1
  obtain_dep ⟨V,vu,lev,emb,fin⟩ := t.map.active_l Z b.ordinal b.level t.iso.transitive co hw
    ⟨i,b.inside i ie⟩ sub
  refine ⟨V,⟨vu,lev,emb,?_⟩,fin,small⟩
  intro s x
  obtain_dep ⟨C,D,cd,xd⟩ := co x.val x.inside_l
  obtain_dep ⟨A,cut⟩ := ra_cut_exists_l k R C
  have aw := (ja_value_closed_l K b.ordinal b.level).2 C (t.map.inject.1.input_mem_of_pairMember cd) A cut
  obtain_dep ⟨H,_,ah⟩ := t.map.inject.1.2.2 A aw
  refine (s.win.inter_l Z (t.at_constant_l Z x cd) (t.at_constant_l Z x ah)).mono_l ?_
  intro i ok z iz
  exact ((ra_cut_iff_l.mp cut z).trans (and_iff_right ((ok.1 z iz).mpr xd))).symm.trans
    ((ok.2 z iz).trans ((ra_cut_iff_l.mp (fin.cut cd ah cut) x.val).trans (and_iff_right xd)))

end Dj_collapse_m

theoremₛ Dj_active_m.target_l (h : Dj_active_m k ω η B d U W Y P)
    (t : Dj_collapse_m k h.V η B h.a W N j h.Ξ) :
    ∃ V c S, Dj_layer_lift_d t V ∧ ∃ dst : Spred_d I c t.U V S, Dj_pred_los_d t h.model dst := by
  obtain_dep ⟨V,image⟩ := t.pred_image_l Z h.V
  have sub := image.sub_l Z t
  obtain_dep ⟨c,S,dst⟩ := spred_exists_l I Z (t.ne_l Z) sub
  have los := h.los_l Z t image dst
  exact ⟨V,c,S,⟨sub,los.level_l Z h.omega,⟨h.c,h.R,c,S,h.model,dst,los.elementary_l Z⟩,
    fun s x => los.predicate s x.member x.out⟩,dst,los⟩

end YesMetaZFC.SetTheory.InnerModel

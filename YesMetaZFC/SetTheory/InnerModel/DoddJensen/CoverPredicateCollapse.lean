import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateMap
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSeedMap
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGapCode

/-! # 有界谓词壳中的小传递集还原
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ κ δ τ η i R L N B j A a X Y T b f : M.Domain}
  {Φ : List Lr_formula} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l

variable {t : D.Domain} (ct : D.IsCardinal J t) (g : Dj_lift_d k ω μ δ κ t.val η B j A Φ)
  (wt : M.mem ω t.val) (it : M.mem i t.val) (cr : Dj_core_d k ω R) (rel : M.IsSetRelationOn I R i)
  (ln : Rd_entry_d L N j) (lev : Ja_value_d R t.val N)
include hw ct g wt it cr rel ln lev

/-- 在 Jη[R] 中已有的两份编码，若外部确实坍塌到 T，则 T 也在 Jη[R] 中。
只使用目标基数性，不要求它正则。 -/
theoremₛ Dj_lift_d.predicate_collapse_l {S P} (be : M.mem b η) (sub : M.MemberSubset S b)
    (sl : M.mem S L) (pl : M.mem P L) (iso : Wc_iso_d S P T f) : M.mem T L := by
  have m := g.toLr_map_d
  obtain_dep ⟨G,V,ag,rank,lim,_,read⟩ := g.slice
  have part := cr.predicate_part_l C hw wt ct it lev rel
  have pull {x} (xl : M.mem x L) : ∃ y, Rd_entry_d x y j ∧ M.mem x A ∧ Ja_member_d R y := by
    obtain_dep ⟨y,xy⟩ := m.value_l (m.trans L (m.src_l ln) x xl)
    obtain ⟨hy,build⟩ := (part y).mp ((m.mem_l Z hw xy ln).mp xl)
    have cy := (cr.jensen_l Z hw lim.1 lev).transitive_l Z ((m.mem_l Z hw xy ln).mp xl)
    exact ⟨y,xy,(m.mem_l Z hw xy ag).mpr ((read y (hy.rank_l Z hw ct rank)).mpr cy),build⟩
  obtain_dep ⟨s,ss,sa,hs⟩ := pull sl
  obtain_dep ⟨p,pp,pa,hp⟩ := pull pl
  obtain_dep ⟨_,fa,β,H,bb,th,tr,small⟩ := g.collapse_l Z hw rfl ct be sub sa pa iso
  obtain_dep ⟨h,fh⟩ := m.value_l (g.subLevel f fa)
  have out := g.iso_image_l Z hw ss pp th fh iso
  have code : Wc_map_d s p H h := ⟨tr,out.function,out.onto,
    fun u _ x _ ux y _ => (out.graph_l.2 u x ux).2.2 y⟩
  have model := (ja_class_l Z R).inner_l
  obtain_dep ⟨U,eq⟩ := wc_recover_l (ja_model_zf_l Z R) Z Subtype.val model.inj model.full
    (a := ⟨s,hs⟩) (R := ⟨p,hp⟩) code
  apply (m.mem_l Z hw th ln).mpr
  refine (part H).mpr ⟨?_,eq ▸ U.property⟩
  have bt := (m.mem_l Z hw bb g.image).mp be
  let u : D.Domain := ⟨β,t.property.transitive_l Z bt⟩
  let y : D.Domain := ⟨H,small.1⟩
  have ty : D.TransitiveSet y := fun x xy z zx => tr x.val xy z.val zx
  have im := dj_core_inner_l Z ω
  have lt := (KP.kp_limit_image_l l k Subtype.val im.inj im.full (a := t)).mpr lim
  obtain_dep ⟨E,he⟩ := ZF.h_exists_l J W ct
  exact (dj_region_l Z hw he H).mp ((he y).mpr
    (ZF.hmem_of_subset_l J W lt ty (fun _ h => h) (μ := u) bt (dj_small_core_l Z hw (a := y) (d := u) small)))

theoremₛ Dj_lift_d.gap_small_l (gap : Ra_first_gap_d R η L a X Y)
    (be : M.mem b η) (tr : M.TransitiveSet T) (tx : M.mem T X)
    (fx : M.mem f X) (inj : M.IsSetInjectionFromTo I f T b) : M.mem T L := by
  obtain_dep ⟨_,_,_,sub,sl,pl,iso⟩ := gap.code_l Z be tr tx fx inj
  exact g.predicate_collapse_l C hw ct wt it cr rel ln lev be sub sl pl iso

variable (ll : Ja_value_d R η L)
include ll

theoremₛ Dj_lift_d.predicate_height_l : Ra_height_d η L := by
  obtain_dep ⟨_,_,_,_,lim,_⟩ := g.slice
  have ht := cr.predicate_height_l C hw wt ct it lev rel
  have out : ¬ M.mem η L := fun el => KP.mem_irrefl_d k t.val
    ((ht t.val).mpr ⟨(g.toLr_map_d.mem_l Z hw g.image ln).mp el,lim.1⟩)
  intro x
  refine ⟨fun xe => ⟨ja_value_ordinals_l K g.height ll x xe,g.height.mem xe⟩,?_⟩
  rintro ⟨xl,ox⟩
  rcases KP.ordinal_trichotomy_l k ox g.height with rfl | lt | gt
  · exact (out xl).elim
  · exact lt
  · exact (out (ja_value_trans_l K ll x xl η gt)).elim

/-- 若前驱层已压缩 η，读回其序数关系会使 η 成为自身高度层的成员。 -/
theoremₛ Dj_lift_d.gap_cardinal_l (gap : Ra_first_gap_d R η L a X Y) :
    Dj_no_collapse_d k η X := by
  obtain_dep ⟨_,_,_,_,lim,_⟩ := g.slice
  rcases KP.ordinal_trichotomy_l k g.height gap.ordinal with eq | lt | gt
  · have same := ja_value_unique_l K (eq ▸ ll) gap.level
    exact same ▸ g.no_collapse_l Z hw rfl ct ln (cr.jensen_l Z hw lim.1 lev)
  · intro u ue f fx inj
    have el := g.gap_small_l C hw ct wt it cr rel ln lev gap ue g.height.transitive
      (ja_value_ordinals_l K gap.ordinal gap.level η lt) fx inj
    have ht := g.predicate_height_l C hw ct wt it cr rel ln lev ll
    exact KP.mem_irrefl_d k η ((ht η).mpr ⟨el,g.height⟩)
  · exact (KP.mem_irrefl_d k a (gap.above a gt)).elim

end YesMetaZFC.SetTheory.InnerModel

import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateCollapse
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGapGeneration

/-! # 遗漏壳中有界谓词的首个缺口

Dodd–Jensen, *The covering lemma for K* (1982), §4 的首缺口分析。
这里处理有共同有界关系谓词的分支。前驱层不压缩 η；后继层已由一份
遗漏编码及其指标生成。单射在含有这个后继层为元素的每个后层中给出。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ κ δ τ η i R L N B j A a X Y T b f Q : M.Domain}
  {Φ : List Lr_formula}

/-- 同一个 R 既生成 δ 以下的遗传片段，又在 η 和 τ 之间随原图搬运。
保留实际的新旧层，以便用前驱中的单射读回小传递集。 -/
structure Dj_predicate_gap_d (p : M.Models KP) (ω δ κ η τ j i R L N a X Y : M.Domain) : Prop where
  index : M.mem i κ
  pred : Dj_local_pred_d p ω i δ R
  fixed : Rd_entry_d R R j
  source : Ja_value_d R η L
  target : Ja_value_d R τ N
  image : Rd_entry_d L N j
  levels : ∀ ⦃b c U⦄, Rd_entry_d b c j → Ja_value_d R b U →
    ∃ V, Rd_entry_d U V j ∧ Ja_value_d R c V
  height : Ra_height_d η L
  below : M.mem a δ
  gap : Ra_first_gap_d R η L a X Y
  cardinal : Dj_no_collapse_d p η X
  small : ∀ ⦃b T f⦄, M.mem b η → M.TransitiveSet T → M.mem T X → M.mem f X →
    M.IsSetInjectionFromTo (kp_pair_l p) f T b → M.mem T L
  generated : ∃ u s x, M.mem κ u ∧ M.mem u η ∧ M.IsLimitOrdinal u ∧ M.SuccessorOf s u ∧
    M.mem x Y ∧ Ra_bounded_d u x ∧ ¬ M.mem x L ∧ Ra_generated_d p ω R Y s x ∧
    ∀ {c W}, M.IsOrdinal c → Ja_value_d R c W → M.mem Y W →
      ∃ f, M.mem f W ∧ M.IsSetInjectionFromTo (kp_pair_l p) f η u

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
include hw g

/-- 对任意固定的正确片段，首次新增的每份有界编码都不能落在这个片段内。
这里的 b 是编码本身的界，而不是事后为容纳谓词而放大的界。 -/
theoremₛ Dj_predicate_gap_d.bound_l {v : D.Domain}
    (s : Dj_predicate_gap_d k ω δ κ η τ j i R L N a X Y)
    (wv : M.mem ω v.val) (cv : D.IsCardinal J v) (fix : Dj_fixed_d k ω v.val j A)
    {x} (be : M.mem b η) (xy : M.mem x Y) (low : Ra_bounded_d b x)
    (fresh : ¬ M.mem x L) : M.MemberSubset v.val b := by
  obtain_dep ⟨_,_,_,_,lim,dt,_⟩ := g.slice
  have xn := (ja_value_equation_l K s.target x).mpr
    ⟨a,lim.1.transitive δ dt a s.below,X,s.gap.level,Y,s.gap.step,xy⟩
  have cx := (s.pred.2.1.jensen_l Z hw lim.1 s.target).transitive_l Z xn
  have im := dj_core_inner_l Z ω
  have ov := (KP.kp_ord_image_l l k Subtype.val im.inj im.full).mp cv.1
  rcases KP.ordinal_trichotomy_l k ov (g.height.mem be) with eq | lt | gt
  · exact eq ▸ fun _ h => h
  · exact (g.height.mem be).transitive _ lt
  · obtainₛ Q₀,sq := ⟪b ×ₖ b⟫
    let d : D.Domain := ⟨b,v.property.transitive_l Z gt⟩
    have hx := dj_bounded_hered_l C hw wv cv (v := d) gt sq cx ((ra_bounded_iff_l sq).mp low)
    exact (fresh ((g.toLr_map_d.mem_l Z hw (fix x hx).2 s.image).mpr xn)).elim

/-- 从临界点处的遗漏得到 δ 以下的真实首缺口。反射的是谓词层值，
不是以传递集为底的另一种相对层值。 -/
theoremₛ Dj_lift_d.predicate_gap_l {t : D.Domain}
    (ut : t.val = τ) (ct : D.IsCardinal J t)
    (hd : M.IsHartogsNumber I δ μ) (inf : M.IsInfiniteCardinal I ω μ)
    (read : (⟨3,ja_value_m .newest (.bound 1) (.bound 2),
      by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
    (ik : M.mem i κ) (pred : Dj_local_pred_d k ω i δ R) (rr : Rd_entry_d R R j)
    (sq : M.IsCartesianProduct I Q κ κ) (miss : Dj_missing_d k ω κ Q A) :
    ∃ L N a X Y, Dj_predicate_gap_d k ω δ κ η τ j i R L N a X Y := by
  subst τ
  have im := dj_core_inner_l Z ω
  let d : D.Domain := ⟨δ,dj_core_ordinal_l Z δ hd.1⟩
  let v : D.Domain := ⟨κ,dj_core_ordinal_l Z κ g.limit.1⟩
  have cd := KP.kp_cardinal_reflect_l l k Subtype.val im.inj im.full (a := d) (hd.isCardinal Z I)
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  have id' := hd.1.transitive κ g.upper i ik
  obtain_dep ⟨_,_,_,_,lim,dt,_⟩ := g.slice
  have wt := lim.1.transitive δ dt ω wd
  have it := lim.1.transitive δ dt i id'
  obtain_dep ⟨L,ll⟩ := ja_value_exists_l K R η
  obtain_dep ⟨N,ln,nt⟩ := lr_predicate_map_l Z hw read rr g.toLr_map_d g.image ll
  obtain_dep ⟨H,lh⟩ := ja_value_exists_l K R δ
  obtain_dep ⟨x,cx,loc,out⟩ := g.predicate_low_l Z hw read rr pred.2.1 ll sq miss
  have hered := dj_bounded_hered_l C hw wd cd (v := v) g.upper sq cx loc
  have xh := (pred.level_l C hw wd cd id' lh (fun _ h => h) x).mpr hered
  have ld := (ZFC.hartogs_regular_l I C hw inf hd).isLimitOrdinal
  obtain_dep ⟨a,X,Y,ad,gap⟩ := ra_first_gap_l Z g.height ld ll lh g.above xh
    ((ra_bounded_iff_l sq).mpr loc) out
  have ht := g.predicate_height_l C hw ct wt it pred.2.1 pred.1 ln nt ll
  have le := (g.toLr_map_d.limit_l Z hw g.image).mpr lim
  have rel : M.IsSetRelationOn I R κ := by
    refine ⟨pred.1.1,fun u w edge => ?_⟩
    obtain ⟨ui,wi⟩ := pred.1.2 u w edge
    exact ⟨g.limit.1.transitive i ik u ui,g.limit.1.transitive i ik w wi⟩
  exact ⟨L,N,a,X,Y,ik,pred,rr,ll,nt,ln,
    (fun _ _ _ bc lu => lr_predicate_map_l Z hw read rr g.toLr_map_d bc lu),ht,ad,gap,
    g.gap_cardinal_l C hw ct wt it pred.2.1 pred.1 ln nt ll gap,
    fun _ _ _ be tr tx fx inj => g.gap_small_l C hw ct wt it pred.2.1 pred.1 ln nt gap be tr tx fx inj,
    gap.number_l Z le ll ht hw g.above rel⟩

end YesMetaZFC.SetTheory.InnerModel

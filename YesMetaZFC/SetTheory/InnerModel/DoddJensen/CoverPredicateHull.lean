import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateCollapse
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMissingExtension
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateSupport

/-! # 最小覆盖反例在有界关系谓词上的首个遗漏层
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ κ δ τ η i R L N B j A a X Y T b f H E F P Q S U V : M.Domain}
  {Φ : List Lr_formula}

structure Dj_predicate_gap_d (p : M.Models KP) (ω i R κ η τ j L N a X Y : M.Domain) : Prop where
  support : M.mem i κ
  fixed : Rd_entry_d R R j
  source : Ja_value_d R η L
  target : Ja_value_d R τ N
  move : Rd_entry_d L N j
  elementary : Dj_elementary_d p ω L N j
  height : Ra_height_d η L
  gap : Ra_first_gap_d R η L a X Y
  cardinal : Dj_no_collapse_d p η X
  recover : ∀ {T b f}, M.mem b η → M.TransitiveSet T → M.mem T X → M.mem f X →
    M.IsSetInjectionFromTo (kp_pair_l p) f T b → M.mem T L

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 将原图限制到低层。比较时只搬运低层的表。 -/
theoremₛ Dj_predicate_gap_d.restrict_l (hw : M.IsOmega ω)
    (g : Dj_predicate_gap_d k ω i R κ η τ j L N a X Y) :
    ∃ r, M.IsRestrictionOf I r j L ∧ Dj_gap_map_d k ω R η L a X Y N r := by
  obtain_dep ⟨_,_,_,_,r,src,dst,res,map⟩ := g.elementary
  haveₛ
    tr := (ja_value_trans_l K) via [g.source]
    tn := (ja_value_trans_l K) via [g.target]
  exact ⟨r,res,g.gap,hw,g.source,g.height,map.1,
    fun {_ φ} d c => smap_delta_l I Z hw tr tn src dst map φ c d⟩

end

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

variable (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
  (id' : M.mem i δ) (pred : Dj_local_pred_d k ω i δ R)
local_alias "d" => (⟨δ,dj_core_ordinal_l Z δ hd.1⟩ : D.Domain)
include hw inf hd id' pred

theoremₛ Dj_lift_d.predicate_gap_l {t : D.Domain} (ct : D.IsCardinal J t)
    (g : Dj_lift_d k ω μ δ κ t.val η B j A Φ)
    (ik : M.mem i κ) (rr : Rd_entry_d R R j) (ll : Ja_value_d R η L)
    (ln : Rd_entry_d L N j) (lev : Ja_value_d R t.val N) (elem : Dj_elementary_d k ω L N j)
    (sq : M.IsCartesianProduct I Q κ κ) (missing : Dj_missing_d k ω κ Q A) :
    ∃ a X Y, M.mem a δ ∧ Dj_predicate_gap_d k ω i R κ η t.val j L N a X Y := by
  have reg := ZFC.hartogs_regular_l I C hw inf hd
  have cd := (dj_core_regular_l C hw (v := d) reg).isCardinal
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  obtain_dep ⟨_,_,_,_,lt,dt,_⟩ := g.slice
  have wt := lt.1.transitive δ dt ω wd
  have it := lt.1.transitive δ dt i id'
  have core := pred.2.1
  obtain_dep ⟨x,cx,loc,out⟩ := g.predicate_low_l Z hw ln (core.jensen_l Z hw lt.1 lev) sq missing
  let v : D.Domain := ⟨κ,dj_core_ordinal_l Z κ g.limit.1⟩
  obtain_dep ⟨H,lh⟩ := ja_value_exists_l K R δ
  have region := pred.level_l C hw wd cd id' lh (fun _ h => h)
  have xh := (region x).mpr (dj_bounded_hered_l C hw wd cd (v := v) g.upper sq cx loc)
  obtain_dep ⟨a,X,Y,ad,gap⟩ := ra_first_gap_l Z g.height reg.isLimitOrdinal ll lh g.above xh
    ((ra_bounded_iff_l sq).mpr loc) out
  exact ⟨a,X,Y,ad,ik,rr,ll,lev,ln,elem,g.predicate_height_l C hw ct wt it core pred.1 ln lev ll,
    gap,g.gap_cardinal_l C hw ct wt it core pred.1 ln lev ll gap,
    fun {_ _ _} => g.gap_small_l C hw ct wt it core pred.1 ln lev gap⟩

variable (wm : M.mem ω μ) (bad : Dj_failure_d k ω μ τ H) (no : ¬ Im_measurable_d Z)
  (extra : M.CardinalLessOrEqual I V μ)
include wm bad no extra

/-- 可以指定任意 μ 小的一组参数，并同时获得遗漏关系、两端的真值映射和
在前驱层内小传递集的还原。 -/
theoremₛ Dj_failure_d.predicate_hull_l (Φ : List Lr_formula) :
    ∃ κ η B j A Q U S P E F L N a X Y,
      Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ ∧
      (∀ y, M.mem y H → ∃ x, Rd_entry_d x y j) ∧ (∀ y, M.mem y V → ∃ x, Rd_entry_d x y j) ∧
      M.mem a δ ∧ Dj_predicate_gap_d k ω i R κ η τ j L N a X Y := by
  let p : Lr_formula := ⟨3,ja_value_m .newest (.bound 1) (.bound 2),by simp -implicitDefEqProofs⟩
  obtain_dep ⟨N,lev⟩ := ja_value_exists_l K R τ
  have dt := bad.successor_below_l C hw inf hd
  obtain_dep ⟨V₀,small,sub,chart⟩ := dj_chart_reserve_l C hw inf hd
    ⟨δ,ja_value_ordinals_l K bad.ordinal lev δ dt⟩ extra
  obtainₛ V₁,add := ⟪V₀ ∪ {i}⟫
  obtainₛ V₂,put := ⟪V₁ ∪ {R}⟫
  have sm := ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf small add) put
  obtain_dep ⟨κ,η,B,j,A,Q,U,S,P,E,F,g,cover,hit,fail⟩ :=
    bad.missing_hull_l C hw inf wm hd no sm (p :: Φ)
  have base y hy := hit y ((put y).mpr (.inl hy))
  have reach y hy := base y ((add y).mpr (.inl hy))
  obtain ⟨ik,rr⟩ := g.toDj_hull_map_d.fix_relation_l Z hw id' pred.1
    (base i ((add i).mpr (.inr rfl))) (hit R ((put R).mpr (.inr rfl)))
  obtain_dep ⟨L,ll⟩ := ja_value_exists_l K R η
  obtain_dep ⟨N',ln,ly⟩ := lr_predicate_map_l Z hw (show p ∈ p :: Φ from List.mem_cons_self ..)
    rr g.toLr_map_d g.image ll
  obtain rfl := ja_value_unique_l K lev ly
  have elem := chart.elementary_l C hw g.toDj_hull_map_d reach ln ⟨κ,ja_value_ordinals_l K g.height ll κ g.above⟩
  have miss : Dj_missing_d k ω κ Q A := Classical.byContradiction fun none =>
    fail fun x cx low => Classical.byContradiction fun out => none ⟨x,cx,low,out⟩
  have ct := bad.cardinal_l Z hw inf.1.1
  obtain_dep ⟨a,X,Y,ad,gap⟩ :=
    g.toDj_lift_d.predicate_gap_l C hw inf hd id' pred ct ik rr ll ln lev elem g.square miss
  have thin := g.toDj_lift_d.restrict_l (Ψ := Φ) (fun _ h => List.mem_cons_of_mem p h)
  exact ⟨κ,η,B,j,A,Q,U,S,P,E,F,L,N,a,X,Y,{g with toDj_lift_d := thin},
    cover,fun y hy => reach y (sub y hy),ad,gap⟩

end YesMetaZFC.SetTheory.InnerModel

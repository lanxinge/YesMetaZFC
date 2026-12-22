import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestMinimum
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateSync
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTestRange
import YesMetaZFC.SetTheory.Collapse.RelationSequence

/-! # 有界谓词分支的一级提升

对不可数正则 μ，两条反射链给出良基性。常值图经坍塌延伸原图，
规范壳排除低支撑生成，故第一投影至少为 η。还得到可定义的新一元子集和最小测试等级。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ η τ B j A i R L N a X Y : M.Domain} {Φ : List Lr_formula}
  (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
  (lift : Dj_lift_d k ω μ δ κ τ η B j A Φ)
  (gap : Dj_predicate_gap_d i R κ η j L N a X Y)
  (cr : Dj_core_d k ω R) (rel : M.IsSetRelationOn I R i)
include hw inf lift gap cr rel

def Dj_level_lift_d (l : M.Models KP) (R η X j : M.Domain) : Prop :=
  ∃ U g, Ra_level_d R U ∧ Spred_s1_emb_d (kp_pair_l l) X R U R g ∧ Ra_cofinal_d U g ∧
    ∀ x, M.mem x η → ∀ y, Rd_entry_d x y j ↔ Rd_entry_d x y g

/-- 同一结构码上，低有限幂的 Σ₁ 表全部可搬运，但已有一个一元定义超出这部分表。 -/
def Dj_gap_tables_d (l : M.Models KP) (ω i R η L X Y : M.Domain) : Prop :=
  ∃ c S ρ p, Spred_d (kp_pair_l l) c X R S ∧ Ra_p1_d l ω c X ρ p ∧ M.MemberSubset η ρ ∧
  (∃ u W, M.mem i u ∧ M.mem ω u ∧ M.mem u η ∧ M.IsLimitOrdinal u ∧ M.mem W Y ∧
    M.MemberSubset W u ∧ ¬ M.mem W L ∧ ¬ M.mem W X ∧
    Ra_def_subset_d (kp_pair_l l) ω c X u W ∧ ¬ Ra_s1_subset_d (kp_pair_l l) ω c X u W) ∧
  (∃ γ O n G H, M.IsOrdinal γ ∧ Ra_order_value_d R γ X O ∧ Ra_degree_d l ω R X O η L n G H) ∧
  ∀ v n, M.mem v η → M.mem n ω → ∃ D, M.mem D L ∧ M.IsFunctionSpace (kp_pair_l l) D n v ∧
  ∀ ⦃a m F r b f u i⦄, Ss1_formula_d (kp_pair_l l) ω a m F r → M.mem b ω →
  M.IsSetFunctionFromTo (kp_pair_l l) f b X → M.mem u X → M.mem i ω →
  ∃ T, M.mem T L ∧ ∀ x, M.mem x T ↔ M.mem x D ∧ Ssk_wit_d (kp_pair_l l) ω c X u a i f x

omit inf cr in
private theoremₛ Dj_lift_d.gap_image_l {r D E} (res : M.IsRestrictionOf I r j L)
    (m : Dj_gap_map_d k ω R η L a X Y N r) (raw : Dj_gap_raw_d η X X r D E)
    (wf : Wf_rel_d D E) : Dj_level_lift_d k R η X j := by
  have family := m.family_l Z
  obtain_dep ⟨c,T,S,F,q,good⟩ := family.quotient_l Z raw
  obtain_dep ⟨U,H,iso⟩ := wc_iso_exists_l k (ZF.separates_l Z) (good.mpr wf) (q.ext_l Z family)
  obtain_dep ⟨J,h⟩ := q.principal_l Z family
  obtain_dep ⟨g,map,read,ext⟩ := h.collapse_l Z iso family q
  have co := (h.cofinal_image_l Z iso family q read).1
  have agree x (xe : M.mem x η) y : Rd_entry_d x y j ↔ Rd_entry_d x y g := by
    have xl := ((gap.height x).mp xe).1
    refine ⟨fun xy => ext xe ((res.2 x y).mpr ⟨xl,xy⟩),fun xy => ?_⟩
    obtain_dep ⟨z,_,xz⟩ := m.inject.1.2.2 x xl
    exact map.inject.1.1.2 x z y (ext xe xz) xy ▸ ((res.2 x z).mp xz).2
  -- 先由序数上的一致性固定支撑，再逐对固定谓词。
  have ie := lift.height.transitive κ lift.above i gap.support
  have ix := ja_value_ordinals_l K m.ordinal m.level i (m.above i ie)
  have rx := (ja_value_closed_l K m.ordinal m.level).relation_l k ix rel
  obtain_dep ⟨P,_,rp⟩ := map.inject.1.2.2 R rx
  have fix x (xk : M.mem x κ) :=
    (agree x (lift.height.transitive κ lift.above x xk) x).mp (lift.fixed x xk)
  have pr := map.fixed_relation_l Z rp (fix i gap.support)
    (fun x xi => fix x (lift.limit.1.transitive i gap.support x xi)) rel
  subst P
  obtain ⟨target,emb⟩ := map.level_l Z rp m.ordinal m.level iso.transitive co hw
  exact ⟨U,g,target,emb,co,agree⟩

omit inf cr in
/-- 两条链已排除下降反证。常值像的坍塌给出真正的共尾 Σ₁ 提升。 -/
theoremₛ Dj_lift_d.predicate_lift_l (wm : M.mem ω μ) (reg : M.IsRegularCardinal I μ)
    (prep : Dj_prepared_d k ω μ B j) : Dj_level_lift_d k R η X j := by
  obtain_dep ⟨r,res,m⟩ := gap.restrict_l Z hw lift.toLr_map_d
  obtain_dep ⟨D,E,raw⟩ := dj_gap_raw_l Z η X X r
  have wf := prep.well_founded_l C hw wm reg lift.toLr_map_d lift.image gap.fixed gap.move
    gap.source gap.gap res (ja_step_spec_l K gap.gap.step).2.1 raw
  exact lift.gap_image_l C hw gap rel res m raw wf

/-- 若原始代表关系良基，取商、坍塌、恢复目标层并反推出 j[η] 的小覆盖。 -/
theoremₛ Dj_lift_d.gap_descent_l {u s p} (ue : M.mem u η) (us : M.SuccessorOf s u)
    (gen : Ra_generated_d k ω R X s p) :
    ∃ r D E f, M.IsRestrictionOf I r j L ∧ Dj_gap_raw_d η X X r D E ∧ Fn0_d ω D f ∧ Wf_desc_d E f := by
  obtain_dep ⟨r,res,m⟩ := gap.restrict_l Z hw lift.toLr_map_d
  obtain_dep ⟨D,E,raw⟩ := dj_gap_raw_l Z η X X r
  suffices bad : ¬ Wf_rel_d D E by
    apply Classical.byContradiction
    intro none
    exact bad (wf_of_no_desc_l Z (ZFC.dc_l I C hw) fun f fn desc => none ⟨r,D,E,f,res,raw,fn,desc⟩)
  intro wf
  obtain_dep ⟨U,g,target,emb,_,agree⟩ := lift.gap_image_l C hw gap rel res m raw wf
  exact lift.large ((lift.small u ue).generated_l C hw inf lift.height ue us cr
    m.ordinal m.level gen target emb agree)

/-- 在实际覆盖反例处，或者下降链的可数坐标集逃出当前壳，
或者所有能在 L 中小编号的域上的内部 Σ₁ 表均已属于 L。 -/
theoremₛ Dj_lift_d.gap_alternative_l :
    (∃ r w O, M.IsRestrictionOf I r j L ∧ Dj_gap_bad_d ω η X r w O ∧
      M.CardinalLessOrEqual I O ω ∧ M.MemberSubset O τ ∧
      ∃ s, M.mem s O ∧ ¬ ∃ x, Rd_entry_d x s j) ∨
    (∃ c S ρ p, Spred_d I c X R S ∧ Ra_p1_d k ω c X ρ p ∧ M.MemberSubset η ρ ∧
      ∀ ⦃v f D T⦄, M.mem v η → M.mem f L → M.IsSetInjectionFromTo I f D v →
        Ra_s1_subset_d I ω c X D T → M.mem T L) := by
  have ie := lift.height.transitive κ lift.above i gap.support
  obtain_dep ⟨c,S,ρ,p,hs,hp,cases'⟩ := gap.gap.projection_l Z hw gap.source gap.height ie rel
  rcases cases' with ⟨_,u,s,_,_,_,_,_,ue,_,us,_,_,_,gen,_⟩ | high
  · obtain_dep ⟨r,D,E,w,res,raw,fn,desc⟩ := lift.gap_descent_l C hw inf gap cr rel ue us gen
    obtain_dep ⟨O,pts,small⟩ := raw.points_l Z hw fn
    have bad := dj_gap_bad_iff_l.mpr ⟨D,E,raw,fn,desc,pts⟩
    have j₀ := lift.toLr_map_d
    obtain_dep ⟨_,_,_,V,_,_,_,_,e,_⟩ := j₀.graph
    have map : Ra_delta_map_d k B V j := ⟨e.1,fun {_ φ} d c => j₀.delta_l Z hw φ c d⟩
    have lx := ja_value_mono_l K gap.gap.above gap.source gap.gap.level
    refine .inl ⟨r,w,O,res,bad,small,?_,bad.omits_l Z hw map fun x y xy =>
      ((res.2 x y).mp xy).imp_left (lx x)⟩
    intro s so
    obtain_dep ⟨n,_,p,f,np,tag⟩ := (pts s).mp so
    obtain_dep ⟨x,px⟩ := (raw.domain p).mp (fn.bound_l np).2
    have xt := (j₀.mem_l Z hw ((res.2 _ _).mp x.move).2 lift.image).mp x.low
    obtain_dep ⟨_,_,_,_,lim,_⟩ := lift.slice
    exact (kpair_injective_l M px tag).2 ▸ lim.1.transitive x.image xt x.pt x.index
  · right
    balance via [hs,hp,high]

/-- 预留的早期壳排除了下降链，故第一投影至少为 η。
在首个遗漏的宏后继中，另可取得超出正 Σ₁ 截面的新一元定义。 -/
theoremₛ Dj_lift_d.predicate_tables_l (wm : M.mem ω μ) (reg : M.IsRegularCardinal I μ)
    (prep : Dj_prepared_d k ω μ B j) : Dj_gap_tables_d k ω i R η L X Y := by
  rcases lift.gap_alternative_l C hw inf gap cr rel with low | high
  · obtain_dep ⟨r,w,O,res,chain,_⟩ := low
    obtain_dep ⟨D,E,raw,fn,desc,_⟩ := dj_gap_bad_iff_l.mp chain
    have wf := prep.well_founded_l C hw wm reg lift.toLr_map_d lift.image gap.fixed gap.move
      gap.source gap.gap res (ja_step_spec_l K gap.gap.step).2.1 raw
    exact (wf_no_desc_l Z hw wf fn desc).elim
  · -- 对给定的内部公式逐次取表，避免引入一张全真值表。
    obtain_dep ⟨c,S,ρ,p,hs,hp,er,_⟩ := high
    have ie := lift.height.transitive κ lift.above i gap.support
    obtain_dep ⟨u,W,iu,wu,ue,lu,wy,sub,wl,wx,defW⟩ :=
      gap.gap.definable_l Z hw gap.source gap.height ie hs
    have fail : ¬ Ra_s1_subset_d I ω c X u W :=
      fun test => hp.1.2.2 u (er u ue) ⟨W,wx,test⟩
    have a₀ := gap.gap.ordinal
    have x₀ := gap.gap.level
    obtain_dep ⟨γ,O,og,ord⟩ := ja_order_rep_l Z a₀ x₀
    have ux := ja_value_ordinals_l K a₀ x₀ u (gap.gap.above u ue)
    obtain_dep ⟨n,G,H,degree⟩ := ra_degree_exists_l Z hw a₀ x₀
      (ja_value_closed_l K a₀ x₀) (ra_order_coherence_l K og ord).2.1 hs ue
      (ja_value_trans_l K x₀ u ux) wl defW
    refine ⟨c,S,ρ,p,hs,hp,er,⟨u,W,iu,wu,ue,lu,wy,sub,wl,wx,defW,fail⟩,
      ⟨γ,O,n,G,H,og,ord,degree⟩,?_⟩
    intro v n ve nw
    have lim := gap.height.limit_l K gap.source ⟨v,ve⟩
    obtain_dep ⟨D,dl,space,keep⟩ := gap.gap.power_l Z hw lim gap.source gap.height ve nw
    refine ⟨D,dl,space,?_⟩
    intro a l F r b f u i ha bw fn ux iw
    obtainₛ T,read := ⟪x ∈ D | Ssk_wit_d(ω,c,X,u,a,i,f,x)⟫ using I
    have defT : Ra_s1_subset_d I ω c X D T := ⟨a,l,F,r,b,f,u,i,ha,bw,fn,ux,iw,read⟩
    exact ⟨T,keep dl (fun _ h => h) (.inr ⟨c,S,ρ,hs,hp.1,er,defT⟩),read⟩

/-- 纸面的 n=m+1>1 情形。内部下标从零起算，保留前一级的真实操作与求值表。 -/
def Dj_high_test_d (l : M.Models KP) (ω i R η L X : M.Domain) : Prop :=
  ∃ c E γ O n G H m S T, Spred_d (kp_pair_l l) c X R E ∧ M.IsOrdinal γ ∧
    Ra_order_value_d R γ X O ∧ Ra_degree_d l ω R X O η L n G H ∧
    M.SuccessorOf n m ∧ Ra_grade_d l ω R X O m S T ∧ Ra_jump_d l X O T G ∧
    ∃ u s p, M.mem i u ∧ M.mem ω u ∧ M.mem u η ∧ M.IsLimitOrdinal u ∧
      M.SuccessorOf s u ∧ Ra_thull_d X G s R p X

/-- 逐项保存一级操作的提升已给出矛盾，故最小测试等级严格高于一级。
这里的一级也允许检查规范选值失败。 -/
theoremₛ Dj_lift_d.high_test_l (image : Dj_level_lift_d k R η X j)
    (tables : Dj_gap_tables_d k ω i R η L X Y) : Dj_high_test_d k ω i R η L X := by
  obtain_dep ⟨c,E,_,_,sx,_,_,_,⟨γ,O,n,G,H,og,ord,degree⟩,_⟩ := tables
  have ie := lift.height.transitive κ lift.above i gap.support
  obtain_dep ⟨u,s,p,iu,wu,ue,lu,us,gen⟩ := degree.generated_l Z hw gap.source gap.height ie rel
    gap.gap og ord sx
  rcases degree.1.unfold_l.2.2 with ⟨zero,flag⟩ | ⟨m,_,S,T,mn,prev,jump⟩
  · obtain_dep ⟨U,g,⟨b,ob,ly⟩,⟨c',E',d,P,src,sy,f⟩,_,agree⟩ := image
    obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 sx src
    obtain_dep ⟨β,Q,oβ,ord'⟩ := ja_order_rep_l Z ob ly
    obtainₛ D,space := ⟪ω ⟶ U⟫ using I
    obtain_dep ⟨F,T,h,_⟩ := ra_grade_exists_l Z hw ob ly oβ ord' sy space n degree.1.unfold_l.1
    have comm := f.sw_flag_l Z gap.gap.ordinal gap.gap.level ob ly og ord oβ ord' sx sy flag (h.zero_l zero)
    exact (lift.large ((lift.small u ue).test_generated_l C hw inf lift.height ue us cr gap.gap.ordinal
      gap.gap.level ob ly sx sy (f.s0_l I) gen oβ ord' h comm agree)).elim
  · exact ⟨c,E,γ,O,n,G,H,m,S,T,sx,og,ord,degree,mn,prev,jump,u,s,p,iu,wu,ue,lu,us,gen⟩

end YesMetaZFC.SetTheory.InnerModel

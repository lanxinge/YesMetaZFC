import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateHull
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateDescent
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateRange
import YesMetaZFC.SetTheory.Collapse.RelationSequence

/-! # 有界谓词分支的一级提升

首个遗漏的前驱层若能用一段低序数与单个参数生成，则每个相应的
代表关系都必须不良基。否则常值图经坍塌延伸原图，规范壳给出被禁止的覆盖。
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
  (gap : Dj_predicate_gap_d k ω i R κ η τ j L N a X Y)
  (cr : Dj_core_d k ω R) (rel : M.IsSetRelationOn I R i)
include hw inf lift gap cr rel

/-- 若原始代表关系良基，取商、坍塌、恢复目标层并反推出 j[η] 的小覆盖。 -/
theoremₛ Dj_lift_d.gap_descent_l {u s p} (ue : M.mem u η) (us : M.SuccessorOf s u)
    (gen : Ra_generated_d k ω R X s p) :
    ∃ r D E f, M.IsRestrictionOf I r j L ∧ Dj_gap_raw_d η X r D E ∧ Fn0_d ω D f ∧ Wf_desc_d E f := by
  obtain_dep ⟨r,res,m⟩ := gap.restrict_l Z hw
  obtain_dep ⟨D,E,raw⟩ := m.raw_l Z
  suffices bad : ¬ Wf_rel_d D E by
    apply Classical.byContradiction
    intro none
    exact bad (wf_of_no_desc_l Z (ZFC.dc_l I C hw) fun f fn desc => none ⟨r,D,E,f,res,raw,fn,desc⟩)
  intro wf
  obtain_dep ⟨c,T,S,F,q,good⟩ := m.quotient_l Z raw
  obtain_dep ⟨U,H,iso⟩ := wc_iso_exists_l k (ZF.separates_l Z) (good.mpr wf) (q.ext_l Z m)
  obtain_dep ⟨J,h⟩ := q.principal_l Z m
  obtain_dep ⟨g,map,co,ext⟩ := h.collapse_l Z iso m q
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

omit lift gap cr rel in
/-- 从最小反例和局部底集出发，先固定谓词，再允许任意 μ 小的预留集。
下降链给出预留集之外的坐标。另一分支对每个内部有限幂实际构造低真值表。 -/
theoremₛ Dj_failure_d.seed_alternative_l {H t U}
    (wm : M.mem ω μ) (hd : M.IsHartogsNumber I δ μ)
    (bad : Dj_failure_d k ω μ τ H) (no : ¬ Im_measurable_d Z)
    (td : M.mem t δ) (seed : Dj_local_seed_d k ω t δ U) :
    ∃ i R, M.mem i δ ∧ Dj_local_pred_d k ω i δ R ∧
      ∀ (Φ : List Lr_formula) V, M.CardinalLessOrEqual I V μ →
      ∃ κ η B j A L N a X Y, Dj_lift_d k ω μ δ κ τ η B j A Φ ∧
        (∀ y, M.mem y H → ∃ x, Rd_entry_d x y j) ∧ (∀ y, M.mem y V → ∃ x, Rd_entry_d x y j) ∧
        M.mem a δ ∧ Dj_predicate_gap_d k ω i R κ η τ j L N a X Y ∧
        ((∃ r w O, M.IsRestrictionOf I r j L ∧ Dj_gap_bad_d ω η X r w O ∧
          M.CardinalLessOrEqual I O ω ∧ M.MemberSubset O τ ∧
          ∃ s, M.mem s O ∧ ¬ M.mem s V ∧ ¬ M.mem s H ∧ ¬ M.mem s κ ∧ ¬ ∃ x, Rd_entry_d x s j) ∨
        (∃ c S ρ p, Spred_d I c X R S ∧ Ra_p1_d k ω c X ρ p ∧ M.MemberSubset η ρ ∧
          ∀ v n, M.mem v η → M.mem n ω → ∃ D, M.mem D L ∧ M.IsFunctionSpace I D n v ∧
          ∀ ⦃a l F r b f u i⦄, Ss1_formula_d I ω a l F r → M.mem b ω →
            M.IsSetFunctionFromTo I f b X → M.mem u X → M.mem i ω →
            ∃ T, M.mem T L ∧ ∀ x, M.mem x T ↔ M.mem x D ∧ Ssk_wit_d I ω c X u a i f x)) := by
  let d : (dj_core_model_l Z ω).Domain := ⟨δ,dj_core_ordinal_l Z δ hd.1⟩
  have reg := ZFC.hartogs_regular_l I C hw inf hd
  have card := (dj_core_regular_l C hw (v := d) reg).isCardinal
  obtain_dep ⟨i,R,id',pred⟩ := seed.predicate_l C hw card td
  have pr : Dj_local_pred_d k ω i δ R := pred
  refine ⟨i,R,id',pr,?_⟩
  intro Φ V small
  -- 预留集 V 在选定谓词后给出，下降链的坐标集则取决于壳本身。
  obtain_dep ⟨κ,η,B,j,A,_,_,_,_,_,_,L,N,a,X,Y,g,cover,hit,ad,gap⟩ :=
    bad.predicate_hull_l C hw inf hd id' pr wm no small Φ
  have h := g.toDj_lift_d
  refine ⟨κ,η,B,j,A,L,N,a,X,Y,h,cover,hit,ad,gap,?_⟩
  rcases h.gap_alternative_l C hw inf gap pr.2.1 pr.1 with low | high
  · obtain_dep ⟨r,w,O,res,chain,sm,sub,s,so,out⟩ := low
    exact .inl ⟨r,w,O,res,chain,sm,sub,s,so,fun sv => out (hit s sv),fun sh => out (cover s sh),
      fun sk => out ⟨s,h.fixed s sk⟩,out⟩
  · -- 对给定的内部公式逐次取表，避免引入一张全真值表。
    obtain_dep ⟨c,S,ρ,p,hs,hp,er,_⟩ := high
    refine .inr ⟨c,S,ρ,p,hs,hp,er,?_⟩
    intro v n ve nw
    have lim := gap.height.limit_l K gap.source ⟨v,ve⟩
    obtain_dep ⟨D,dl,space,keep⟩ := gap.gap.power_l Z hw lim gap.source gap.height ve nw
    refine ⟨D,dl,space,?_⟩
    intro a l F r b f u i ha bw fn ux iw
    obtainₛ T,read := ⟪x ∈ D | Ssk_wit_d(ω,c,X,u,a,i,f,x)⟫ using I
    have defT : Ra_s1_subset_d I ω c X D T := ⟨a,l,F,r,b,f,u,i,ha,bw,fn,ux,iw,read⟩
    exact ⟨T,keep dl (fun _ h => h) (.inr ⟨c,S,ρ,hs,hp.1,er,defT⟩),read⟩

end YesMetaZFC.SetTheory.InnerModel

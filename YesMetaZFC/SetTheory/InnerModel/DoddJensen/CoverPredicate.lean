import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTestLift
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTestPreservation

/-! # Dodd–Jensen 覆盖的固定有界谓词分支

若 Hδ(K) 有小传递底集，以其编码谓词取首个遗漏层。最小测试等级的
前一级给出良基的代表商，常值图再保持一级。生成性遂把原本不能覆盖的
j[η] 放入一个背景大小不超过 μ 的核心模型集合。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A i R L N a X Y H t U : M.Domain} {Φ : List Lr_formula}
  (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (wm : M.mem ω μ) (reg : M.IsRegularCardinal I μ)
include hw wm reg

theoremₛ Dj_lift_d.no_high_test_l (lift : Dj_lift_d k ω μ δ κ τ η B j A Φ)
    (gap : Dj_predicate_gap_d i R κ η j L N a X Y)
    (cr : Dj_core_d k ω R) (rel : M.IsSetRelationOn I R i) (prep : Dj_prepared_d k ω μ B j)
    (high : Dj_high_test_d k ω i R η L X) : False := by
  obtain_dep ⟨r,res,h,⟨target⟩,u,s,p,ue,us,gen⟩ := lift.high_target_l C hw wm reg gap rel prep high
  obtain_dep ⟨b,ob,ly⟩ := (target.los_l Z).level_l Z hw
  obtain_dep ⟨β,P,oβ,ord⟩ := ja_order_rep_l Z ob ly
  obtainₛ E,space := ⟪ω ⟶ target.U⟫ using I
  obtain_dep ⟨F,D,grade,_⟩ := ra_grade_exists_l Z hw ob ly oβ ord target.model space h.n h.degree.1.unfold_l.1
  have comm := target.preserve_l Z ob ly oβ ord grade
  have agree x (xe : M.mem x η) y : Rd_entry_d x y j ↔ Rd_entry_d x y target.g := by
    have xl := ((h.height x).mp xe).1
    refine ⟨fun xy => target.extend xe ((res.2 x y).mpr ⟨xl,xy⟩),fun xy => ?_⟩
    obtain_dep ⟨z,_,xz⟩ := h.inject.1.2.2 x xl
    exact target.map.inject.1.1.2 x z y (target.extend xe xz) xy ▸ ((res.2 x z).mp xz).2
  have inf : M.IsInfiniteCardinal I ω μ :=
    ⟨reg.isCardinal,ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive ω wm)⟩
  have map := ((target.los_l Z).elementary_l Z).s0_l I
  exact lift.large ((lift.small u ue).test_generated_l C hw inf lift.height ue us cr h.ordinal h.level
    ob ly h.model target.model map gen oβ ord grade comm agree)

local_alias "D" => dj_core_model_l Z ω
local_alias "J" => kp_pair_l (ZF.modelsKP (dj_core_zf_l Z hw))

/-- 有界谓词完备性。无论一份低编码在 J[R] 何处出现，它都已在 Jη[R] 中。
不要求 R 生成整个遗传片段。 -/
theoremₛ Dj_lift_d.predicate_complete_l {v : D.Domain} (ct : D.IsCardinal J v)
    (g : Dj_lift_d k ω μ δ κ v.val η B j A Φ) (prep : Dj_prepared_d k ω μ B j)
    (ik : M.mem i κ) (rr : Rd_entry_d R R j) (cr : Dj_core_d k ω R)
    (rel : M.IsSetRelationOn I R i) (ll : Ja_value_d R η L) :
    M.mem L B ∧ M.MemberSubset L A ∧ Ra_height_d η L ∧
      ∀ ⦃u x⦄, M.mem u η → Ra_bounded_d u x → Ja_member_d R x → M.mem x L := by
  have m := g.toLr_map_d
  obtain_dep ⟨N,ln,lev⟩ := lr_predicate_map_l Z hw rr m g.image ll
  obtain_dep ⟨G,V,ag,rank,lim,_,read⟩ := g.slice
  have wt := (m.mem_l Z hw (m.omega_l Z hw) g.image).mp (g.height.transitive κ g.above ω
    (g.limit.1.transitive μ g.lower ω wm))
  have it := (m.mem_l Z hw (g.fixed i ik) g.image).mp (g.height.transitive κ g.above i ik)
  have ht := g.predicate_height_l C hw ct wt it cr rel ln lev ll
  refine ⟨m.src_l ln,?_,ht,?_⟩
  · intro x xl
    obtain_dep ⟨y,xy⟩ := m.value_l (m.trans L (m.src_l ln) x xl)
    have yn := (m.mem_l Z hw xy ln).mp xl
    have hy := ((cr.predicate_part_l C hw wt ct it lev rel y).mp yn).1
    exact (m.mem_l Z hw xy ag).mpr ((read y (hy.rank_l Z hw ct rank)).mpr
      ((cr.jensen_l Z hw lim.1 lev).transitive_l Z yn))
  intro u x ue low hx
  apply Classical.byContradiction
  intro out
  obtain_dep ⟨a,X,Y,first⟩ := hx.bounded_gap_l Z hw g.height ll ue low out
  have gap : Dj_predicate_gap_d i R κ η j L N a X Y := ⟨ik,rr,ll,ln,ht,first⟩
  have inf : M.IsInfiniteCardinal I ω μ :=
    ⟨reg.isCardinal,ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive ω wm)⟩
  have image := g.predicate_lift_l C hw gap rel wm reg prep
  have tables := g.predicate_tables_l C hw inf gap cr rel wm reg prep
  exact g.no_high_test_l C hw wm reg gap cr rel prep (g.high_test_l C hw inf gap cr rel image tables)

variable (hd : M.IsHartogsNumber I δ μ) (no : ¬ Im_measurable_d Z)
include hd no

/-- 不可数正则大小的最小反例排除所有小底集见证。 -/
theoremₛ Dj_failure_d.no_seed_l (bad : Dj_failure_d k ω μ τ H)
    (td : M.mem t δ) (seed : Dj_local_seed_d k ω t δ U) : False := by
  have inf : M.IsInfiniteCardinal I ω μ :=
    ⟨reg.isCardinal,ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive ω wm)⟩
  let d : D.Domain := ⟨δ,dj_core_ordinal_l Z δ hd.1⟩
  have cd := (dj_core_regular_l C hw (v := d) (ZFC.hartogs_regular_l I C hw inf hd)).isCardinal
  obtain_dep ⟨i,R,id',rel,cr,total⟩ := seed.predicate_l C hw cd td
  obtainₛ V,add := ⟪μ ∪ {i}⟫
  obtainₛ W,put := ⟪V ∪ {R}⟫
  have sm := ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf
    (ZF.exists_inclusionInjection Z I (fun _ h => h)) add) put
  obtain_dep ⟨κ,η,B,j,A,Q,_,_,_,_,_,g,prep,_,hit,miss⟩ := bad.missing_hull_l C hw inf wm hd no sm []
  obtain ⟨ik,rr⟩ := g.toDj_hull_map_d.fix_relation_l Z hw id' rel
    (hit i ((put i).mpr (.inl ((add i).mpr (.inr rfl))))) (hit R ((put R).mpr (.inr rfl)))
  obtain_dep ⟨L,ll⟩ := ja_value_exists_l K R η
  have ct := bad.cardinal_l Z hw inf.1.1
  obtain ⟨_,sub,_,full⟩ := g.toDj_lift_d.predicate_complete_l C hw wm reg ct (prep reg) ik rr cr rel ll
  apply miss
  intro x cx low
  let v : D.Domain := ⟨κ,dj_core_ordinal_l Z κ g.limit.1⟩
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  exact sub x (full g.above ((ra_bounded_iff_l g.square).mpr low)
    (total x (dj_bounded_hered_l C hw wd cd (v := v) g.upper g.square cx low)))

/-- 固定谓词分支的单份覆盖，大小在背景宇宙中计算。 -/
theoremₛ dj_seed_cover_l (td : M.mem t δ) (seed : Dj_local_seed_d k ω t δ U)
    (oa : M.IsOrdinal a) (sub : M.MemberSubset X a) (small : M.CardinalLessOrEqual I X μ) :
    Dj_cover_d k ω μ X := by
  apply Classical.byContradiction
  intro fail
  obtain_dep ⟨_,_,bad⟩ := dj_first_failure_l Z oa (show Dj_uncovered_d k ω μ a from ⟨X,sub,small,fail⟩)
  exact bad.no_seed_l C hw wm reg hd no td seed

/-- 因而剩余的覆盖反例在 δ 处必有同一可迭代层容纳全部遗传片段。 -/
theoremₛ Dj_failure_d.stage_l (bad : Dj_failure_d k ω μ τ H) :
    ∃ W V, Dj_local_stage_d k ω δ W V := by
  let d : (dj_core_model_l Z ω).Domain := ⟨δ,dj_core_ordinal_l Z δ hd.1⟩
  have inf : M.IsInfiniteCardinal I ω μ :=
    ⟨reg.isCardinal,ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive ω wm)⟩
  have regular := dj_core_regular_l C hw (v := d) (ZFC.hartogs_regular_l I C hw inf hd)
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  apply (dj_local_structure_l C hw wd regular).resolve_left
  rintro ⟨i,T,id',seed⟩
  exact bad.no_seed_l C hw wm reg hd no id' seed

end YesMetaZFC.SetTheory.InnerModel

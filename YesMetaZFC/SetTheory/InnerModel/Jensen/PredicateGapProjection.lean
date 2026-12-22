import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoreSoundness
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGapGeneration
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteNumber
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProjectumCardinal

/-! # 首个遗漏层的第一投影

投影低于 η 时，由支撑、投影和第一标准参数生成前驱层本身。
否则在 Jη 内能压到 η 以下的任意域，其内部 Σ₁ 表都在 Jη 中。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω i R η L a X Y c S ρ p v D f T : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal η) (lev : Ja_value_d R η L)
  (ht : Ra_height_d η L) (ie : M.mem i η) (rel : M.IsSetRelationOn I R i)
  (gap : Ra_first_gap_d R η L a X Y) (hs : Spred_d I c X R S)
/-- 当层下标等于序数截面且层非空时，极限性来自层内的后继闭性。 -/
theoremₛ Ra_height_d.limit_l (P : M.Models KPi) (lx : Ja_value_d R η L)
    (height : Ra_height_d η L) (ne : ∃ x, M.mem x η) : M.IsLimitOrdinal η := by
  let l := (KPi.models_iff_l.mp P).1
  have tr := ja_value_trans_l P lx
  have oe := KP.ordinal_of_transitive_l l (A := η)
    (fun x xe y yx => (height y).mpr ⟨tr x ((height x).mp xe).1 y yx,((height x).mp xe).2.mem yx⟩)
    (fun x xe => ((height x).mp xe).2)
  refine ⟨oe,ne,fun x xe => ?_⟩
  obtain_dep ⟨s,os,xs⟩ := KP.ordinal_successor_l l (oe.mem xe)
  have sl := rd_succ_closed_l l (ja_value_closed_l P oe lx).1 ((height x).mp xe).1 xs
  exact ⟨s,(height s).mpr ⟨sl,os⟩,xs.predecessor_mem⟩

section
include lev gap

private set_predicate Ra_low_image_d / ra_low_image_m (y T f) bound in M :=
  ⟪∃ x ∈ T, rd_entry0_sat_l(x,y,f)⟫

omit lev gap in
/-- 在给定 Jensen 层内沿单射给子集编号，并保留原像的精确刻画。 -/
theoremₛ ja_compress_subset_l (oa : M.IsOrdinal a) (lx : Ja_value_d R a X)
    (vx : M.mem v X) (fx : M.mem f X) (inj : M.IsSetInjectionFromTo I f D v)
    (tx : M.mem T X) (td : M.MemberSubset T D) :
    ∃ E, M.mem E X ∧ M.MemberSubset E v ∧ ∀ x, M.mem x T ↔ ∃ y, M.mem y E ∧ Rd_entry_d x y f := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ ra_low_image_m
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let σ : Env M 2 := ⟨Fin.cases T (fun _ => f),fun _ => f⟩
  have read y : φ.denote σ y ↔ Ra_low_image_d y T f := readₛ ra_low_image_sat_l Z.1 _
  obtain_dep ⟨E,ex,sep⟩ := ja_separation_l Z oa lx vx φ σ (Fin.cases tx (fun _ => fx))
  refine ⟨E,ex,fun y ey => ((sep y).mp ey).1,fun x => ⟨?_,?_⟩⟩
  · intro xt
    obtain_dep ⟨y,yv,xy⟩ := inj.1.2.2 x (td x xt)
    exact ⟨y,(sep y).mpr ⟨yv,(read y).mpr ⟨x,xt,xy⟩⟩,xy⟩
  · rintro ⟨y,ey,xy⟩
    obtain_dep ⟨z,zt,zy⟩ := (read y).mp ((sep y).mp ey).2
    exact inj.2 z x y zy xy ▸ zt

/-- 前驱层中任意已存在的表，只要域在 Jη 内有小编号，就能完整降回 Jη。
这里不使用投影假设。 -/
theoremₛ Ra_first_gap_d.old_table_l (oe : M.IsOrdinal η)
    (ve : M.mem v η) (fl : M.mem f L) (inj : M.IsSetInjectionFromTo I f D v)
    (tx : M.mem T X) (td : M.MemberSubset T D) : M.mem T L := by
  have fx := ja_value_mono_l K gap.above lev gap.level f fl
  have vx := ja_value_ordinals_l K gap.ordinal gap.level v (gap.above v ve)
  obtain_dep ⟨E,ex,sub,read⟩ := ja_compress_subset_l Z gap.ordinal gap.level vx fx inj tx td
  exact ja_preimage_mem_l Z oe lev fl (gap.old ve ex (.inl sub)) read

include hw hs

/-- 先在前驱层得到表的低编码，再用首次性把编码降到 Jη。 -/
theoremₛ Ra_first_gap_d.s1_table_l (oe) (pr : Ra_pr1_d k ω c X ρ) (high : M.MemberSubset η ρ)
    (ve fl inj)
    (defT : Ra_s1_subset_d I ω c X D T) : M.mem T L := by
  have sub := ja_value_mono_l K gap.above lev gap.level
  have vx := ja_value_ordinals_l K gap.ordinal gap.level v (gap.above v ve)
  obtain_dep ⟨E,ex,low,dec⟩ := pr.image_separation_l Z hw gap.ordinal gap.level hs
    (ja_value_closed_l K gap.ordinal gap.level) (high v ve) (ja_value_trans_l K gap.level v vx) (sub f fl) inj defT
  exact ja_preimage_mem_l Z oe lev fl (gap.old ve ex (.inl low)) dec

include lim ht

omit hs in
/-- 任意内部有限幂上的表。允许把实参限制到任意在 Jη 中给出的子域。 -/
theoremₛ Ra_first_gap_d.power_l {n} (ve) (nw : M.mem n ω) :
    ∃ E, M.mem E L ∧ M.IsFunctionSpace I E n v ∧
      ∀ ⦃D T⦄, M.mem D L → M.MemberSubset D E →
        ((M.mem T X ∧ M.MemberSubset T D) ∨
          (∃ c S ρ, Spred_d I c X R S ∧ Ra_pr1_d k ω c X ρ ∧ M.MemberSubset η ρ ∧ Ra_s1_subset_d I ω c X D T)) →
        M.mem T L := by
  obtain_dep ⟨u,ue,lu,vu⟩ := ja_inner_limit_l Z lim lev ht ve
  have ul := ((ht u).mp ue).1
  obtain_dep ⟨E,f,el,fl,space,inj⟩ :=
    ja_finite_into_l Z lim.1 lev hw lu ul ((ht v).mp ve).1 (lu.1.transitive v vu) nw
  refine ⟨E,el,space,?_⟩
  intro D T dl de h
  obtain_dep ⟨g,gl,gi⟩ := ja_restrict_injection_l Z lim.1 lev fl dl ul inj de
  rcases h with ⟨tx,td⟩ | ⟨c,S,ρ,hs,pr,high,defT⟩
  · exact gap.old_table_l Z lev lim.1 ue gl gi tx td
  · exact gap.s1_table_l Z hw lev hs lim.1 pr high ue gl gi defT

include ie rel

/-- 第一投影在 η 以下时，后继层已经包含前驱层到小极限序数的单射。
新表直接取第一投影的分离反例，绝不把它当成前驱层中的参数。 -/
theoremₛ Ra_first_gap_d.s1_generated_l (hp : Ra_p1_d k ω c X ρ p) (re : M.mem ρ η) :
    ∃ u s W f, M.mem i u ∧ M.mem ω u ∧ M.mem ρ u ∧ M.mem u η ∧ M.IsLimitOrdinal u ∧
      M.SuccessorOf s u ∧ M.mem W Y ∧ ¬ M.mem W L ∧ Ra_s1_subset_d I ω c X ρ W ∧
      Ra_generated_d k ω R X s p ∧ M.mem f Y ∧ M.IsSetInjectionFromTo I f X u := by
  obtain_dep ⟨u,ue,lu,iu,ru⟩ := ja_inner_limit_pair_l Z lim lev ht ie re
  obtain_dep ⟨s,os,us⟩ := KP.ordinal_successor_l k lu.1
  have tr := ja_value_trans_l K gap.level
  have inc x hx := ja_value_ordinals_l K gap.ordinal gap.level x (gap.above x hx)
  have ux := inc u ue
  have sx : M.MemberSubset s X := fun x xs => ((us x).mp xs).elim (tr u ux x)
    (fun e => (Z.1.eq_of_same_members x u e).symm ▸ ux)
  have low := os.transitive u us.predecessor_mem
  have rs : M.IsSetRelationOn I R s := by
    refine ⟨rel.1,fun x y h => ?_⟩
    have ⟨xi,yi⟩ := rel.2 x y h
    exact ⟨low x (lu.1.transitive i iu x xi),low y (lu.1.transitive i iu y yi)⟩
  have px := hp.2.1.2.2.elim fun _ d => d.2.1
  have sub : M.MemberSubset ρ s := fun x xr => low x (lu.1.transitive ρ ru x xr)
  have oa := gap.ordinal
  have lx := gap.level
  have ts := os.transitive
  obtain_dep ⟨H,B,A,j,b,core⟩ := fillₛ ra_c1_exists_l via [sx,px]
  obtain ⟨_,_,_,eq,_⟩ := fillₛ core.rel_sound_l via [rs,hp]
  subst H
  have cut : Ra_cut_d R X R := ⟨fun x h => ⟨hs.2.1 x h,h⟩,fun _ _ h => h⟩
  obtain_dep ⟨T,β,F,seed,ob,order,hull⟩ := core.hull
  have gen : Ra_generated_d k ω R X s p := ⟨R,β,F,T,cut,ob,order,seed,hull⟩
  obtain_dep ⟨W,out,defW⟩ := hp.1.2.1
  have ⟨_,sub,xy⟩ := ja_step_spec_l K gap.step
  have rx := inc ρ re
  have dx : M.MemberSubset ρ X := tr ρ rx
  haveₛ
    def' := (Ra_s1_subset_d.def_l I) via [defW]
    wy := def'.step_l via [gap.step,sub ρ rx]
  obtain_dep ⟨d,od,ad⟩ := KP.ordinal_successor_l k gap.ordinal
  obtain_dep ⟨V,lv⟩ := ja_value_exists_l K R d
  obtain rfl := ja_step_unique_l K gap.step (ja_successor_l K gap.ordinal ad gap.level lv)
  obtain_dep ⟨f,fy,inj⟩ := gen.number_l Z hw lu ux oa lx od lv xy
    (fun x xs => ((us x).mp xs).imp_right (Z.1.eq_of_same_members x u))
  have wu := ordinal_down_l k (hw.isOrdinal k) lu.1 (ja_pr1_omega_l Z hw oa lx hp.1) ru
  exact ⟨u,s,W,f,iu,wu,ru,ue,lu,us,wy,fun wl => out (ja_value_mono_l K gap.above lev gap.level W wl),
    defW,gen,fy,inj⟩

end

include hw lev ht ie rel gap

/-- 在固定支撑的首个遗漏处选择真正的标准参数，并按投影作互斥分类。 -/
theoremₛ Ra_first_gap_d.projection_l :
    ∃ c S ρ p, Spred_d I c X R S ∧ Ra_p1_d k ω c X ρ p ∧
      ((M.mem ρ η ∧ ∃ u s W f, M.mem i u ∧ M.mem ω u ∧ M.mem ρ u ∧ M.mem u η ∧ M.IsLimitOrdinal u ∧
        M.SuccessorOf s u ∧ M.mem W Y ∧ ¬ M.mem W L ∧ Ra_s1_subset_d I ω c X ρ W ∧
        Ra_generated_d k ω R X s p ∧ M.mem f Y ∧ M.IsSetInjectionFromTo I f X u) ∨
      (M.MemberSubset η ρ ∧ ∀ ⦃v f D T⦄, M.mem v η → M.mem f L → M.IsSetInjectionFromTo I f D v →
        Ra_s1_subset_d I ω c X D T → M.mem T L)) := by
  have lim := ht.limit_l K lev ⟨i,ie⟩
  have oe := lim.1
  have cl := ja_value_closed_l K oe lev
  have il := ((ht i).mp ie).1
  haveₛ
    sub := (ja_value_mono_l K) via [gap.above,gap.level]
    rl := (cl.relation_l k) via [rel]
  obtain_dep ⟨c,S,hs⟩ := spred_exists_l I Z ⟨i,sub i il⟩ (ja_value_trans_l K gap.level R (sub R rl))
  obtain_dep ⟨ρ,p,hp,_⟩ := ja_p1_exists_l Z hw gap.ordinal gap.level hs (fun _ _ => Iff.rfl)
  refine ⟨c,S,ρ,p,hs,hp,?_⟩
  by_cases re : M.mem ρ η
  · exact .inl ⟨re,gap.s1_generated_l Z hw lim lev ht ie rel hs hp re⟩
  · have high : M.MemberSubset η ρ := by
      rcases KP.ordinal_trichotomy_l k oe hp.1.1 with rfl | er | lt
      · exact fun _ h => h
      · exact hp.1.1.transitive η er
      · exact (re lt).elim
    exact .inr ⟨high,fun {_ _ _ _} => gap.s1_table_l Z hw lev hs oe hp.1 high⟩

end YesMetaZFC.SetTheory.InnerModel

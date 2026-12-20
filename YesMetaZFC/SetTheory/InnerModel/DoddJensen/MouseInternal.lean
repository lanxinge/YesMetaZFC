import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseGeneratorTrace
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryImage

/-! # 传递壳识别其中的真实短鼠

只反射两条集合论事实，即生成壳可计算，无不良基停点的阶段可迭代。
内部停点连同整段历史都向上绝对，故无须先在小模型中重证历史递归。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω B : M.Domain}

variable (k : M.Models KP) in
set_predicate Dj_stage_rules_d / dj_stage_rules_m (ω) in M using k :=
  ⟪∀ D X U, Dj_stage0_d(D,X,U) → U ⊆ X → Dj_hulls_d(ω,D,X,U) ∧
    ((¬ ∃ α L Q G K V, Dj_history0_d(D,X,U,α,L,Q,G,K,V) ∧ Dj_history_stop_d(α,L,Q,G,K,V)) →
      Dj_iterable_d(D,X,U))⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z

theoremₛ dj_stage_rules_l (hw : M.IsOmega ω) : Dj_stage_rules_d k ω := by
  intro D X U stage sub
  have st := dj_stage0_iff_l.mp stage
  refine ⟨st.hulls_l Z hw sub,fun ok => (dj_iterable_iff_l Z st).mpr ?_⟩
  rintro ⟨a,L,Q,G,I,V,run,stop⟩
  exact ok ⟨a,L,Q,G,I,V,(dj_history0_iff_l k).mpr run,stop⟩

variable (tr : M.TransitiveSet B) (ne : Nonempty {x // M.mem x B})
local_alias "N" => rt_model_l B ne
variable (l : N.Models KPi)
local_alias "p" => (KPi.models_iff_l.mp l).1
local_alias "e" => (Subtype.val : N.Domain → M.Domain)
include Z tr l

/-- 层号不超过层的序数部，故由载体和谓词在壳中即可重作该层。 -/
theoremₛ Ra_level_d.reflect_l {U X : N.Domain} (lev : Ra_level_d U.val X.val) :
    Ra_level_d (M := N) U X := by
  obtain_dep ⟨a,oa,lx⟩ := lev
  have tx := ja_value_trans_l K lx
  have tx' : N.TransitiveSet X := fun x hx y hy => tx x.val hx y.val hy
  obtain_dep ⟨b,ob,part⟩ := KP.ordinal_part_l p tx'
  have ab : M.mem a B := by
    rcases KP.ordinal_trichotomy_l k oa ((rt_ordinal_iff_l tr ne k b).mp ob) with eq | lt | gt
    · exact eq.symm ▸ b.property
    · exact tr b.val b.property a lt
    · exact (KP.mem_irrefl_d p b ((part b).mpr ⟨ja_value_ordinals_l K oa lx b.val gt,ob⟩)).elim
  let c : N.Domain := ⟨a,ab⟩
  obtain_dep ⟨Y,ly⟩ := ja_value_exists_l l U c
  have ly' : Ja_value_d U.val a Y.val := Ja_value_d.image_l (M := N) (N := M)
    e (fun _ _ h => Subtype.ext h) (rt_model_full_l tr ne) (A := U) (a := c) (Y := Y) ly
  have eq : Y = X := Subtype.ext (ja_value_unique_l K ly' lx)
  exact ⟨c,(rt_ordinal_iff_l tr ne k c).mpr oa,eq ▸ ly⟩

variable {w : N.Domain} (rules : Dj_stage_rules_d p w)
include rules

/-- 真实迭代排除内部停点。壳中只须有阶段数据，不要求包含真类长的历史。 -/
theoremₛ Dj_stage_rules_d.iterable_l {D X U : N.Domain} (sub : N.MemberSubset U X)
    (it : Dj_iterable_d k D.val X.val U.val) : Dj_stage_d D X U ∧ Dj_iterable_d p D X U := by
  have st := it.stage_l Z
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := rt_model_full_l tr ne
  obtain_dep ⟨a,oa,lev⟩ := st.level.reflect_l Z tr ne l (U := U) (X := X)
  have sx := (dj_stage_image_iff_l p k e ei full (D := D) oa lev).mpr st
  refine ⟨sx,(rules D X U (dj_stage0_iff_l.mpr sx) sub).2 ?_⟩
  rintro ⟨b,L,Q,G,I,V,run,stop⟩
  exact (dj_iterable_iff_l Z st).mp it ⟨b.val,L.val,Q.val,G.val,I.val,V.val,
    ((dj_history0_iff_l p).mp run).image_l p k e ei full,stop.image_l p k e ei full⟩

theoremₛ Dj_stage_rules_d.short_l {b s : N.Domain} (hw : M.IsOmega w.val)
    (short : Dj_short_d k w.val b.val s.val) : Dj_short_d p w b s := by
  obtain_dep ⟨D,X,U,γ,ρ,q,code,m,rb,step,gen⟩ := short
  obtain ⟨db,xb,ub⟩ := rd_triple_mem_l code tr s.property
  let d : N.Domain := ⟨D,db⟩
  let x : N.Domain := ⟨X,xb⟩
  let u : N.Domain := ⟨U,ub⟩
  let i : N.Domain := ⟨ρ,tr b.val b.property ρ rb⟩
  let g : N.Domain := ⟨γ,tr ρ i.property γ step.predecessor_mem⟩
  let a : N.Domain := ⟨q,tr X xb q gen.parameter_mem_l⟩
  have tag : Rd_triple_d (M := N) s d x u := by
    let σ : Env N 4 := ⟨Fin.cases s (Fin.cases d (Fin.cases x (fun _ => u))),fun _ => s⟩
    have ei : Function.Injective e := fun _ _ h => Subtype.ext h
    exact (rd_triple0_sat_l p.1 σ .newest (.bound 1) (.bound 2) (.bound 3)).mp
      ((delta0_image_l (M := N) (N := M) e ei (rt_model_full_l tr ne)
        (rd_triple0_delta_l .newest (.bound 1) (.bound 2) (.bound 3)) σ).mpr
        ((rd_triple0_sat_l Z.1 (image_env_l (M := N) (N := M) e σ) .newest (.bound 1) (.bound 2) (.bound 3)).mpr code))
  have sub : N.MemberSubset u x := fun y hy => m.2.2.1 y.val hy
  obtain ⟨stage,it⟩ := rules.iterable_l Z tr ne l (D := d) sub m.2.1
  have sx := dj_stage0_iff_l.mpr stage
  have hull := (rules d x u sx sub).1
  have h := (hull.gen_l Z tr ne p hw sub (r := i) (p := a)).mpr gen
  exact ⟨d,x,u,g,i,a,tag,⟨sx,it,sub,i,a,h⟩,rb,(rt_successor_l tr ne Z.1 i g).mpr step,h⟩

end YesMetaZFC.SetTheory.InnerModel

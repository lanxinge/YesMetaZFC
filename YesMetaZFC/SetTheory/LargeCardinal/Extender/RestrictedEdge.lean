import YesMetaZFC.SetTheory.LargeCardinal.Extender.ParallelEdges
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageUnion

/-! # 实际超幂在共同低层上的限制
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y S j d f g P i x y a b δ V n h D F q u v : M.Domain}
variable {L T U W ρ σ π K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (ob : M.IsOrdinal b) (lv : InnerModel.Ja_value_d P b V)
    (edge : Eg_edge_d k ω X Y j d L F) (low : Ra_agree_d d V X)
include Z hw ob lv edge low

/-- 将真实作用图限制到共同低层。先由有限支撑名字取壳，再证明它正是
各个旧集合像的并。这个并传递，故不必另假设一份良基商。 -/
theoremₛ Eg_edge_d.restrict_l :
    ∃ W π, M.IsRestrictionOf I π j V ∧ Eg_edge_d k ω V W π d L F ∧
      Ra_image_union_d π V W := by
  haveₛ⟨δ,crit,sub⟩ := edge.critical
  have src := ja_generated_source_l Z hw ob lv low.index
  obtainₛ π,res := ⟪j ↾ V⟫ using I
  have fn := res.isSetFunctionFromTo edge.map.inject.1 low.sub
  have map : Ra_delta_map_d k V Y π := by
    refine ⟨⟨fn,fun _ _ _ f g => edge.map.inject.2 _ _ _ ((res.2 _ _).mp f).2
      ((res.2 _ _).mp g).2⟩,?_⟩
    exact fun {_ _} hd cl ρ σ arg =>
      edge.map.delta hd cl ρ σ fun i => ((res.2 _ _).mp (arg i)).2
  have cd := (res.2 _ _).mpr ⟨low.index,crit.image⟩
  have critical : Wd_crit_d I V π d δ :=
    ⟨crit.ordinal,low.index,crit.ordinal_image,cd,crit.moved,fun i h =>
      (res.2 _ _).mpr ⟨src.transitive _ low.index _ h,crit.fixed _ h⟩⟩
  haveₛ⟨W,hull⟩ := eg_hull_l Z hw src map critical edge.target sub
  have union : Ra_image_union_d π V W := by
    intro y
    constructor
    · intro yw
      haveₛ⟨n,nw,q,_,rep⟩ := (hull.read _).mp yw
      haveₛ⟨C,D,cv,cc,yd⟩ := rep.enclose_l Z hw src map cd nw
      exact ⟨C,cv,D,cc,yd⟩
    rintro ⟨C,cv,D,cc,yd⟩
    haveₛ⟨n,a,f,⟨nw,inj,fv,S,sp,ff⟩,g,fg,ay⟩ :=
      edge.hull.named_l Z hw ob lv low edge.src edge.map crit.image edge.target sub
        cv ((res.2 _ _).mp cc).2 yd
    exact (hull.read _).mpr ⟨n,nw,a,inj,f,fv,⟨S,sp,ff.mono_target_l (src.transitive _ cv)⟩,
      g,(res.2 _ _).mpr ⟨fv,fg⟩,ay⟩
  have tr : M.TransitiveSet W := by
    intro x xw y yx
    haveₛ⟨C,cv,D,cd',xd⟩ := (union x).mp xw
    haveₛ⟨T,_,tv,tt,ct,_⟩ := low.small _ cv
    haveₛ⟨U,_,tu⟩ := fn.2.2 _ tv
    have trans : M.TransitiveSet U := by transferₛ from tt via map.delta using [tu]
    have du : M.mem D U := by transferₛ from ct via map.delta using [cd',tu]
    exact (union y).mpr ⟨T,tv,U,tu,trans _ (trans _ du _ xd) _ yx⟩
  have dst : Ra_delta_map_d k V W π :=
    ⟨⟨⟨fn.1,fn.2.1,fun u h => (fn.2.2 _ h).imp fun v val =>
      ⟨hull.image _ _ val.2,val.2⟩⟩,map.inject.2⟩,map.delta⟩
  refine ⟨W,π,res,⟨src,tr,dst,edge.length,edge.above,⟨δ,critical,sub⟩,hull,?_⟩,union⟩
  intro n nw a inj x xv
  rw [edge.trace _ nw _ inj _ (low.sub _ xv)]
  exact and_congr_right fun _ => exists_congr fun y =>
    and_congr_left fun _ => ⟨fun h => (res.2 x y).mpr ⟨xv,h⟩,fun h => ((res.2 x y).mp h).2⟩

end YesMetaZFC.SetTheory.LargeCardinal

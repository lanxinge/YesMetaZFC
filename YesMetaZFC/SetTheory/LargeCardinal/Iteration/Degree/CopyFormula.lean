import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyLimit
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCardinal

/-! # 极限复制的共同赋值与初等性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {X Y c e R S j d f g P P' i x y a b r A V z t h : M.Domain}
variable {H D F u v w μ E B L Q U W G ξ H' π ν G' K C l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (left : Ild_limit_d k G H P Y B) (right : Ild_limit_d k G' H' P' W E)
include Z left right

omit right in
/-- 任意有限组极限实参有来自同一站的代表。只在外部有限元数上递归，
没有对模型内部的自然数作标准性假设。 -/
theoremₛ Ild_limit_d.tuple_l (start : Ild_leg_d H P i X A f)
    {l : Nat} (v : Fin l → M.Domain) (inside : ∀ a, M.mem (v a) Y) :
    ∃ r V D h, Ild_leg_d H P r V D h ∧
      ∃ x : Fin l → M.Domain, ∀ a, Rd_entry_d (x a) (v a) h := by
  induction l with
  | zero => exact ⟨i,X,A,f,start,Fin.elim0,fun i => i.elim0⟩
  | succ l ih =>
    haveₛ⟨r,V,D,h,leg,x,xv⟩ := ih (fun a => v a.succ) (fun a => inside _)
    haveₛ⟨t,U,C,g,j,u,later,edge,uv⟩ := left.later leg _ (inside 0)
    haveₛ⟨y,_,yv⟩ := left.arguments_l Z leg later edge xv
    exact ⟨t,U,C,g,later,Fin.cases u y,Fin.cases uv yv⟩

variable (start : Ild_leg_d H P i X A f) (map : Ilc_map_d k H P H' P' L Y W π)
include start map

omit right in
/-- 在同一个方块中实现有限赋值的所有纵边与横边。 -/
theoremₛ Ilc_map_d.tuple_l {l : Nat} {v w : Fin l → M.Domain}
    (val : ∀ a, Rd_entry_d (v a) (w a) π) :
    ∃ r V D h t U C g j, Ilc_cell_d H P H' P' L r V D h t U C g j ∧
      ∃ x u : Fin l → M.Domain, (∀ a, Rd_entry_d (x a) (v a) h) ∧
        (∀ a, Rd_entry_d (x a) (u a) j) ∧ ∀ a, Rd_entry_d (u a) (w a) g := by
  haveₛ⟨r,V,D,h,leg,x,xv⟩ := left.tuple_l Z start v fun a => map.graph.input_mem_of_pairMember (val a)
  haveₛ⟨t,U,C,g,j,cell⟩ := map.total _ _ _ _ leg
  haveₛ⟨u,row⟩ := ew_tuple_l fun a => map.back_l cell (xv a) (val a)
  exact ⟨r,V,D,h,t,U,C,g,j,cell,x,u,xv,fun a => (row a).1,fun a => (row a).2⟩

/-- 站间复制逐站单射时，极限图也单射。 -/
theoremₛ Ilc_map_d.inject_l
    (inj : ∀ ⦃r V D h t U C g j⦄, Ilc_cell_d H P H' P' L r V D h t U C g j →
      M.IsSetInjectionFromTo I j V U) : M.IsSetInjectionFromTo I π Y W := by
  refine ⟨map.graph,fun a b z az bz => ?_⟩
  haveₛ⟨_,_,_,_,_,_,_,_,_,cell,x,u,xv,xu,uw⟩ := map.tuple_l Z left start
    (l := 2) (v := fun i => [a,b].get i) (w := fun _ => z) (by rowₛ)
  haveₛ⟨_,_,_,_,_,_,_,src⟩ := left.leg cell.1
  haveₛ⟨_,_,_,_,_,_,_,dst⟩ := right.leg cell.2.1
  have cs := inj cell
  have first : Rd_entry_d (x 0) a _ := xv 0
  have last : Rd_entry_d (x 1) b _ := xv 1
  have mid := dst.inject.2 _ _ _ (uw 0) (uw 1)
  have orig := cs.2 _ _ _ (mid ▸ xu 0 : Rd_entry_d (x 0) (u 1) _) (xu 1)
  exact src.inject.1.1.2 _ _ _ (orig ▸ first) last

/-- 有限个实参同时来自一个方块，故纯集合语言的有界初等性传到极限。
谓词将在读取低界真表时恢复。 -/
theoremₛ Ilc_map_d.delta_l
    (local' : ∀ ⦃r V D h t U C g j⦄, Ilc_cell_d H P H' P' L r V D h t U C g j →
      Ra_delta_map_d k V U j) : Ra_delta_map_d k Y W π := by
  refine ⟨map.inject_l Z left right start (fun {_ _ _ _ _ _ _ _ _} c => (local' c).inject),?_⟩
  intro l φ hd hc η ξ val
  haveₛ⟨_,V,_,_,_,U,_,_,_,cell,x,u,xv,xu,uw⟩ := map.tuple_l Z left start
    (v := η.bound) (w := ξ.bound) val
  haveₛ⟨⟨_,_,lv⟩,src⟩ := left.leg cell.1
  haveₛ⟨⟨_,_,lu⟩,dst⟩ := right.leg cell.2.1
  haveₛ⟨_,_,ly⟩ := left.level
  haveₛ⟨_,_,lw⟩ := right.level
  have a := src.bounded_l k (ja_value_trans_l K lv) (ja_value_trans_l K ly)
  have b := dst.bounded_l k (ja_value_trans_l K lu) (ja_value_trans_l K lw)
  let ρ : Env M l := ⟨x,fun _ => V⟩
  let σ : Env M l := ⟨u,fun _ => U⟩
  exact (a.delta hd hc ρ η xv).symm.trans (((local' cell).delta hd hc ρ σ xu).trans (b.delta hd hc σ ξ uw))

variable (sy : Spred_d I e Y B S) (sw : Spred_d I b W E Q)
include sy sw

/-- 对一次给定的一级询问，同时还原横向实参和两张纵向投影的真值。
只对投影使用一级反射，对复制图本身尚未作初等性假设。 -/
theoremₛ Ilc_map_d.formula_l {l : Nat} {φ : Formula 1 l} (hc : φ.FreeClosed)
    (pr : Pr_sigma1_d φ)
    (η : Env (smdl_structure_l I (R := S) sy.1.2.1) l)
    (ξ : Env (smdl_structure_l I (R := Q) sw.1.2.1) l)
    (val : ∀ a, Rd_entry_d (η.bound a).val (ξ.bound a).val π) :
    ∃ r V D h t U C g j, Ilc_cell_d H P H' P' L r V D h t U C g j ∧
    ∃ c R u F, ∃ sx : Spred_d I c V D R, ∃ su : Spred_d I u U C F,
    ∃ μ : Env (smdl_structure_l I (R := R) sx.1.2.1) l,
    ∃ ν : Env (smdl_structure_l I (R := F) su.1.2.1) l,
      (∀ a, Rd_entry_d (μ.bound a).val (ν.bound a).val j) ∧
      (Formula.satisfies η φ ↔ Formula.satisfies μ φ) ∧
      (Formula.satisfies ν φ ↔ Formula.satisfies ξ φ) := by
  haveₛ⟨r,V,D,h,t,U,C,g,j,cell,x,y,xv,xy,yw⟩ := map.tuple_l Z left start val
  haveₛ⟨_,c,R,_,_,sx,_,_⟩ := left.leg cell.1
  haveₛ⟨_,u,F,_,_,su,_,_⟩ := right.leg cell.2.1
  have first := left.elementary_l Z cell.1 sx sy
  have last := right.elementary_l Z cell.2.1 su sw
  haveₛ⟨z,zv⟩ := sx.1.2.1
  haveₛ⟨w,wu⟩ := su.1.2.1
  let μ : Env (smdl_structure_l I (R := R) sx.1.2.1) l :=
    ⟨fun a => ⟨x a,first.inject.1.input_mem_of_pairMember (xv a)⟩,fun _ => ⟨z,zv⟩⟩
  let ν : Env (smdl_structure_l I (R := F) su.1.2.1) l :=
    ⟨fun a => ⟨y a,last.inject.1.input_mem_of_pairMember (yw a)⟩,fun _ => ⟨w,wu⟩⟩
  exact ⟨r,V,D,h,t,U,C,g,j,cell,c,R,u,F,sx,su,μ,ν,xy,(first.source _ hc pr μ η xv).symm,
    last.source _ hc pr ν ξ yw⟩

theoremₛ Ilc_map_d.bounded_l
    (local' : ∀ ⦃r V D h t U C g j⦄, Ilc_cell_d H P H' P' L r V D h t U C g j →
      ∃ c R u F, ∃ sx : Spred_d I c V D R, ∃ su : Spred_d I u U C F,
        Spred_s0map_d I c R u F j sx.1 su.1) :
    Spred_s0map_d I e S b Q π sy.1 sw.1 := by
  refine ⟨map.inject_l Z left right start ?_,?_⟩
  · intro r V D h t U C g j cell
    haveₛ⟨_,_,_,_,_,_,step⟩ := local' cell
    exact step.inject
  intro l φ hc pr η ξ val
  haveₛ⟨_,_,_,_,_,_,_,_,_,cell,_,_,_,_,sx,su,μ,ν,xy,a,d⟩ :=
    map.formula_l Z left right start sy sw hc (.bounded pr) η ξ val
  haveₛ⟨_,_,_,_,src,dst,step⟩ := local' cell
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 sx src
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 su dst
  exact a.trans ((step.source _ hc pr μ ν xy).trans d)

/-- 正次数时一级双向初等性与基数保持同时进入极限。 -/
theoremₛ Ilc_map_d.elementary_l
    (local' : ∀ ⦃r V D h t U C g j⦄, Ilc_cell_d H P H' P' L r V D h t U C g j →
      Spred_s1_emb_d I V D U C j) :
    Spred_s1map_d I e S b Q π sy.1 sw.1 ∧ Ra_cards_d Y W π := by
  have full : Spred_s1map_d I e S b Q π sy.1 sw.1 := by
    refine ⟨map.inject_l Z left right start ?_,?_⟩
    · intro r V D h t U C g j cell
      haveₛ⟨_,_,_,_,_,_,step⟩ := local' cell
      exact step.inject
    intro l φ hc pr η ξ val
    haveₛ⟨_,_,_,_,_,_,_,_,_,cell,_,_,_,_,sx,su,μ,ν,xy,a,d⟩ :=
      map.formula_l Z left right start sy sw hc pr η ξ val
    haveₛ⟨_,_,_,_,src,dst,step⟩ := local' cell
    obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 sx src
    obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 su dst
    exact a.trans ((step.source _ hc pr μ ν xy).trans d)
  haveₛ⟨_,_,ly⟩ := left.level
  haveₛ⟨_,_,lw⟩ := right.level
  have emb : Spred_s1_emb_d I Y B W E π := ⟨e,S,b,Q,sy,sw,full⟩
  exact ⟨full,emb.cards_l Z (ja_value_trans_l K ly) (ja_value_trans_l K lw)⟩

end YesMetaZFC.SetTheory.LargeCardinal

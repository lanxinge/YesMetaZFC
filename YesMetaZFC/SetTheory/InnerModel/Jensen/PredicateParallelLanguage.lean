import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelRelation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformPrevious
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBlockColumnValue

/-! # 相同内部行号的共同查询语言
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' g i x a b A n h D v w β m : M.Domain}
variable {B B' T U A' σ θ K l : M.Domain}

/-- 两份同次数定义可共用读取号。这里只收集操作正公式时实际用到的条件。 -/
structure Rj_lang_d (l : M.Models KP) (X Y j : M.Domain) (g h : Ru_kind M) : Prop where
  tx : M.TransitiveSet X
  ty : M.TransitiveSet Y
  cx : Rd_closed_d X
  map : Ra_delta_map_d l X Y j
  ix : ∃ w, Rj_arg_d X g w
  iy : ∃ w, Rj_arg_d Y h w
  mx : ∀ w, Rj_arg_d X g w → M.mem w X
  my : ∀ w, Rj_arg_d Y h w → M.mem w Y
  same : g.uses_table = h.uses_table
  common : ∃ i, Rd_entry_d i i j ∧ Rj_joint_d X g i ∧ Rj_joint_d Y h i

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

private theoremₛ rj_inputs_l (layer : Rg_level_d k ω c X θ n D σ) (cl : Rd_closed_d X) :
    (∃ w, Rg_input_d X D σ w) ∧ ∀ w, Rg_input_d X D σ w → M.mem w X := by
  haveₛ⟨_,_,_,_,_,height,sub⟩ := layer.initial
  have low : M.MemberSubset σ X := fun _ h => sub _ ((height _).mp h).1
  have wx := low _ layer.wide
  haveₛ⟨T,tx,hit⟩ := layer.theory.unfold_l.2.1.2 ω layer.wide ω wx
  haveₛ⟨w,key⟩ := pc_triple_exists_l k ω ω T
  exact ⟨⟨w,ω,layer.wide,ω,wx,T,tx,hit,key⟩,fun _ h => h.mem_l Z cl low⟩

/-- 行号相同就能同时选择两边的解释。两个后继行先认回相同的内部前驱号。 -/
theoremₛ Ru_at_d.lang_l (hw : M.IsOmega ω) (lx : Ra_level_d A' X) (ly : Ra_level_d B' Y)
    (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S) (cx : Ra_closed_d A X) (cy : Ra_closed_d B Y)
    (map : Ra_delta_map_d k X Y j) {g h : Ru_kind M}
    (src : Ru_at_d k ω c X θ n g) (dst : Ru_at_d k ω e Y β n h)
    (left : Ru_ready_d k ω c X d g) (right : Ru_ready_d k ω e Y d' h) :
    Rj_lang_d k X Y j g h := by
  obtain ⟨_,oa,ax⟩ := lx
  obtain ⟨_,ob,by'⟩ := ly
  have tx := ja_value_trans_l K ax
  have ty := ja_value_trans_l K by'
  haveₛ⟨x,xx⟩ := sx.1.2.1
  have fixed i (iw : M.mem i ω) := map.natural_l Z hw tx iw (ja_nat_subset_l Z hw ax xx _ iw)
  cases g with
  | one =>
    change Num_d 0 n at src
    cases h with
    | step _ _ _ _ => exact (src _ dst.2.1.predecessor_mem).elim
    | one =>
      haveₛ⟨i,_,iw⟩ := hw.1.1
      have joint (U : M.Domain) : Rj_joint_d U .one i := fun a b ha hb =>
        ⟨fun _ => ⟨ha,hb⟩,fun _ => ⟨a,ha,trivial⟩⟩
      exact ⟨tx,ty,cx.1,map,sx.1.2.1,sy.1.2.1,fun _ v => v,fun _ v => v,
        rfl,i,fixed i iw,joint X,joint Y⟩
  | step _ m _ _ =>
    obtain ⟨rfl,su,low⟩ := src
    cases h with
    | one =>
      change Num_d 0 n at dst
      exact (dst _ su.predecessor_mem).elim
    | step _ _ _ _ =>
      obtain ⟨rfl,sv,_⟩ := dst
      obtain rfl := su.predecessor_eq Z.1 (hw.members_areOrdinals k _ low.unfold_l.1) sv
      haveₛ⟨ix,mx⟩ := rj_inputs_l Z left.2.layer cx.1
      haveₛ⟨iy,my⟩ := rj_inputs_l Z right.2.layer cy.1
      haveₛ⟨i,iw,join⟩ := rg_joint_l Z hw m
      exact ⟨tx,ty,cx.1,map,ix,iy,mx,my,rfl,i,fixed i iw,
        join oa ax left.1 sx cx left.2.layer,join ob by' right.1 sy cy right.2.layer⟩

end YesMetaZFC.SetTheory.InnerModel

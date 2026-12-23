import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.PointwiseTheory
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Bound
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Master
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeFirst

/-! # 高次商中的一级整表
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d P i x y a b r A n z t h H D : M.Domain}
variable {F q p v m B J L Q T U G ρ σ ν θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (uq : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S (.step θ m D σ))
include Z uq

/-- 读出每个高次商所依据的第零行。界超过 ω 来自首次缺表级以前的记录。 -/
theoremₛ Eu_quot_d.base_l :
    ∃ n A ρ, Num_d 0 n ∧ Rth_level_d k ω c X θ n A ρ ∧ Ra_pr1_d k ω c X ρ ∧
      M.mem ω ρ ∧ M.MemberSubset ρ X := by
  have hw := uq.source.omega
  haveₛ⟨ht,stage⟩ := uq.source.ready
  haveₛ⟨_,_,oa,lx,old⟩ := uq.order
  haveₛ⟨x,xx⟩ := uq.source.model.1.2.1
  have ot := (ht.nonempty_limit_l Z oa lx xx).1
  haveₛ⟨n,zero,nw⟩ := hw.1.1
  haveₛ⟨A,ρ,lev⟩ := rth_level_exists_l Z hw ot c X n nw
  have wr : M.mem ω ρ := by
    by_cases ne : ∃ i, M.mem i m
    · have om := hw.members_areOrdinals k _ stage.layer.theory.unfold_l.1
      exact stage.previous _ (om.empty_mem_of_nonempty k ne zero) A ρ lev
    have eq : n = m := num_unique_l Z.1 (show Num_d 0 n from zero) (show Num_d 0 m from
      fun i im => ne ⟨i,im⟩)
    subst n
    obtain ⟨rfl,rfl⟩ := lev.unique_l Z hw ot stage.layer.theory
    exact stage.layer.wide
  exact ⟨n,A,ρ,zero,lev,lev.first_l Z hw oa lx uq.source.model uq.source.amenable ht old zero wr,
    wr,fun i h => ((ht i).mp (lev.unfold_l.2.1.sub_l ot _ h)).1⟩

/-- 第一投射之像以下的每个参数都有实际的商内整表，且该表逐点正确。
这里使用高次代表本身容许的低级查询，序数界无需被某个常值真初段界住。 -/
theoremₛ Eu_quot_d.first_table_l (zero : Num_d 0 n) (lev : Rth_level_d k ω c X θ n A ρ)
    (img : Eu_image_d ω X Y d L F J j ρ ν) (av : M.mem a ν)
    (pa : Rd_entry_d p a J) (qx : Rd_entry_d q x J) :
    ∃ r T, Rd_entry_d r T J ∧ Ra_mc_d k ω b Y a x T ∧
      Ew_big_d ω d L F (fun e => ∀ i y t, Ew_value_d d L p e i →
        Ew_value_d d L q e y → Ew_value_d d L r e t → M.mem i ρ ∧ Ra_mc_d k ω c X i y t) := by
  have node {v z} (vz : Rd_entry_d v z J) := (uq.raw.node _).mp (uq.collapse.function.bound_l vz).1
  haveₛ⟨r,nr,read⟩ := uq.source.pointwise_l Z lev (fun _ h => (zero _ h).elim)
    uq.measures (node pa) (node qx) ((img.read p a pa).mp av)
  haveₛ⟨T,_,rt⟩ := uq.collapse.function.2.1 _ ((uq.raw.node _).mpr nr)
  have base := lev.zero_l zero
  refine ⟨r,T,rt,uq.table_l Z pa qx rt ?_,?_⟩
  · exact read.mono_l fun _ _ h i y t pi qy rt' =>
      (base.read_l.mp (h _ _ _ pi qy rt').2).2.2.2
  exact read.mono_l fun _ _ h i y t pi qy rt' =>
    ⟨(h _ _ _ pi qy rt').1,(base.read_l.mp (h _ _ _ pi qy rt').2).2.2.2⟩

end YesMetaZFC.SetTheory.LargeCardinal

import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.UpperBlock
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformTruth

/-! # 作用次数以上一级的条目
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P i a b A n z h H F p v w β E : M.Domain}
variable {B J L Q T U W G a' ρ τ ν θ p' K z' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (top : Ru_top_d k ω c X θ d n A ρ kind)
include top
variable (dst : Rth_level_d k ω b Y β n E τ)
    (keep : Eu_preserve_d ω d L F J A θ E) (img : Ra_image_union_d j ρ ν)
include dst keep img

/-- 下一行在常值实参上的每个条目都正确。目标因此也能对低层的
截断查询给出真值，不需要先选定更高次数的代表。 -/
theoremₛ Eu_action_d.sup_entry_l (aa : Rd_entry_d a a' j)
    (pp : Rd_entry_d p p' j) (zz : Rd_entry_d z z' j) :
    Rk_line_d k ω c X (.step θ n A ρ) a p z ↔ Rk_line_d k ω b Y (.step β n E ν) a' p' z' := by
  have uq := act.quot
  have hw := uq.source.omega
  have fn := act.elementary.inject.1
  haveₛ⟨⟨_,_,⟨_,oa,lx⟩,_,_,_,ob,ly⟩,cl⟩ := uq.level_l Z
  haveₛ⟨_,_,_,_,_,height,sub⟩ := top.layer.initial
  have sx : M.MemberSubset ρ X := fun _ h => sub _ ((height _).mp h).1
  have vy : M.MemberSubset ν Y := by
    intro i h
    haveₛ⟨_,_,_,ij,low⟩ := (img i).mp h
    exact uq.collapse.transitive _ (fn.output_mem_of_pairMember ij) _ low
  haveₛ⟨φ,s1,hc,read⟩ := rg_block_formula_l Z hw
  haveₛ⟨T,left⟩ := rth_positive_exists_l Z hw c X A ρ a p
  haveₛ⟨W,right⟩ := rth_positive_exists_l Z hw b Y E ν a' p'
  have src := read oa lx uq.source.model uq.source.amenable sx (fn.input_mem_of_pairMember aa)
    (fn.input_mem_of_pairMember pp) left z (fn.input_mem_of_pairMember zz)
  have tgt := read ob ly uq.target cl vy (fn.output_mem_of_pairMember aa)
    (fn.output_mem_of_pairMember pp) right z' (fn.output_mem_of_pairMember zz)
  have eq := act.sup_block_l Z top dst keep img s1 hc
    (v := fun i => [z,a,p].get i) (w := fun i => [z',a',p'].get i) (by rowₛ)
  have law := src.trans (eq.trans tgt.symm)
  exact ⟨fun ⟨_,tab,h⟩ => ⟨W,right,law.mp (Rth_positive_d.unique_l tab left ▸ h)⟩,
    fun ⟨_,tab,h⟩ => ⟨T,left,law.mpr (Rth_positive_d.unique_l tab right ▸ h)⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal

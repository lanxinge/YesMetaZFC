import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.RegularTail
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyTruth

/-! # 无下降尾段的站间真表和参数像 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S f g P i x a b A t H D p α : M.Domain}
variable {β m E B J T G ρ σ π θ O y l : M.Domain}
variable {H' P' R' S' c' e' β' θ' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : Ili_tree_d k ω α T O G P)
    {a : Ili_view_d k O P t Y B e S β}
    (tail : Ilc_tail_d k ω T J O G P i t m p Y B e S β a)
include Z tree tail

/-- 用实际末站的表识别起点参数的像，同时认回原迭代图。 -/
theoremₛ Ilc_tail_d.parameter_l (hw : M.IsOmega ω) (row : Rth_level_d k ω e Y β m D ρ) :
    ∃ f y, It_map_d G i t f ∧ Rd_entry_d p y f ∧ M.mem y Y ∧ Rp_row_gen_d k ω β m ρ a.2.2.1 y := by
  haveₛ⟨_,_,_,_,_,f,_,_,y,edge,lev,py,gen,_⟩ := tail.result
  haveₛ⟨ia,ta⟩ := tree.graph.order.bound _ _ (tree.graph.map_bound_l Z edge)
  haveₛ⟨_,_,_,_,_,first⟩ := tree.view_l Z ia
  have ot := (tree.data_l Z ta a).2.2.2
  obtain ⟨rfl,rfl⟩ := lev.unique_l Z hw ot row
  exact ⟨f,y,edge,py,(tree.map_l Z first a edge).inject.1.output_mem_of_pairMember py,gen⟩

end YesMetaZFC.SetTheory.LargeCardinal

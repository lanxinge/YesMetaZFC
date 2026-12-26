import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.RecordedTree
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.PreviousLimit

/-! # 实际树区间上保留前级条件和末行生成性 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S g P i a b A V t D p u α β : M.Domain}
variable {m B J Q T U W G ρ σ θ O C z q n w : M.Domain}

/-- 一次成功的区间计算，保留再次复制所用的前级条件。 -/
structure Ilc_tail_d (l : M.Models KP) (ω T J O G P i t m p Y B e S β : M.Domain)
    (b : Ili_view_d l O P t Y B e S β) : Prop where
  interval : Ili_interval_d T i t J
  earlier : M.mem i t
  result : Ili_result_d l ω J O G P i t m p Y B e S β b
  basis : Ilc_basis_d l ω β m b.2.2.1
  nodes : Ilc_nodes_d l ω J O G P i t m p

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ r e, Rd_entry_d r e O → It_mem_d I e)
    (root : Smem_d I c X Q) (base : Ra_level_d A X) (zero : ∀ x, ¬ M.mem x z)
    (labels : Itp_predicate_d α z O G A P)
include CM tree models root base zero labels

/-- 任取严格较晚的极限站。起点有末行生成参数及前级条件时，
若无法把二者一起带到末站，区间内必有一条实际操作没有给出指定次数的商。 -/
theoremₛ Itp_predicate_d.tail_l (it : Rd_entry_d i t T) (lt : M.mem i t)
    (lim : M.IsLimitOrdinal t) (a : Ili_view_d k O P i U C u S θ)
    (lev : Rth_level_d k ω u U θ m D ρ) (bound : M.IsLimitOrdinal ρ)
    (px : M.mem p U) (gen : Rp_row_gen_d k ω θ m ρ a.2.2.1 p)
    (basis : Ilc_basis_d k ω θ m a.2.2.1) (b : Ili_view_d k O P t Y B e V β) :
    ∃ J, Ilc_tail_d k ω T J O G P i t m p Y B e V β b ∨
      Ili_interval_d T i t J ∧ Ili_mismatch_d k ω T J O G R P m := by
  haveₛ⟨J,seg,out⟩ := labels.interval_l CM tree models root base zero it lt lim
    a lev bound px gen b
  refine ⟨J,?_⟩
  rcases out with good | ⟨_,bad⟩
  · exact (good.basis_l CM tree models root base zero labels seg lt lim a basis).imp
      (fun ok => ⟨seg,lt,good,ok.1,ok.2⟩) (fun miss => ⟨seg,miss⟩)
  refine .inr ⟨seg,bad.resolve_right ?_⟩
  rintro ⟨n,W,σ,su,row,low,ls,g,at',miss⟩
  haveₛ⟨q,qu,names⟩ := basis n W σ su row low ls
  haveₛ⟨w,wu,no⟩ := miss q qu
  have data := labels.indexed_l CM tree models root base zero
  have ot := (data.data_l Z (tree.diagram.order.bound _ _ it).1 a).2.2.2
  exact no (names.read_l Z tree.omega ot a.2.2.1 at' w wu)

end YesMetaZFC.SetTheory.LargeCardinal

import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyStation

/-! # 从有记录的两端取得复制所用的树段 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d γ P i a b r A V t H D : M.Domain}
variable {F p u α β m E B J L Q s T U W G N ρ θ : M.Domain}
variable {O C z l δ : M.Domain}
variable {A' Q' S' c' e' : M.Domain}

/-- 两条枝可有不同编号。逐条保存极限模型、前驱集合与可用的实际边。 -/
structure Ilc_run_d (l : M.Models KP) (ω α T J N O G R P i t m p Y B e S β : M.Domain)
    (a : Ili_view_d l O P t Y B e S β) : Prop where
  tree : Ili_tree_d l ω α T O G P
  tail : Ilc_tail_d l ω T J O G P i t m p Y B e S β a
  old : ∀ r, M.mem r N ↔ M.mem r J ∧ M.mem r t
  path : Ilc_path_d l ω m T N O G P i
  direct : ¬ Ili_mismatch_d l ω T N O G R P m

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ r e, Rd_entry_d r e O → It_mem_d I e)
    (root : Smem_d I c X Q) (base : Ra_level_d A X) (zero : ∀ x, ¬ M.mem x z)
    (labels : Itp_predicate_d α z O G A P)
include CM tree models root base zero labels

/-- 只指定源树区间、行号和起点参数。从记录中取出末站与严格前驱。
若前驱间出现次数不符，返回原树中出问题的操作。 -/
theoremₛ Itp_predicate_d.run_l (it : Rd_entry_d i t T) (lt : M.mem i t)
    (lim : M.IsLimitOrdinal t) (a : Ili_view_d k O P i U C u H θ)
    (lev : Rth_level_d k ω u U θ m D ρ) (bound : M.IsLimitOrdinal ρ)
    (px : M.mem p U) (gen : Rp_row_gen_d k ω θ m ρ a.2.2.1 p)
    (basis : Ilc_basis_d k ω θ m a.2.2.1) :
    ∃ J, Ili_interval_d T i t J ∧ (Ili_mismatch_d k ω T J O G R P m ∨
      ∃ N Y B e S β, ∃ b : Ili_view_d k O P t Y B e S β,
        Ilc_run_d k ω α T J N O G R P i t m p Y B e S β b) := by
  have data := labels.indexed_l CM tree models root base zero
  haveₛ⟨Y,B,e,S,β,b⟩ := data.view_l Z (data.graph.order.bound _ _ it).2
  haveₛ⟨J,out⟩ := labels.tail_l CM tree models root base zero it lt lim a lev bound px gen basis b
  rcases out with tail | ⟨seg,bad⟩
  case inr => exact ⟨J,seg,.inl bad⟩
  haveₛ⟨N,cut,path⟩ := tail.path_l Z data
  refine ⟨J,tail.interval,Classical.or_iff_not_imp_left.mpr fun same =>
    ⟨N,Y,B,e,S,β,b,data,tail,cut,path,?_⟩⟩
  rintro ⟨r,s,V,A',W,E,j,d,L,F,c',Q',δ,e',S',γ,rn,sn,step,first,last,miss⟩
  exact same ⟨r,s,V,A',W,E,j,d,L,F,c',Q',δ,e',S',γ,
    ((cut r).mp rn).1,((cut s).mp sn).1,step,first,last,miss⟩

end YesMetaZFC.SetTheory.LargeCardinal

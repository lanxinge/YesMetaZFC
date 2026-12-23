import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.HistoryFixed

/-! # 交错边同时读取可见参数的序数与有限列
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y c e R j d f P i x a b A V n t h D F q p α : M.Domain}
variable {μ E B L T W G ξ ν O : M.Domain}

/-- 代表的像在 ν 以下同时读对序数和全部有限列。两个代表都允许含有别的对象。 -/
set_predicate Itv_agrees_d / itv_agrees_m (ω A V h ν) in M :=
  ⟪∃ a ∈ V, ∃ b, rd_entry0_sat_l(a,b,h) ∧
    (∀ x ∈ ν, x ∈ b ↔ x ∈ A) ∧
    ∀ n ∈ ω, ∀ t, Fn0_d(n,ν,t) → (t ∈ b ↔ t ∈ A)⟫

theoremₛ Itv_agrees_d.restrict_l (low : M.MemberSubset μ ν) (full : Itv_agrees_d ω A V h ν) :
    Itv_agrees_d ω A V h μ := by
  haveₛ⟨a,av,b,ab,ord,words⟩ := full
  exact ⟨a,av,b,ab,fun x xm => ord _ (low _ xm),
    fun n nw t fn => words n nw t (fn.mono_target_l low)⟩

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (sel : Itp_selected_parent_d ω α T O G R)
include sel
variable (ordered : Itp_length_order_d O R)
include ordered
variable (branch : It_branch_d α T B) (view : Itv_branch_d T O G B Y q f)
include branch view

theoremₛ Itp_edge_d.section_l (step : Itp_edge_d k ω T O G R P i j V D W E h d L F)
    (jb : M.mem j B) (val : Itv_value_d q f i a A)
    (hist : Itp_history_d ω T O G R j ν) (ord : M.IsOrdinal ν) :
    Itv_agrees_d ω A V h ν := by
  have graph := tree.diagram
  have ib := branch.down _ _ (graph.map_bound_l Z step.map) jb
  haveₛ⟨ξ,p,sj,xp,pay⟩ := step.used
  have use : Itp_use_d T R j i ξ d L F := ⟨sj,step.pred,p,xp,pay⟩
  have av := (step.source.domain _).mpr (view.at_l val).2.1
  haveₛ⟨b,_,ab⟩ := step.action.map.inject.1.2.2 a av
  have bA := (view.along_l Z graph ib jb step.map ab).mp val
  obtain ⟨_,coord,words⟩ := view.history_l CM tree models sel (ordered.strict_l Z tree) use hist ord bA
  exact ⟨a,av,b,ab,coord,fun n nw t => words n t nw⟩

end YesMetaZFC.SetTheory.LargeCardinal

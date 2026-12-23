import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CriticalInterleaving

/-! # 沿树的实际支撑界取上确界
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω c e R j d i x y r δ h F p u v α L T U G ξ ν : M.Domain}
variable {δ' O : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models

theoremₛ Itp_history_d.bounded_l (hist : Itp_history_d ω T O G R i ν)
    (all : Itp_history_d ω T O G R α δ)
    (sel : Itp_selected_parent_d ω α T O G R) (later : Itp_use_d T R j u ξ d L F)
    (iu : Rd_entry_d i u T) : M.mem ν δ := by
  have order := tree.diagram.order
  have sub : M.MemberSubset ν d := by
    intro x xn
    haveₛ⟨r,ri,hit⟩ := (hist x).mp xn
    apply later.earlier_l CM tree models sel _ hit
    rcases order.forward _ _ iu with eq | h
    · exact eq ▸ ri
    · exact (order.ordinal.mem (order.bound _ _ iu).2).transitive _ h _ ri
  haveₛ⟨ν',on,read⟩ := tree.history_l CM models i
  obtain rfl := Z.1.eq_of_same_members ν ν' fun x => (hist x).trans (read x).symm
  haveₛ⟨_,_,_,_,_,e⟩ := later.edge_l CM tree models O
  haveₛ⟨_,crit,_⟩ := e.action.critical
  haveₛ⟨δ',od,read'⟩ := tree.history_l CM models α
  obtain rfl := Z.1.eq_of_same_members δ δ' fun x => (all x).trans (read' x).symm
  exact KP.ordinal_mem_transitive_of_subset_l k on crit.ordinal sub od.transitive
    (later.below_l CM tree models all)

end YesMetaZFC.SetTheory.LargeCardinal

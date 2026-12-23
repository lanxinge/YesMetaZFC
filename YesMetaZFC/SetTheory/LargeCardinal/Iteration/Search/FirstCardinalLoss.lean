import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.LimitCardinal

/-! # 旧行长的首个基数性违例只能在活动后继
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S j d f i y b r A V t h F q p α β L : M.Domain}
variable {Q s T c' U G ξ K O : M.Domain}

variable (l : M.Models KP) in
/-- 本站漏掉了某个先前的行号，或已能把它压小。 -/
set_predicate Itc_drop_d / itc_drop_m (O R j) in M using l,l.1 :=
  ⟪∃ ξ ∈ j, ∃ L, Itp_length_d(R,ξ,L) ∧ ¬ Itc_card_d(O,j,L)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (sel : Itp_selected_parent_d ω α T O G R)
include sel
variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include root lim lx acc

/-- 首次违例在实际活动后继。若失去的是更早的行长，在本次供体中
它仍是基数。即使本次前驱并非供体也保留这个结论。 -/
theoremₛ Itc_drop_d.first_l (strict : ¬ Itc_reversal_d R) (ja : M.mem j α)
    (loss : Itc_drop_d O R j) (prior : ∀ s, M.mem s j → ¬ Itc_drop_d O R s) :
    ∃ ξ i d U F, Itp_use_d T R j i ξ d U F ∧
      (¬ Itc_card_d O j U ∨ ∃ L, M.mem L U ∧ Itc_card_d O ξ L ∧ ¬ Itc_card_d O j L) := by
  haveₛ⟨r,rj,L,len,bad⟩ := loss
  have old ⦃t i K⦄ (tj : M.mem t j) (it : M.mem i t) (h : Itp_length_d R i K) : Itc_card_d O t K :=
    Classical.byContradiction fun miss => prior _ tj ⟨i,it,K,h,miss⟩
  rcases (tree.diagram.order.ordinal.mem ja).classify Z.1 with zero | ⟨ξ,ox,succ⟩ | lim'
  · exact (zero _ rj).elim
  case inr.inr => exact (bad (len.limit_card_l CM tree models sel root lim lx acc strict ja lim' old rj)).elim
  have xj := succ.predecessor_mem
  haveₛ⟨i,b,c',e,h,p,prev,xb,_,je,_,xp,step⟩ := tree.steps ξ j ja succ
  rcases step with ⟨pad,_,be,_⟩ | ⟨d,U,F,_,_,_,_,pay,_⟩
  · have rx := ((succ r).mp rj).resolve_right (by
      intro eq
      obtain rfl := Z.1.eq_of_same_members _ _ eq
      haveₛ⟨q,_,_,xq,used⟩ := len
      obtain rfl := tree.move_function.2 _ _ _ xp xq
      haveₛ⟨y,yp⟩ := used.nonempty_l
      exact pad _ yp)
    apply (bad ?_).elim
    intro f V S jf key
    obtain rfl := tree.diagram.model_function.2 _ _ _ je jf
    subst e
    exact old xj rx len _ _ _ xb key
  have use : Itp_use_d T R j i ξ d U F := ⟨succ,prev,p,xp,pay⟩
  refine ⟨ξ,i,d,U,F,use,?_⟩
  rcases (succ r).mp rj with rx | eq
  · have lu : M.mem L U := Classical.byContradiction fun no =>
      strict ⟨r,ξ,L,U,rx,len,use.length_l,no⟩
    exact .inr ⟨L,lu,old xj rx len,bad⟩
  obtain rfl := Z.1.eq_of_same_members _ _ eq
  haveₛ⟨q,_,_,xq,used⟩ := len
  obtain rfl := tree.move_function.2 _ _ _ xp xq
  exact .inl ((used.unique_l pay).2.1 ▸ bad)

end YesMetaZFC.SetTheory.LargeCardinal

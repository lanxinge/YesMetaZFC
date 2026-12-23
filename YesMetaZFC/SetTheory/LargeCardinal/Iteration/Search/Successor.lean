import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.ActiveEdge
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Membership
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax

/-! # 普通迭代树给出的两类后继

恒等填充不增加元素。活动后继保留实际扩张子、旧节点和常值嵌入，
并给出在支撑的真正生成元上比较末端图所需的表。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ u' v' w' E E' B B' C J L Q s T c' : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {N₀ R₀ B₀ B₁ L₁ π₀ F₀ σ₀ L₀ D₁ j₁ σ₁ J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

open Descriptive
variable {O K D₁' H₁ r₂ P₁ D₁ V₁ X₁ Y₁ : M.Domain}
variable {Φ : List Lr_formula}

structure Itp_edge_d (k : M.Models KP) (ω T O G R P i j V D W E h d L F : M.Domain) : Prop where
  pred : It_pred_d T i j
  used : ∃ ξ p, M.SuccessorOf j ξ ∧ Rd_entry_d ξ p R ∧ It_payload_d p d L F
  source : Itp_node_d O P i V D
  target : Itp_node_d O P j W E
  map : It_map_d G i j h
  action : Eg_edge_d k ω V W h d L F

def Itp_covered_d (T J O G j : M.Domain) : Prop :=
  ∀ y, Ep_at_d O j y → ∃ i x, M.mem i J ∧ M.mem i j ∧ Rd_entry_d i j T ∧
    Ep_at_d O i x ∧ It_arrow_d G i j x y

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models

theoremₛ It_tree_d.incoming_l (P : M.Domain) (ja : M.mem j α) (succ : M.SuccessorOf j ξ) :
    (∃ p, Rd_entry_d ξ p R ∧ (∀ x, ¬ M.mem x p) ∧ It_pred_d T ξ j ∧
      ∀ y, Ep_at_d O j y → Ep_at_d O ξ y ∧ It_arrow_d G ξ j y y) ∨
      ∃ i V D W E h d L F, Itp_edge_d k ω T O G R P i j V D W E h d L F := by
  haveₛ⟨i,b,c',e,h,p,pred,xb,ic,je,ij,xp,step⟩ := tree.steps ξ j ja succ
  have graph := tree.diagram
  haveₛ⟨V,S,K,mv,parent⟩ := (tree.sources _ _ ic).mem_l Z (models _ _ ic)
  haveₛ⟨W,Q,mw,tw⟩ := models _ _ je
  rcases step with pad | active
  · obtain rfl := pad.2.1
    refine .inl ⟨p,xp,pad.1,pred,?_⟩
    intro y yj
    haveₛ⟨U,fn⟩ := graph.family_l Z
    have yw := (ep_at_read_l fn je mw.1.1).mp yj
    haveₛ next := graph.elementary via [mv.1, mw.1]
    have src : M.mem y V := by
      obtain ⟨_,_,rfl,_⟩ := pad
      obtain rfl := graph.model_function.2 _ _ _ ic xb
      obtain ⟨rfl,rfl⟩ := smdl_unique_l I mv.1 mw.1
      exact yw
    haveₛ⟨z,_,yz⟩ := next.1.1.2.2 _ src
    exact ⟨(ep_at_read_l fn ic mv.1.1).mpr src,h,ij,(pad.2.2.2 _ _ yz).symm ▸ yz⟩
  · haveₛ⟨U,T₀,K₀,mu,owner⟩ := (tree.sources _ _ xb).mem_l Z (models _ _ xb)
    haveₛ⟨D,src⟩ := itp_node_l k graph.model_function ic mv P
    haveₛ⟨E,dst⟩ := itp_node_l k graph.model_function je mw P
    have pay : ∃ d L F, It_payload_d p d L F := by
      haveₛ⟨d,L,F,_,_,_,_,hp,_⟩ := active
      exact ⟨d,L,F,hp⟩
    haveₛ⟨d,L,F,hp⟩ := pay
    exact .inr ⟨i,V,D,W,E,h,d,L,F,pred,⟨ξ,p,succ,xp,hp⟩,src,dst,ij,(fillₛ active.edge_l via [])⟩

end YesMetaZFC.SetTheory.LargeCardinal

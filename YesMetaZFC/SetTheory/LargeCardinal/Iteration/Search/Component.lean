import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Return
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLimit
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGeneratedRigidity

/-! # 带标号关系系统的一元谓词

O 保存各分量的普通隶属结构，P 给带标号的元素加一元谓词。
因而关系直极限始终使用真正的隶属边，谓词单独沿图传递。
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

structure Itp_node_d (O P i V D : M.Domain) : Prop where
  domain : ∀ x, M.mem x V ↔ Ep_at_d O i x
  relation : ∀ ⦃x y⦄, M.mem x V → M.mem y V → (Ep_rel_d O i x y ↔ M.mem x y)
  sub : M.MemberSubset D V
  tag : ∀ ⦃x u⦄, M.mem x V → KPair_d M u i x → (M.mem x D ↔ M.mem u P)

theoremₛ Itp_node_d.unique_l (k : M.Models KP) (a : Itp_node_d O P i V D)
    (b : Itp_node_d O P i V' D') : V = V' ∧ D = D' := by
  obtain rfl := k.1.eq_of_same_members V V' fun x => (a.domain x).trans (b.domain x).symm
  refine ⟨rfl,k.1.eq_of_same_members D D' fun x => ?_⟩
  by_cases xv : M.mem x V
  · obtain_dep ⟨u,key⟩ := (kp_pair_l k).total i x
    exact (a.tag xv key).trans (b.tag xv key).symm
  exact iff_of_false (mt (a.sub x) xv) (mt (b.sub x) xv)

def Itp_maps_d (k : M.Models KP) (J O G P : M.Domain) : Prop :=
  ∀ ⦃i j h⦄, M.mem i J → M.mem j J → It_map_d G i j h →
    ∃ V D W E, Itp_node_d O P i V D ∧ Itp_node_d O P j W E ∧
      Spred_s1_emb_d (kp_pair_l k) V D W E h

variable (k : M.Models KP)
local_alias "I" => kp_pair_l k

theoremₛ itp_node_l (fn : M.IsSetFunction I O) (ic : Rd_entry_d i c O) (code : Smem_d I c V R)
    (P : M.Domain) : ∃ D, Itp_node_d O P i V D := by
  obtainₛ D,read := ⟪x ∈ V | rd_entry0_sat_l(i,x,P)⟫ via₀ k
  have same {c' V' R'} (ic' : Rd_entry_d i c' O) (tag : KPair_d M c' V' R') :
      V' = V ∧ R' = R := kpair_injective_l M (fn.2 _ _ _ ic' ic ▸ tag) code.1.1
  refine ⟨D,?_,?_,fun _ h => ((read _).mp h).1,?_⟩
  · intro x
    refine ⟨fun xv => ⟨c,V,R,ic,code.1.1,xv⟩,?_⟩
    rintro ⟨d,W,S,id',tag,xw⟩
    exact (same id' tag).1 ▸ xw
  · intro x y xv yv
    refine ⟨?_,fun xy => ⟨c,V,R,ic,code.1.1,(code.2 _ _).mpr ⟨xv,yv,xy⟩⟩⟩
    rintro ⟨d,W,S,id',tag,xy⟩
    exact ((code.2 x y).mp ((same id' tag).2 ▸ xy)).2.2
  · intro x u xv tag
    refine (read x).trans ⟨?_,fun up => ⟨xv,u,tag,up⟩⟩
    rintro ⟨_,v,key,vp⟩
    exact kpair_unique_l M k.1 key tag ▸ vp

theoremₛ Itb_tail_d.component_l (diag : Itb_tail_d I α T J O G) (maps : Itp_maps_d k J O G P)
    (ij : M.mem i J) : ∃ V D, Itp_node_d O P i V D ∧ ∃ x, M.mem x V := by
  obtain_dep ⟨g,gg⟩ := (diag.edges ij ij).mp (diag.tree.refl _ (diag.sub _ ij))
  obtain_dep ⟨V,D,_,_,src,_,_,_,_,_,left,_,_⟩ := maps ij ij gg
  exact ⟨V,D,src,left.1.2.1⟩

theoremₛ Itp_maps_d.step_l (maps : Itp_maps_d k J O G P) (ij : M.mem i J) (jj : M.mem j J)
    (arrow : It_map_d G i j h) (a : Itp_node_d O P i V D) (b : Itp_node_d O P j W E) :
    Spred_s1_emb_d I V D W E h := by
  obtain_dep ⟨_,_,_,_,src,dst,emb⟩ := maps ij jj arrow
  obtain ⟨rfl,rfl⟩ := a.unique_l k src
  obtain ⟨rfl,rfl⟩ := b.unique_l k dst
  exact emb

end YesMetaZFC.SetTheory.LargeCardinal

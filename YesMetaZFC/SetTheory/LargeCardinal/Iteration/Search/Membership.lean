import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Component

/-! # 普通初等迭代图给出的尾段

在任意指定指标集上，普通隶属模型的完整初等箭头自动给出
有标号系统及其空谓词下的 Σ₁ 图。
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

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (tree : It_diagram_d I ω α T O G)
include hw tree

theoremₛ It_diagram_d.atomic_l : It_rel_diagram_d I α T O G := by
  refine ⟨tree.order,tree.model_function,tree.model_domain,tree.models,tree.map_function,tree.map_domain,?_,tree.identity,tree.comp⟩
  intro i j f c X R d Y S ij ic jd mx my
  have m := tree.elementary i j f c X R d Y S ij ic jd mx my
  exact ⟨m.1,fun _ _ _ _ => m.relation_l I Z hw mx my⟩

theoremₛ It_diagram_d.membership_l (sub : M.MemberSubset J α)
    (models : ∀ i, M.mem i J → ∀ c X R, Rd_entry_d i c O → Smdl_d I c X R → Smem_d I c X R)
    (empty : ∀ x, ¬ M.mem x P) :
    Itb_tail_d I α T J O G ∧ Itp_maps_d k J O G P := by
  have node {i c X R} (ic : Rd_entry_d i c O) (mem : Smem_d I c X R) : Itp_node_d O P i X P := by
    obtain_dep ⟨D,m⟩ := itp_node_l k tree.model_function ic mem P
    have eq := Z.1.eq_of_same_members D P fun x => iff_of_false (by
      intro xd
      obtain_dep ⟨u,key⟩ := I.total i x
      exact empty u ((m.tag (m.sub x xd) key).mp xd)) (empty _)
    exact eq ▸ m
  refine ⟨(tree.atomic_l Z hw).tail_l k sub,?_⟩
  intro i j f ij jj edge
  obtain_dep ⟨c,X,R,ic,sx⟩ := tree.model_l Z (sub _ ij)
  obtain_dep ⟨d,Y,S,jd,sy⟩ := tree.model_l Z (sub _ jj)
  have mx := models _ ij _ _ _ ic sx
  have my := models _ jj _ _ _ jd sy
  exact ⟨X,P,Y,P,node ic mx,node jd my,spred_s1_of_emb_l I Z hw
    ⟨c,R,d,S,mx.empty_pred_l I empty,my.empty_pred_l I empty,tree.elementary _ _ _ _ _ _ _ _ _ edge ic jd sx sy⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal

import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Common
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedRigidity
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaReflection

/-! # 最终图在共同超幂后继上的一致性

只需支撑生成和后续箭头逐点固定这些坐标。
输入上界可以高于真正临界点，支撑界也可以小于行的索引。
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
variable (left : Itp_eval_d T J O G A Y P Q H B w) (right : Itp_eval_d T J O G A Y P Q H B' w')
include left right
variable (hw : M.IsOmega ω) (diag : Itb_tail_d I α T J O G) (maps : Itp_maps_d k J O G P)
    (ty : M.TransitiveSet Y) (qy : M.MemberSubset Q Y)
include hw diag maps ty qy

omit hw diag maps ty qy in
theoremₛ Itp_same_d.on_image_l (ii : M.mem i J) (ib : M.mem i B) (ib' : M.mem i B')
    (old : Itp_same_d i w w') (src : Itp_node_d O P i V D)
    (edge : It_map_d G i j h) (h₀ : Ra_delta_map_d k V W h)
    (line : Itp_row_d j W w g) (line' : Itp_row_d j W w' g')
    (out : Ra_delta_map_d k W Y g') (xy : Rd_entry_d x y h) (ya : Rd_entry_d y a g) :
    Rd_entry_d y a g' := by
  have xv := h₀.inject.1.input_mem_of_pairMember xy
  have yw := h₀.inject.1.output_mem_of_pairMember xy
  obtain_dep ⟨t,tag⟩ := I.total j y
  obtain_dep ⟨b,_,yb⟩ := out.inject.1.2.2 _ yw
  have ab := old.image_l left right k ii ib ib' ((src.domain _).mp xv) ⟨h,edge,xy⟩ tag
    ((line yw tag a).mp ya) ((line' yw tag b).mp yb)
  exact ab.symm ▸ yb

theoremₛ Itp_same_d.generated_l (ii ib ib')
    (jj : M.mem j J) (jb : M.mem j B) (jb' : M.mem j B')
    (old src) (dst : Itp_node_d O P j W E)
    (tv : M.TransitiveSet V) (tw : M.TransitiveSet W)
    (edge) (span : Eg_hull_d ω V h d χ W)
    (low : M.TransitiveSet χ)
    (fixed : ∀ ⦃u e⦄, M.mem u J → It_map_d G j u e → ∀ x, M.mem x χ → Rd_entry_d x x e) :
    Itp_same_d j w w' := by
  obtain_dep ⟨g,first,line⟩ := left.row_l k jj jb dst
  obtain_dep ⟨g',second,line'⟩ := right.row_l k jj jb' dst
  have h₀ := (maps.step_l k ii jj edge src dst).bounded_l k tv tw
  have f := (first.elementary_l k diag maps qy).bounded_l k tw ty
  have f' := (second.elementary_l k diag maps qy).bounded_l k tw ty
  have low₁ := first.fixed_l k diag maps low fun {_ _} _ uj => fixed uj
  have low₂ := second.fixed_l k diag maps low fun {_ _} _ uj => fixed uj
  obtain rfl := span.rigidity_l Z hw tw h₀ f f'
    (fun {_ _ _} => old.on_image_l Z left right ii ib ib' src edge h₀ line line' f')
    (fun {x _} hx xy => f.inject.1.1.2 _ _ _ (low₁ x hx) xy ▸ low₂ x hx)
  balance [left.same_l, fn0_of_function_l, f.inject.1]

end YesMetaZFC.SetTheory.LargeCardinal

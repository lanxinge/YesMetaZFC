import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Terminal

/-! # 短被动分支在生成源上的末端图相同

同一标记使参数像相同。各过渡图固定的传递种子在极限仍固定，
故两条枝给出同一个规范壳，取其逆坍塌即可。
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
variable (hw : M.IsOmega ω) (diag : Itb_tail_d I α T J O G) (maps : Itp_maps_d k J O G P)
    (target : Ra_level_d Q Y) (qy : M.MemberSubset Q Y) (tr : M.TransitiveSet E)
    (gen : Ra_generated_d k ω D V E a)
    (fix : ∀ ⦃j h⦄, M.mem j J → It_map_d G i j h → ∀ x, M.mem x E → Rd_entry_d x x h)
include hw diag maps target qy tr gen fix

theoremₛ Itp_last_d.agree_l (left : Itp_last_d T J O G A Y P Q H B i V D g)
    (right : Itp_last_d T J O G A Y P Q H' B' i V D g')
    (mark : Rd_entry_d a b g) (mark' : Rd_entry_d a b g') : g = g' := by
  have f := left.elementary_l k diag maps qy
  have f' := right.elementary_l k diag maps qy
  have low := left.fixed_l k diag maps tr (fun {_ _} _ jj => fix jj)
  have low' := right.fixed_l k diag maps tr (fun {_ _} _ jj => fix jj)
  refine (gen.rigidity_l Z hw target gen f f' ?_).2.2
  obtain_dep ⟨_,_,_,_,_,_,u⟩ := f
  obtain_dep ⟨_,_,_,_,_,_,v⟩ := f'
  intro y
  apply exists_congr
  intro x
  apply and_congr_right
  rintro (xe | rfl)
  · exact ⟨fun xy => u.inject.1.1.2 _ _ _ (low x xe) xy ▸ low' x xe,
      fun xy => v.inject.1.1.2 _ _ _ (low' x xe) xy ▸ low x xe⟩
  · exact ⟨fun ay => u.inject.1.1.2 _ _ _ mark ay ▸ mark',
      fun ay => v.inject.1.1.2 _ _ _ mark' ay ▸ mark⟩

theoremₛ Itb_match_d.common_l (rows : It_rows_d J O G A p h t)
    (ij : M.mem i J) (src : Itp_node_d O P i V D) (av : M.mem a V) (by' : M.mem b Y)
    (tag : KPair_d M s i a) (mark : Rd_entry_d s b H) (ans : Itb_match_d α T J O G A Y P Q A H B) :
    ∃ g, Spred_s1_emb_d I V D Y Q g ∧ Rd_entry_d a b g ∧
      ∀ B', Itb_match_d α T J O G A Y P Q A H B' → M.mem i B' ∧
        Itp_last_d T J O G A Y P Q H B' i V D g := by
  obtain_dep ⟨_,g,left,ab⟩ := ans.start_l k rows ij src av by' tag mark
  refine ⟨g,left.elementary_l k diag maps qy,ab,?_⟩
  intro B' other
  obtain_dep ⟨ib,g',right,ab'⟩ := other.start_l k rows ij src av by' tag mark
  obtain rfl := left.agree_l Z hw diag maps target qy tr gen fix right ab ab'
  exact ⟨ib,right⟩

end YesMetaZFC.SetTheory.LargeCardinal

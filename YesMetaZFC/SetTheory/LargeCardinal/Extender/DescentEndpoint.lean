import YesMetaZFC.SetTheory.LargeCardinal.Extender.DescentReduction
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedLowGraph
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAgreementRestriction

/-! # 还原作用段和早站的共同后继

两个谓词在 V₀ 上相同。若还原层高于 V₀，原共同后继 b₀
及其对应低层在延拓下的像正是 b 和 V。等高时两个作用段都止于低层。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {N₀ R₀ B₀ B₁ L₁ π₀ F₀ σ₀ L₀ D₁ j₁ σ₁ J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

open Ideal

theoremₛ Ew_reduction_d.cut_l (hw : M.IsOmega ω) (ld : M.IsLimitOrdinal d)
    (tx : M.TransitiveSet X) (ht : Ra_height_d b V)
    (red : Ew_reduction_d k ω μ W₀ B L U j N A σ b V d W π ζ S F X G R
      P i H₀ N₀ A₀ σ₀ τ b₀ V₀ d₀ g π₀ F₀ X₀ B₀ f G₀ R₀ s T) :
    (∀ x, M.mem x V₀ → (M.mem x A₀ ↔ M.mem x B₀)) ∧ InnerModel.Ja_value_d B₀ b₀ V₀ ∧
      ∃ β₀, Ra_power_cut_d B₀ b₀ V₀ d₀ β₀ X₀ ∧
        ((b₀ = β₀ ∧ V₀ = X₀ ∧ V = X) ∨
          (M.mem b₀ β₀ ∧ Ra_card_d b₀ X₀ ∧ Rd_entry_d b₀ b f ∧ Rd_entry_d V₀ V f)) := by
  have old := red.station
  have ext := red.lower
  obtain_dep ⟨same,lv,β₀,cut⟩ := ext.agree.restriction_l Z old.limit.1 old.level ext.level
    old.passive ext.passive ext.restriction
  have low : Ra_image_union_d f V₀ V := fun y => (old.union y).trans
    (exists_congr fun x => and_congr_right fun xv => exists_congr fun z =>
      and_congr ((ext.restriction.2 x z).trans (and_iff_right xv)) Iff.rfl)
  refine ⟨same,lv,β₀,cut,?_⟩
  rcases KP.ordinal_trichotomy_l k old.limit.1 cut.ordinal with eq | lt | gt
  · have full := ja_value_unique_l K (eq ▸ lv) cut.level
    refine .inl ⟨eq,full,Z.1.eq_of_same_members V X fun y => (low y).trans ⟨?_,?_⟩⟩
    · rintro ⟨_,_,z,xz,yz⟩
      exact tx z (ext.map.inject.1.output_mem_of_pairMember xz) _ yz
    · intro yx
      obtain_dep ⟨x,z,xz,yz⟩ := ext.cofinal y yx
      exact ⟨x,full.symm ▸ ext.map.inject.1.input_mem_of_pairMember xz,z,xz,yz⟩
  · have bx := ja_value_ordinals_l K cut.ordinal cut.level b₀ lt
    have vx := ja_value_mem_l K lt lv cut.level
    obtain_dep ⟨y,_,vy⟩ := ext.map.inject.1.2.2 V₀ vx
    have step := ((ext.restriction.2 d₀ d).mp old.index).2
    have lim : M.IsLimitOrdinal d₀ := by
      transferₛ from ld via ext.map.delta using [step,k,KP.limit0_delta_l] reading KP.limit0_sat_l
    have sup := ext.generates.low_image_l Z hw lim old.limit lv old.height old.below old.size
      cut tx ext.map step vy
    have vv : Rd_entry_d V₀ V f := Z.1.eq_of_same_members y V
      (fun x => (sup x).trans (low x).symm) ▸ vy
    obtain_dep ⟨u,_,bu⟩ := ext.map.inject.1.2.2 b₀ bx
    have height := ext.map.height_l k bu vv old.height
    have bb := Z.1.eq_of_same_members u b (fun x => (height x).trans (ht x).symm)
    exact .inr ⟨lt,cut.cardinal_l Z hw old.limit lv old.height old.below old.size bx,bb ▸ bu,vv⟩
  · exact (KP.mem_irrefl_d k β₀ (cut.above _ gt)).elim

end YesMetaZFC.SetTheory.LargeCardinal

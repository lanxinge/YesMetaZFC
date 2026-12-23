import YesMetaZFC.SetTheory.LargeCardinal.Extender.BoundedPair
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SectionRoots

/-! # 零次商第二轮的有界分支

按共同后继的共尾度分支。当共尾度不为 ω 时，在任意可数批指定参数上
同时取壳。上方两根给出的可数编码的任一指定性质都能在下方重新实现。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ m u' v' w' E E' B B' J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {N₀ S' B₂ P₀ P₁ D₂ V₁ W₁ Y₁ U₁ e₂ L₀ D₁ B₀ B₁ T₁ I₀ I₁ σ₀ σ₁ F₀ F₁ j₁ π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

def Ew_repeat_d (l : M.Models KP) (ω W Y₀ P Y' P' Y Q X A V T₀ d ζ : M.Domain) : Prop :=
  ∀ E, M.CardinalLessOrEqual (kp_pair_l l) E ω → ∀ Φ : List Lr_formula,
    ∃ N₀ τ U B₀ U' B₁ T δ j₀ g, Lr_map_d l ω N₀ τ Φ ∧ M.CardinalLessOrEqual (kp_pair_l l) N₀ ω ∧
      (∀ y, M.mem y E → ∃ x, Rd_entry_d x y τ) ∧ Lr_sections_d l ω τ ∧ Lr_choices_d N₀ ∧ Ek_hull_d N₀ ∧
      Lr_pair_d l ω ω Y' P' Y Q T₀ ζ τ U B₀ U' B₁ T δ j₀ g ∧
      ∀ p₀, M.mem p₀ N₀ → ∃ e, Rdg_small_d l ω N₀ e U B₀ U' B₁ T δ p₀ ∧
        ∀ φ : Formula 1 1, φ.FreeClosed → Rh_holds_d W e φ →
          ∃ N₀ e U B₀ U' B₁ T δ p₀ j₀ g, Rdg_small_d l ω N₀ e U B₀ U' B₁ T δ p₀ ∧
            Rh_holds_d W e φ ∧ Spred_emb_d (kp_pair_l l) ω U B₀ Y₀ P j₀ ∧
            Ra_delta_map_d l U' X g ∧ Ra_fin_map_d l U' B₁ X A g ∧ Ra_cards_d U' X g ∧
            Rd_entry_d δ d j₀ ∧ Rd_entry_d δ d g ∧
            ∀ x, M.mem x T → ∃ y, M.mem y V ∧ Rd_entry_d x y j₀ ∧ Rd_entry_d x y g

variable (hw : M.IsOmega ω) (ld : M.IsLimitOrdinal d) (lb : M.IsLimitOrdinal b)
    (lv : InnerModel.Ja_value_d A b V) (ht : Ra_height_d b V) (db : M.mem d b)
    (num : Ra_local_size_d d b V) (cut : Ra_power_cut_d A b V d β X)
include hw ld lb lv ht db num cut
variable (reg : M.IsRegularCardinal I χ) (wc : M.mem ω χ)
    (hh : H_d I χ W) (tn : M.TransitiveSet N) (cn : Ra_closed_d A N) (wn : M.mem ω N)
    (emb : Spred_emb_d I ω N A W H' σ)
    (vv : Rd_entry_d V V' σ) (res : M.IsRestrictionOf I π σ V)
    (low : Ra_image_union_d π V T₀) (sec : Ew_section_d k ω A d b V β X σ ζ F ρ T₀ H' G R Y J j)
include reg wc hh tn cn wn emb vv res low sec

theoremₛ Ew_section_d.bounded_l (yy : Rd_entry_d Y₀ Y' σ) (ty : M.TransitiveSet Y₀)
    (vy : M.MemberSubset V Y₀) (acc : Ra_acceptable_d k A β) (rv : M.mem r V)
    (gen : Ra_generated_d k ω A X r p) (cf : ¬ M.IsCofinality I ω b) :
    ∃ P P' Q, Ra_cut_d A Y₀ P ∧ Ra_cut_d H' Y' P' ∧ Rd_entry_d P P' σ ∧
      Ra_level_d Q Y ∧ Ra_fin_map_d k X A Y Q j ∧
      (∀ x, M.mem x T₀ → (M.mem x H' ↔ M.mem x Q)) ∧
      Ew_repeat_d k ω W Y₀ P Y' P' Y Q X A V T₀ d ζ := by
  have tw := ZF.h_transitive_l I Z hh
  have dv := ((ht d).mp db).1
  haveₛ⟨P,P',Q,left,right,pp,level,fin,same,qy,ty',sub,first,second,mark⟩ :=
    sec.roots_l Z tn tw cn (spred_s1_of_emb_l I Z hw emb) vv res lv dv low yy ty vy
  have ends : (V = X ∧ T₀ = Y) ∨ Rd_entry_d V T₀ j :=
    sec.endpoint.imp And.right (fun h => h.2.2.1)
  have step := (sec.same d dv ζ).mp sec.move
  refine ⟨P,P',Q,left,right,pp,level,fin,same,fun E small Φ => ?_⟩
  exact sec.hull.bounded_pair_l C hw reg wc hh tn wn emb yy pp step vv sub ld lb lv ht db num cut
    rv gen acc sec.collapse.transitive sec.map fin sec.cofinal sec.move ends cf
    (fun x xv y => (sec.same x xv y).mp) ty' (fun _ h => (right.1 _ h).1) qy level first second mark small Φ

end YesMetaZFC.SetTheory.LargeCardinal

import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftSeed

/-! # 零次移位定理

只给定目标关系的良基性。先转移原始边，继而坍塌两侧，并给出
保持有界真值的商图和两张常值图组成的交换方块。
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
variable {J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (base : Ew_source_d k ω d ζ X F) (map : Ra_delta_map_d k X Y π)
    (dd : Rd_entry_d d d' π) (sub : M.MemberSubset δ d') (inj : Co_inj0_d ζ ζ' s)
    (push : Ew_push_d ω ζ ζ' F F' π s)
include hw ob lx base map dd sub inj push
variable (raw : Ew_raw_d ω d ζ X F G R) (out : Ew_raw_d ω δ ζ' Y F' G' R')
include raw out
variable (oa : M.IsOrdinal α) (ly : InnerModel.Ja_value_d B α Y) (dy : M.mem δ Y)
    (target : Ew_source_d k ω δ ζ' Y F')
include oa ly dy target

/-- 固定目标坍塌和目标常值图时，移位仍使用给定的两张图。 -/
theoremₛ Ew_raw_d.shift_to_l (im : Wc_map_d G' R' V J') (new : Ew_diag_d δ ζ' J' j₀) :
    ∃ U J j L τ, Wc_map_d G R U J ∧ Ew_diag_d d ζ J j ∧ Ra_delta_map_d k X U j ∧ Ra_cofinal_d U j ∧
      Ew_motion_d ζ ζ' δ π s G G' L ∧ Ew_square_d J L J' τ ∧ Ra_delta_map_d k U V τ ∧
      ∀ x y u v, Rd_entry_d x y π → Rd_entry_d x u j → Rd_entry_d y v j₀ → Rd_entry_d u v τ := by
  have dx := map.inject.1.input_mem_of_pairMember dd
  have src := ja_generated_source_l Z hw ob lx dx
  have dst := ja_generated_source_l Z hw oa ly dy
  obtain_dep ⟨L,m⟩ := raw.motion_l Z hw ob lx map dd sub inj out dst
  have low := wf_of_map_l Z (im.well_founded_l k) m.1 fun _ _ _ _ =>
    m.relation_l Z hw ob lx base map dd sub inj push raw out
  obtain_dep ⟨U,J,col⟩ := wc_map_exists_l Z low
  obtain_dep ⟨j,old,f,co⟩ := raw.embedding_l Z hw ob lx dx base col
  obtain_dep ⟨τ,lift,sq⟩ := m.collapse_l Z hw ob lx base map dd sub inj push raw out oa ly dy target col im
  exact ⟨U,J,j,L,τ,col,old,f,co,m,sq,lift,
    fun _ _ _ _ => sq.diagonal_l Z hw src base.nonempty map dd sub raw out oa ly dy target m col im old new⟩

theoremₛ Ew_raw_d.shift_l (wf : Wf_rel_d G' R') :
    Wf_rel_d G R ∧ ∃ U V J J' j j₀ L τ,
      Wc_map_d G R U J ∧ Wc_map_d G' R' V J' ∧
      Ew_diag_d d ζ J j ∧ Ra_delta_map_d k X U j ∧ Ra_cofinal_d U j ∧
      Ew_diag_d δ ζ' J' j₀ ∧ Ra_delta_map_d k Y V j₀ ∧ Ra_cofinal_d V j₀ ∧
      Ew_motion_d ζ ζ' δ π s G G' L ∧ Ew_square_d J L J' τ ∧ Ra_delta_map_d k U V τ ∧
      ∀ x y u v, Rd_entry_d x y π → Rd_entry_d x u j → Rd_entry_d y v j₀ → Rd_entry_d u v τ := by
  obtain_dep ⟨V,J',im⟩ := wc_map_exists_l Z wf
  obtain_dep ⟨j₀,new,g,co'⟩ := out.embedding_l Z hw oa ly dy target im
  obtain_dep ⟨U,J,j,L,τ,col,old,f,co,m,sq,lift,comm⟩ :=
    raw.shift_to_l Z hw ob lx base map dd sub inj push out oa ly dy target im new
  exact ⟨col.well_founded_l k,U,V,J,J',j,j₀,L,τ,col,im,old,f,co,new,g,co',m,sq,lift,comm⟩

end YesMetaZFC.SetTheory.LargeCardinal

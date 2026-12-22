import YesMetaZFC.SetTheory.LargeCardinal.Extender.CountableRepresentatives
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateClubMap

/-! # 零次长商中可数模型的复制

同时实现小模型的全部有限基检验。由有限基保持恢复有界初等性，
由单独的基数检验保留真基数。额外给定的可数名字也在同一赋值下求值。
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
    (dx : M.mem d X) (base : Ew_source_d k ω d ζ X F)
include hw ob lx dx base
variable (raw : Ew_raw_d ω d ζ X F G R) (col : Wc_map_d G R Y J)
include raw col
variable (diag : Ew_diag_d d ζ J j) (fin : Ra_fin_map_d k X P Y Q j)
    (co : Ra_cofinal_d Y j) (cl : Ra_closed_d P X)
include diag fin co cl
variable (acc : Ra_acceptable_d k A β)
include acc
variable (tn : M.TransitiveSet N) (tw : M.TransitiveSet W)
    (cn : Rd_closed_d N) (wn : M.mem ω N) (emb : Spred_s1_emb_d I N H W H' σ)
    (dz : Rd_entry_d d ζ σ) (closed : ∀ f, Fn0_d ω N f → M.mem f N)
    (lines : ∀ f, Fn0_d ω ζ f → M.mem f W) (dc : Dc_d I ω)
    (seq : Fseq_space_d I ω ζ S) (fam : Es_family_d I π d ζ S F) (sub : M.MemberSubset π σ)
include tn tw cn wn emb dz closed lines dc seq fam sub

theoremₛ Ew_raw_d.copy_l (m : Ra_fin_map_d k U B Y Q g) (cards : Ra_cards_d U Y g)
    (small : M.CardinalLessOrEqual I U ω) (ag : M.MemberSubset A' G) (aw : M.CardinalLessOrEqual I A' ω) :
    ∃ e f D, Fn0_d ζ d e ∧ Ra_fin_map_d k U B X P f ∧ Ra_cards_d U X f ∧
      M.MemberSubset A' D ∧ Ew_represents_d J g D ∧ Ew_evaluates_d d ζ J g D e f := by
  obtain_dep ⟨D,ad,dg,size,names⟩ := ew_representatives_l Z hw dc col m.inject.1 small ag aw
  obtain_dep ⟨T,L,tw',_,yes,read⟩ := raw.diagram_l Z hw ob lx dx base col diag fin co cl acc dg size
  obtain_dep ⟨e,fe,all⟩ := ew_realize_l Z hw tn tw cn wn emb dz closed lines base.nonempty dc seq fam sub tw' yes
  balance via [(read e fe all).evaluate_l Z raw dg names m cards]

/-- 给定公共锚点，直接把它指定为常值代表。 -/
theoremₛ Ew_raw_d.pointed_l (m : Ra_fin_map_d k U B Y Q g) (cards : Ra_cards_d U Y g)
    (small : M.CardinalLessOrEqual I U ω) (lev : Ra_level_d B U)
    (xy : Rd_entry_d x y g) (uy : Rd_entry_d u y j) :
    ∃ f, Ra_delta_map_d k U X f ∧ Ra_fin_map_d k U B X P f ∧ Ra_cards_d U X f ∧ Rd_entry_d x u f := by
  obtain_dep ⟨p,py,cp⟩ := diag uy
  obtainₛ D,one := ⟪{p}⟫
  have dg : M.MemberSubset D G := fun a h => ((one a).mp h).symm ▸ (col.function.bound_l py).1
  obtain_dep ⟨z,zero,zw⟩ := hw.1.1
  have dw : M.CardinalLessOrEqual I D ω := by
    obtainₛ F',const,read := ⟪D ↦ z ∈ ω⟫ using I via zw
    exact ⟨F',const,fun a b t at' bt => ((one a).mp (const.input_mem_of_pairMember at')).trans
      ((one b).mp (const.input_mem_of_pairMember bt)).symm⟩
  obtain_dep ⟨e,f,_,fe,pl,keep,ad,_,eval⟩ := raw.copy_l Z hw ob lx dx base col diag fin co cl acc tn tw
    cn wn emb dz closed lines dc seq fam sub m cards small dg dw
  exact ⟨f,pl.delta_l Z lev (ja_value_trans_l K lx) ⟨x,m.inject.1.input_mem_of_pairMember xy⟩,
    pl,keep,(eval xy (ad _ ((one p).mpr rfl)) py).mpr (cp e fe)⟩

end YesMetaZFC.SetTheory.LargeCardinal

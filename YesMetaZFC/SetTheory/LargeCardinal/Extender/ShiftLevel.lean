import YesMetaZFC.SetTheory.LargeCardinal.Extender.Shift
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCardinalSquare
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTraceSquare
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateClubMap

/-! # 带被动序列的零次移位

两个商均由原始图坍塌而来。通过共尾性辨认 Jensen 层和被动谓词后，
移位图保持其有限基。右上层可接受时，原图与移位图保持基数的条件相同。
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

structure Ew_lift_d (l : M.Models KP)
    (X Y A B π G R G' R' U P V Q J J' j j₀ L τ : M.Domain) : Prop where
  source : Wc_map_d G R U J
  target : Wc_map_d G' R' V J'
  old : Ra_level_d P U
  new : Ra_level_d Q V
  left : Ra_fin_map_d l X A U P j
  right : Ra_fin_map_d l Y B V Q j₀
  left_cofinal : Ra_cofinal_d U j
  right_cofinal : Ra_cofinal_d V j₀
  names : Ew_square_d J L J' τ
  map : Ra_delta_map_d l U V τ
  passive : Ra_fin_map_d l U P V Q τ
  commute : ∀ x y u v, Rd_entry_d x y π → Rd_entry_d x u j → Rd_entry_d y v j₀ → Rd_entry_d u v τ

theoremₛ Ew_raw_d.shift_level_l (hw : M.IsOmega ω)
    (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (oa : M.IsOrdinal α) (ly : InnerModel.Ja_value_d B α Y)
    (base : Ew_source_d k ω d ζ X F) (target : Ew_source_d k ω δ ζ' Y F')
    (fin : Ra_fin_map_d k X A Y B π) (dd : Rd_entry_d d d' π) (dy : M.mem δ Y)
    (sub : M.MemberSubset δ d') (inj : Co_inj0_d ζ ζ' s) (push : Ew_push_d ω ζ ζ' F F' π s)
    (raw : Ew_raw_d ω d ζ X F G R) (out : Ew_raw_d ω δ ζ' Y F' G' R') (wf : Wf_rel_d G' R') :
    Wf_rel_d G R ∧ ∃ U P V Q J J' j j₀ L τ,
      Ew_motion_d ζ ζ' δ π s G G' L ∧ Ew_diag_d d ζ J j ∧ Ew_diag_d δ ζ' J' j₀ ∧
      Ew_lift_d k X Y A B π G R G' R' U P V Q J J' j j₀ L τ ∧
      (Ra_acceptable_d k B α → (Ra_cards_d X Y π ↔ Ra_cards_d U V τ)) := by
  have dx := fin.inject.1.input_mem_of_pairMember dd
  have lev : Ra_level_d A X := ⟨β,ob,lx⟩
  have map := fin.delta_l Z lev (ja_value_trans_l K ly) ⟨d,dx⟩
  obtain_dep ⟨good,U,V,J,J',j,j₀,L,τ,col,im,diag,left,cu,new,right,cv,motion,sq,lift,comm⟩ :=
    raw.shift_l Z hw ob lx base map dd sub inj push out oa ly dy target wf
  obtain_dep ⟨_,P,_,_,oldLev,_,oldFin⟩ := left.passive_l Z hw ob lx col.transitive cu ⟨d,dx⟩
  obtain_dep ⟨_,Q,_,_,newLev,_,newFin⟩ := right.passive_l Z hw oa ly im.transitive cv ⟨δ,dy⟩
  have pass := lift.trace_square_l Z lev (ja_value_closed_l K ob lx) fin oldFin cu newFin comm
  exact ⟨good,U,P,V,Q,J,J',j,j₀,L,τ,motion,diag,new,
    ⟨col,im,oldLev,newLev,oldFin,newFin,cu,cv,sq,lift,pass,comm⟩,
    fun acc => ra_card_square_l Z hw ob lx oa ly acc col.transitive im.transitive map fin
      left cu right cv lift comm⟩

end YesMetaZFC.SetTheory.LargeCardinal

import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportEmbedding

/-! # 共尾像中谓词截面的逐点判据

可截取谓词本身不一定是源的元素。先找到包含待测集合的传递像界，
只用该界上的截面作为常值实参。于是普通有界 Łoś 即可判定谓词截取。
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

private theoremₛ ew_cut_iff_l (cut : Ra_cut_d P T D) (sub : M.MemberSubset x T) :
    Ra_cut_d P x y ↔ Ra_cut_d D x y := by
  simp only [ra_cut_iff_l]
  exact forall_congr' fun z => iff_congr Iff.rfl (and_congr_right fun zx =>
    ⟨cut.2 z (sub z zx),fun h => (cut.1 z h).2⟩)

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (dx : M.mem d X) (base : Ew_source_d k ω d ζ X F)
include hw ob lx dx base
variable (raw : Ew_raw_d ω d ζ X F G R) (col : Wc_map_d G R Y J)
include raw col
variable (diag : Ew_diag_d d ζ J j) (fin : Ra_fin_map_d k X P Y Q j)
    (co : Ra_cofinal_d Y j) (cl : Ra_closed_d P X)
include diag fin co cl

theoremₛ Ew_raw_d.cut_test_l (px : Rd_entry_d p x J) (qy : Rd_entry_d q y J) :
    Ew_big_d ω d ζ F (fun e => ∀ u v, Ew_value_d d ζ p e u → Ew_value_d d ζ q e v →
      (Ra_cut_d Q x y ↔ Ra_cut_d P u v)) := by
  have xy := (col.function.bound_l px).2
  obtain_dep ⟨T,U,tu,_,tr,all⟩ := fin.cover_l Z ⟨β,ob,lx⟩ co [x] (by simpa using xy) ⟨x,xy⟩
  obtain_dep ⟨D,cut⟩ := ra_cut_exists_l k P T
  obtain_dep ⟨E,_,de⟩ := fin.inject.1.2.2 D (cl.2 T (fin.inject.1.input_mem_of_pairMember tu) D cut)
  obtain_dep ⟨r,ru,rt⟩ := diag tu
  obtain_dep ⟨s,se,sd⟩ := diag de
  have sub := tr x (all x (by simp))
  let ps : Fin 4 → M.Domain := Fin.cases p (Fin.cases q (Fin.cases r (fun _ => s)))
  let η (x y U E : M.Domain) : Env M 4 := ⟨Fin.cases x (Fin.cases y (Fin.cases U (fun _ => E))),fun _ => X⟩
  have val : ∀ i, Rd_entry_d (ps i) ((η x y U E).bound i) J :=
    Fin.cases px (Fin.cases qy (Fin.cases ru (fun _ => se)))
  have small := raw.agree_l Z hw ob lx dx base col val
    (φ := Formula.subset .newest (.bound 2)) (.atom ..) (by simp -implicitDefEqProofs)
  have check := raw.agree_l Z hw ob lx dx base col val
    (φ := ra_cut_m (.bound 3) .newest (.bound 1)) (ra_cut_delta_l ..) (by simp -implicitDefEqProofs)
  refine (Ew_big_d.and_l Z base hw small check).mono_l fun e fe both u v pu qv => ?_
  have env : Ew_env_d d ζ ps e (η u v T D) :=
    Fin.cases pu (Fin.cases qv (Fin.cases (rt e fe) (fun _ => sd e fe)))
  have law := both.1 _ env
  have test := both.2 _ env
  simp only [Formula.satisfies_subset_iff] at law
  simp only [ra_cut_sat_l] at test
  have low : M.MemberSubset u T := law.mp sub
  exact (ew_cut_iff_l (fin.cut tu de cut) sub).trans (test.trans (ew_cut_iff_l cut low).symm)

end YesMetaZFC.SetTheory.LargeCardinal

import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftRelation
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportCollapse
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportLos

/-! # 零次移位在传递坍塌上的有界初等性

同一坍塌值的任意两个原始名字移位后仍然等价。
分别对公式和否定式应用正向移位，由有界 Łoś 得到双向真值。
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

set_predicate Ew_pair_d / ew_pair_m (J L J' x y) in M :=
  ⟪∃ p q, rd_entry0_sat_l(p,x,J) ∧ rd_entry0_sat_l(p,q,L) ∧ rd_entry0_sat_l(q,y,J')⟫

def Ew_square_d (J L J' τ : M.Domain) : Prop :=
  ∀ x y, Rd_entry_d x y τ ↔ Ew_pair_d J L J' x y

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (base : Ew_source_d k ω d ζ X F) (map : Ra_delta_map_d k X Y π)
    (dd : Rd_entry_d d d' π) (sub : M.MemberSubset δ d') (inj : Co_inj0_d ζ ζ' s)
    (push : Ew_push_d ω ζ ζ' F F' π s)
include hw ob lx base map dd sub inj push
variable (raw : Ew_raw_d ω d ζ X F G R) (out : Ew_raw_d ω δ ζ' Y F' G' R')
include raw out
variable (oa : M.IsOrdinal α) (ly : InnerModel.Ja_value_d B α Y) (dy : M.mem δ Y)
    (target : Ew_source_d k ω δ ζ' Y F') (motion : Ew_motion_d ζ ζ' δ π s G G' L)
    (col : Wc_map_d G R U J) (image : Wc_map_d G' R' V J')
include oa ly dy target motion col image

theoremₛ Ew_motion_d.formula_l {l} {φ : Formula 1 l} (hd : φ.IsDelta0) (hc : φ.FreeClosed)
    (ρ η : Env M l) (par : ∀ i, Ew_pair_d J L J' (ρ.bound i) (η.bound i)) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
  obtain_dep ⟨ps,rep⟩ := Classical.axiomOfChoice par
  obtain_dep ⟨qs,val⟩ := Classical.axiomOfChoice rep
  have left i := (val i).1
  have right i := (val i).2.2
  have nodes i := (raw.node _).mp (col.function.bound_l (left i)).1
  have next i := (out.node _).mp (image.function.bound_l (right i)).1
  have move i := motion.2 (val i).2.1
  have dx := map.inject.1.input_mem_of_pairMember dd
  exact (raw.los_l Z hw ob lx dx base col (ps := ps) (η := ρ) left hd hc).trans
    ((ew_shift_iff_l Z hw ob lx base map dd sub inj push target nodes next move hd hc).trans
      (out.los_l Z hw oa ly dy target image (ps := qs) (η := η) right hd hc).symm)

theoremₛ Ew_motion_d.collapse_l :
    ∃ τ, Ra_delta_map_d k U V τ ∧ Ew_square_d J L J' τ := by
  have dx := map.inject.1.input_mem_of_pairMember dd
  obtainₛ τ,fn,read := ⟪x ∈ U ↦ y ∈ V | Ew_pair_d(J,L,J',x,y)⟫ using I
  case total =>
    intro x xu
    obtain_dep ⟨p,pg,px⟩ := col.onto x xu
    obtain_dep ⟨q,qg,pq⟩ := motion.1.2.1 p pg
    obtain_dep ⟨y,_,qy⟩ := image.function.2.1 q qg
    exact ⟨y,p,q,px,pq,qy⟩
  case bound =>
    rintro _ _ _ ⟨_,_,_,_,qy⟩
    exact (image.function.bound_l qy).2
  case unique =>
    rintro x _ y z ⟨p,q,px,pq,qy⟩ ⟨p',q',px',pq',qz⟩
    have eq := raw.kernel_l Z hw ob lx dx base col px px'
    have node {u v} (uv : Rd_entry_d u v J) := (raw.node u).mp (col.function.bound_l uv).1
    have dest {u v} (uv : Rd_entry_d u v J') := (out.node u).mp (image.function.bound_l uv).1
    exact (out.equal_l Z hw oa ly dy target image qy qz).mpr
      (eq.shift_l Z hw ob lx base map dd sub inj push (node px) (node px') (dest qy) (dest qz)
        (motion.2 pq) (motion.2 pq'))
  have law : Ew_square_d J L J' τ := fun x y =>
    (read x y).trans (and_iff_right_of_imp fun ⟨_,_,px,_⟩ => (col.function.bound_l px).2)
  have elem {l} {φ : Formula 1 l} (hd : φ.IsDelta0) (hc : φ.FreeClosed) (ρ η : Env M l)
      (val : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) τ) :=
    motion.formula_l Z hw ob lx base map dd sub inj push raw out oa ly dy target col image
      hd hc ρ η (fun i => (law _ _).mp (val i))
  refine ⟨τ,⟨⟨fn,?_⟩,@elem⟩,law⟩
  intro x y z xz yz
  let ρ (x y : M.Domain) : Env M 2 := ⟨Fin.cases x (fun _ => y),fun _ => x⟩
  have eq := elem (φ := Formula.extensionalEq .newest (.bound 1)) (.atom ..)
    (by simp -implicitDefEqProofs) (ρ x y) (ρ z z) (Fin.cases xz (fun _ => yz))
  simp only [Formula.satisfies_extensionalEq_iff_eq Z.1] at eq
  exact eq.mpr rfl

end YesMetaZFC.SetTheory.LargeCardinal

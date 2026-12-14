import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderQuantifier

/-! # 扩张坍塌的有界 Łoś 定理
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {θ ω κ X U δ Y V j A G T F : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Dj_real_d
variable (s : Dj_real_d k κ X θ δ Y j A G T F)
  {n : Nat} {φ ψ : Formula 1 n}
include s

variable (choice : Dj_choice_d κ X G)
include choice

theoremₛ forall_l (t : Term n) (ct : t.freeSupport = []) {χ}
    (d : χ.IsDelta0) (c : χ.FreeClosed) (child : Dj_los_d δ j G F χ) :
    Dj_los_d δ j G F (Formula.forallMem t χ) := by
  classical
  refine (s.exists_l Z choice t ct (.neg d) c child.neg_l).neg_l.congr_l ?_
  intro ρ
  simp only [Formula.satisfies_forallMem_iff, Formula.satisfies_neg_iff, Formula.satisfies_existsMem_iff,
    not_exists, not_and, Classical.not_not]

theoremₛ subset_l (u v : Term n) (cu : u.freeSupport = []) (cv : v.freeSupport = []) :
    Dj_los_d δ j G F (Formula.subset u v) := by
  have free := (Definitional.Term.freeSupport_weaken v).trans cv
  refine (s.forall_l Z choice u cu (.mem .newest v.weaken) ⟨rfl, free⟩
    (s.mem_l Z .newest v.weaken rfl free)).congr_l ?_
  intro ρ
  simp only [Formula.satisfies_subset_iff, Formula.satisfies_forallMem_iff, Formula.satisfies_mem_iff,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken]

theoremₛ los_l (d : φ.IsDelta0) (c : φ.FreeClosed) : Dj_los_d δ j G F φ := by
  induction d with
  | falsum =>
    intro ξ xd _ _ _ _
    exact (s.principal_l Z (s.sub _ xd)).mono_l fun _ _ _ _ => by simp only [Formula.satisfies_falsum_iff]
  | truth =>
    intro ξ xd _ _ _ _
    exact (s.principal_l Z (s.sub _ xd)).mono_l fun _ _ _ _ => by simp only [Formula.satisfies_truth_iff]
  | mem u v => exact s.mem_l Z u v c.1 c.2
  | atom r _ args =>
    cases r with
    | extensionalEq =>
      refine (s.equality_l Z (args 0) (args 1) (c 0) (c 1)).congr_l ?_
      intro ρ
      rw [Formula.satisfies_atom_extensionalEq_iff, Formula.satisfies_extensionalEq_iff]
    | subset =>
      refine (s.subset_l Z choice (args 0) (args 1) (c 0) (c 1)).congr_l ?_
      intro ρ
      rw [Formula.satisfies_atom_subset_iff, Formula.satisfies_subset_iff]
  | neg _ ih => exact (ih c).neg_l
  | conj _ _ p q => exact s.and_l Z (p c.1) (q c.2)
  | disj _ _ p q => exact s.bool_l Z Or (p c.1) (q c.2) fun _ => Formula.satisfies_disj_iff ..
  | imp _ _ p q => exact s.bool_l Z (fun P Q => P → Q) (p c.1) (q c.2) fun _ => Formula.satisfies_imp_iff ..
  | iff _ _ p q => exact s.bool_l Z Iff (p c.1) (q c.2) fun _ => Formula.satisfies_iff_iff ..
  | forallMem t d ih =>
    obtain ⟨ht, hc⟩ := (Formula.forallMem_freeClosed ..).mp c
    exact s.forall_l Z choice t ht d hc (ih hc)
  | existsMem t d ih =>
    obtain ⟨ht, hc⟩ := (Formula.existsMem_freeClosed ..).mp c
    exact s.exists_l Z choice t ht d hc (ih hc)

end Dj_real_d

end YesMetaZFC.SetTheory.InnerModel

import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftTruth
import YesMetaZFC.SetTheory.Collapse.RelationSequence

/-! # 原始关系之间的零次移位图

先在全部原始名字上构造一张函数图。目标良基即可推出源良基，
不需要先坍塌任一侧，也不要求目标只是源的逐点像。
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
variable {r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

def Ew_motion_d (ζ ζ' δ π s G G' L : M.Domain) : Prop :=
  Fn0_d G G' L ∧ ∀ ⦃p q⦄, Rd_entry_d p q L → Ew_move_d ζ ζ' δ π s p q

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (base : Ew_source_d k ω d ζ X F) (map : Ra_delta_map_d k X Y π)
    (dd : Rd_entry_d d d' π) (sub : M.MemberSubset δ d') (inj : Co_inj0_d ζ ζ' s)
    (push : Ew_push_d ω ζ ζ' F F' π s)
include hw ob lx base map dd sub inj push
variable (raw : Ew_raw_d ω d ζ X F G R) (out : Ew_raw_d ω δ ζ' Y F' G' R')
include raw out

omit base push in
theoremₛ Ew_raw_d.motion_l (dst : Eg_source_d ω δ Y) :
    ∃ L, Ew_motion_d ζ ζ' δ π s G G' L := by
  have src := ja_generated_source_l Z hw ob lx (map.inject.1.input_mem_of_pairMember dd)
  obtainₛ L,fl,read := ⟪p ∈ G ↦ q ∈ G' | q ∈ G' ∧ Ew_move_d(ζ,ζ',δ,π,s,p,q)⟫ using I
  case total =>
    intro p pg
    obtain_dep ⟨q,nq,m⟩ := ((raw.node p).mp pg).move_l Z hw src dst map dd sub inj
    exact ⟨q,(out.node q).mpr nq,m⟩
  case unique =>
    rintro p pg q r ⟨qg,m⟩ ⟨rg,n⟩
    exact m.unique_l k map inj.1 ((raw.node p).mp pg) n ((out.node q).mp qg) ((out.node r).mp rg)
  exact ⟨L,fn0_of_function_l k fl,fun p q pq => ((read p q).mp pq).2.2⟩

theoremₛ Ew_motion_d.relation_l (motion : Ew_motion_d ζ ζ' δ π s G G' L)
    (pq : Rd_entry_d p q R) (pp : Rd_entry_d p p' L) (qq : Rd_entry_d q q' L) :
    Rd_entry_d p' q' R' := by
  obtain ⟨pg,qg,cmp⟩ := (raw.edge p q).mp pq
  have up := (motion.1.bound_l pp).2
  have uq := (motion.1.bound_l qq).2
  exact (out.edge p' q').mpr ⟨up,uq,(fillₛ cmp.shift_l via
    [(raw.node _).mp pg, (raw.node _).mp qg, (out.node _).mp up, (out.node _).mp uq, motion.2 pp, motion.2 qq])⟩

theoremₛ Ew_raw_d.shift_wf_l (dst : Eg_source_d ω δ Y) (wf : Wf_rel_d G' R') :
    Wf_rel_d G R := by
  obtain_dep ⟨L,motion⟩ := raw.motion_l Z hw ob lx map dd sub inj out dst
  balance [wf_of_map_l, motion.1, motion.relation_l]

theoremₛ Ew_motion_d.edge_iff_l (target : Ew_source_d k ω δ ζ' Y F')
    (motion : Ew_motion_d ζ ζ' δ π s G G' L) (pp : Rd_entry_d p p' L) (qq : Rd_entry_d q q' L) :
    Rd_entry_d p q R ↔ Rd_entry_d p' q' R' := by
  obtain ⟨pg,ph⟩ := motion.1.bound_l pp
  obtain ⟨qg,qh⟩ := motion.1.bound_l qq
  let ps : Fin 2 → M.Domain := Fin.cases p (fun _ => q)
  let qs : Fin 2 → M.Domain := Fin.cases p' (fun _ => q')
  let φ : Formula 1 2 := .mem .newest (.bound 1)
  have read (ρ : Env M 2) : Formula.satisfies ρ φ ↔ M.mem (ρ.bound 0) (ρ.bound 1) := Iff.rfl
  have h := ew_shift_iff_l Z hw ob lx base map dd sub inj push target (ps := ps) (qs := qs)
    (Fin.cases ((raw.node p).mp pg) (fun _ => (raw.node q).mp qg))
    (Fin.cases ((out.node p').mp ph) (fun _ => (out.node q').mp qh))
    (Fin.cases (motion.2 pp) (fun _ => motion.2 qq)) (φ := φ) (.mem ..)
    (by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed])
  rw [raw.edge,out.edge, and_iff_right pg,and_iff_right qg,and_iff_right ph,and_iff_right qh]
  exact (ew_cmp_truth_l (o := false) read).trans (h.trans (ew_cmp_truth_l (o := false) read).symm)

end YesMetaZFC.SetTheory.LargeCardinal

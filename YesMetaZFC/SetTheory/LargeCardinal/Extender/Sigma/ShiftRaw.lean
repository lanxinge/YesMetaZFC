import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ShiftTruth

/-! # 移位在原始码上的良基反射和原子保真
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d d' g P P' x y δ A V h H F F' q p : M.Domain}
variable {v m B L s G N V' H' π L' G' p' q' K : M.Domain}

private def ej_atom_d (o : Bool) (v : Fin 2 → M.Domain) : Prop :=
  if o then v 0 = v 1 else M.mem (v 0) (v 1)

private theoremₛ ej_cmp_l (o : Bool) :
    Ew_cmp_d o ω d L F p q ↔
      Eu_true_d ω d L F (Fin.cases p (fun _ => q) : Fin 2 → M.Domain) (ej_atom_d o) := by
  refine (ew_cmp_iff_l o).trans ⟨fun h => h.mono_l fun _ _ ok v vals => ok _ _ (vals 0) (vals 1),?_⟩
  refine fun h => Ew_big_d.mono_l h fun _ _ ok x y px qy => ?_
  let v : Fin 2 → M.Domain := Fin.cases x fun _ => y
  exact ok v (Fin.cases px (fun _ => qy))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {g h : Ru_kind M}
variable (shift : Ej_map_d k ω c X A R d H P e Y B S δ H' P' d' π g h)
include Z shift

private theoremₛ Ej_map_d.atom_l (o : Bool) :
    Rj_def_d shift.src.model shift.dst.model π g h (ej_atom_d o) (ej_atom_d o) := by
  cases o
  · exact shift.lang.delta_l Z _ _ (set! (x y) ⟪x ∈ y⟫) (.mem ..) (by closedₛ) (fun _ => Iff.rfl)
  exact shift.lang.delta_l Z _ _ (set! (x y) ⟪x = y⟫) (.atom ..) (by closedₛ)
    (fun _ => Formula.satisfies_extensionalEq_iff_eq Z.1 ..)

variable (base : Ew_source_d k ω d L H F) (inj : Co_inj0_d L L' s)
    (push : Ew_push_d ω L L' F F' π s)
include base inj push
variable (raw : Ew_raw_d ω d L P X F G V) (out : Ew_raw_d ω δ L' P' Y F' G' V')
include raw out
variable (motion : Ej_motion_d shift L L' s G G' N)
include motion

/-- 原始码上直接传递隶属边。这里不需要目标测度的有限相容性。 -/
theoremₛ Ej_motion_d.relation_l (pq : Rd_entry_d p q V) (pp : Rd_entry_d p p' N)
    (qq : Rd_entry_d q q' N) : Rd_entry_d p' q' V' := by
  haveₛ⟨pg,qg,cmp⟩ := (raw.edge p q).mp pq
  have ph := (motion.1.bound_l pp).2
  have qh := (motion.1.bound_l qq).2
  let ps : Fin 2 → M.Domain := Fin.cases p fun _ => q
  let qs : Fin 2 → M.Domain := Fin.cases p' fun _ => q'
  refine (out.edge p' q').mpr ⟨ph,qh,(ej_cmp_l false).mpr ?_⟩
  exact shift.forward_l Z base inj push (ps := ps) (qs := qs)
    (Fin.cases ((raw.node _).mp pg) (fun _ => (raw.node _).mp qg))
    (Fin.cases ((out.node _).mp ph) (fun _ => (out.node _).mp qh))
    (Fin.cases (motion.2 pp) (fun _ => motion.2 qq)) (shift.atom_l Z false) ((ej_cmp_l false).mp cmp)

omit motion in
/-- 由目标未坍塌关系的良基性反射源关系良基。 -/
theoremₛ Ej_map_d.well_founded_l (wf : Wf_rel_d G' V') : Wf_rel_d G V := by
  haveₛ⟨N,m⟩ := shift.motion_l Z inj raw out
  exact wf_of_map_l Z wf m.1 fun _ _ _ _ => m.relation_l Z shift base inj push raw out

theoremₛ Ej_motion_d.compare_l (target : Ew_source_d k ω δ L' H' F')
    (pp : Rd_entry_d p p' N) (qq : Rd_entry_d q q' N) (o : Bool) :
    Ew_cmp_d o ω d L F p q ↔ Ew_cmp_d o ω δ L' F' p' q' := by
  obtain ⟨pg,ph⟩ := motion.1.bound_l pp
  obtain ⟨qg,qh⟩ := motion.1.bound_l qq
  let ps : Fin 2 → M.Domain := Fin.cases p fun _ => q
  let qs : Fin 2 → M.Domain := Fin.cases p' fun _ => q'
  rw [ej_cmp_l,ej_cmp_l]
  exact shift.truth_l Z base inj push (ps := ps) (qs := qs)
    (Fin.cases ((raw.node _).mp pg) (fun _ => (raw.node _).mp qg))
    (Fin.cases ((out.node _).mp ph) (fun _ => (out.node _).mp qh))
    (Fin.cases (motion.2 pp) (fun _ => motion.2 qq)) (shift.atom_l Z o) target

end YesMetaZFC.SetTheory.LargeCardinal

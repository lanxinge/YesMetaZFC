import YesMetaZFC.Model.SetTheory.EM.ShiftAlgebra

/-! # 有限支撑层的有界公式与可编码关系
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Ideal
universe u
variable {M : Structure.{u}} {ω κ X H S C D i j a b f g p q x y u v R T : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 迭代临界点列在 E 上按真实序数编号，故每次移位在载体上也把 i 送到 j。 -/
structure Fs_layer_d (l : M.Models KP) (ω κ X H S : M.Domain) : Prop
    extends Fs_system_d l ω κ X H S where
  trans : M.TransitiveSet X
  pair : ∀ ⦃x y z⦄, M.mem x X → M.mem y X → KPair_d M z x y → M.mem z X
  index : M.mem κ X
  delta : ∀ ⦃i j f g⦄, Ot_shift_d (kp_pair_l l) κ i j f → Rd_entry_d f g H →
    ∀ ⦃φ : Formula 1 3⦄, φ.IsDelta0 → φ.FreeClosed → ∀ ρ σ : Env M 3,
    (∀ h, Rd_entry_d (ρ.bound h) (σ.bound h) g) → (Formula.satisfies ρ φ ↔ Formula.satisfies σ φ)
  seeds : ∃ E, Oc_club_d κ E ∧ ∀ ⦃i j f g⦄, Ot_shift_d (kp_pair_l l) κ i j f →
    Rd_entry_d f g H → ∀ ⦃x y⦄, M.mem x E → M.mem y E → Rd_entry_d x y f → Rd_entry_d x y g

theoremₛ Fs_system_d.fixed_l (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ)
    (s : Fs_system_d k ω κ X H S) (xx : M.mem x X) :
    ∃ D, Oc_shift_d I κ D ∧ ∀ ⦃a b f g⦄, M.mem a D → Ot_shift_d I κ a b f →
      Rd_entry_d f g H → Rd_entry_d x x g := by
  obtain_dep ⟨p, xp⟩ := s.total x xx
  obtain ⟨_, fin, sub⟩ := s.finite xp
  obtain_dep ⟨d, dk, top⟩ : ∃ d, M.mem d κ ∧ ∀ i, M.mem i p → M.mem i d ∨ i = d := by
    by_cases ne : ∃ i, M.mem i p
    · obtain_dep ⟨d, dp, top⟩ := ZF.finite_max_l I Z hw lim.1 fin sub ne
      exact ⟨d, sub d dp, top⟩
    · obtain_dep ⟨d, dk⟩ := lim.2.1
      exact ⟨d,dk,fun i ip => (ne ⟨i,ip⟩).elim⟩
  obtain_dep ⟨D,c,read⟩ := oc_tail_club_l k lim dk
  refine ⟨D,⟨c,?_⟩,?_⟩
  · intro a ad b _ f h i j ij
    have fn := h.map_l I
    exact (read i).trans ((and_congr
      (iff_of_true (fn.input_mem_of_pairMember ij) (fn.output_mem_of_pairMember ij))
      (h.order_l I (h.fix_l I ((read a).mp ad).2) ij)).trans (read j).symm)
  · intro a b f g ad h fg
    obtain ⟨ak,da⟩ := (read a).mp ad
    exact (s.action h fg).fixed xp fun i ip => h.fix_l I
      ((top i ip).elim ((lim.1.mem ak).transitive d da i) (fun e => e.symm ▸ da))

namespace Fs_layer_d
variable (s : Fs_layer_d k ω κ X H S)
include s

theoremₛ bounded_l (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ) {d} (dx : M.mem d X)
    {φ : Formula 1 3} (dp : φ.IsDelta0) (cp : φ.FreeClosed)
    (P : M.Domain → M.Domain → M.Domain → Prop)
    (read : ∀ ρ : Env M 3, Formula.satisfies ρ φ ↔ P (ρ.bound 2) (ρ.bound 1) (ρ.bound 0)) :
    Rj_rel_d X (Fs_good_d k κ H) (P d) := by
  obtain_dep ⟨C,c,fix⟩ := s.toFs_system_d.fixed_l Z hw lim dx
  let ψ : BinarySchema 1 := ⟨closedₛ[cp] φ⟩
  let ρ : Env M 1 := ⟨fun _ => d,fun _ => d⟩
  have sat x y : ψ.denote ρ x y ↔ P d x y := by
    simp only [ψ, schema_eval]
    exact read ((ρ.push x).push y)
  obtain_dep ⟨R,_,spec⟩ := ZF.exists_setRelationOn_of_denote Z I ψ ρ X
  have row x y : Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ P d x y :=
    (spec x y).trans (and_congr Iff.rfl (and_congr Iff.rfl (sat x y)))
  apply s.toFs_system_d.form_l Z c row
  intro i j f g x y u v ic _ sh fg xu yv
  let η (a b : M.Domain) : Env M 3 := ⟨Fin.cases b (Fin.cases a (fun _ => d)), fun _ => d⟩
  exact (read (η x y)).symm.trans ((s.delta sh fg dp cp (η x y) (η u v)
    (Fin.cases yv (Fin.cases xu (fun _ => fix ic sh fg)))).trans (read (η u v)))

end Fs_layer_d

variable (A : M.Models ZFC)
local_alias "z" => ZFC.models_zf_l A
local_alias "l" => ZF.modelsKP z
local_alias "J" => kp_pair_l l

theoremₛ Fs_layer_d.algebra_l (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (reg : M.IsRegularCardinal J κ) (s : Fs_layer_d l ω κ X H S) :
    Rj_algebra_d κ X (Fs_good_d l κ H) := by
  have t := s.toFs_system_d
  exact ⟨s.trans, s.pair, s.index, reg.isLimitOrdinal.2.1,
    fun _ dx _ dp cp P read => s.bounded_l z hw reg.isLimitOrdinal dx dp cp P read,
    fun _ _ r q => t.comp_l A hw wk reg r q, fun _ _ r q => t.inter_l A hw wk reg r q,
    fun _ r => t.neg_l z r, fun _ r => t.flip_l z r⟩

end YesMetaZFC.SetTheory.Internal

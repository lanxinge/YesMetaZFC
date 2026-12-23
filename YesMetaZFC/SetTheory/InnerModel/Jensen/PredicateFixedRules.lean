import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedConjunction

/-! # 指定参数和低级常量的读法
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R x h q p v w η B K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (hs : Spred_d I c X B R) (tr : M.TransitiveSet X)
    (nat : M.MemberSubset ω X)
include Z hw hs tr nat

theoremₛ rz_delta_l {l : Nat} {Φ : (Fin l → M.Domain) → Prop}
    (φ : Formula 1 l) (hd : φ.IsDelta0) (hc : φ.FreeClosed)
    (read : ∀ η : Env M l, Formula.satisfies η φ ↔ Φ η.bound) :
    Rz_form_d hs ω p Φ :=
  (rp_delta_l Z hs tr φ hd hc read).fixed_l Z hw nat

theoremₛ rz_self_l (p : M.Domain) :
    Rz_form_d hs ω p (l := 1) (fun v => v 0 = p) := by
  haveₛ⟨o,empty,ow⟩ := hw.1.1
  have eq : Rp_form_d hs (l := 3) (fun v => v 2 = v 1) :=
    rp_delta_l Z hs tr (set! (_ p x) ⟪x = p⟫) (.atom ..) (by closedₛ)
      (fun _ => Formula.satisfies_extensionalEq_iff_eq Z.1 ..)
  exact ⟨o,nat _ ow,ZF.finite_empty_l _ Z hw empty,fun _ h => (empty _ h).elim,_,eq,fun _ _ => Iff.rfl⟩

theoremₛ rz_omega_l (p : M.Domain) :
    Rz_form_d hs ω p (l := 1) (fun v => v 0 = ω) :=
  rz_delta_l Z hw hs tr nat (set! (w) ⟪⌜omega0_m⌝ₚ(w)⟫) (omega0_delta_l ..)
    (by closedₛ) (fun _ => (omega0_sat_l Z.1 ..).trans (omega0_iff_l K hw))

/-- h 是指定参数包的第二项，可以直接从该包认回。 -/
theoremₛ rz_tail_l (px : M.mem p X) (key : KPair_d M p q h) :
    Rz_form_d hs ω p (l := 1) (fun v => v 0 = h) := by
  haveₛ⟨o,empty,ow⟩ := hw.1.1
  have part : Rp_form_d hs (l := 4) (fun v => KPair_d M (v 2) (v 0) (v 3)) :=
    rp_delta_l Z hs tr (set! (q _ p h) ⟪⌜kpair0_m⌝ₚ(p,q,h)⟫)
      (kpair0_delta_l ..) (by closedₛ) (fun _ => kpair0_sat_l Z.1 ..)
  refine ⟨o,nat _ ow,ZF.finite_empty_l _ Z hw empty,fun _ h => (empty _ h).elim,
    _,(rp_closed_l hs).ex part,fun v _ => ?_⟩
  change v 0 = h ↔ ∃ x, M.mem x X ∧ KPair_d M p x (v 0)
  exact ⟨fun eq => ⟨q,(key.mem_l M tr px).1,eq.symm ▸ key⟩,fun ⟨_,_,tag⟩ => (I.injective tag key).2⟩

end YesMetaZFC.SetTheory.InnerModel

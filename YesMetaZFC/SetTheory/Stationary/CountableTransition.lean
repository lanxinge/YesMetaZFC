import YesMetaZFC.SetTheory.Stationary.CountableTowerFactor

/-! # 同一泛型下低塔之间的实际初等转移 -/

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
variable {Q₀ Q₁ Q₂ P R₀ R₁ R₂ S : M.Domain} {G : M.Domain → Prop}
  (order₀ : ∀ a b, Entry_d M a b R₀ ↔ M.mem a Q₀ ∧ M.mem b Q₀ ∧ Ft_le_d (M := M) a b)
  (low₀ : Generic_d M Q₀ R₀ Q₀ (fun a => M.mem a Q₀ ∧ G a))
  (order₁ : ∀ a b, Entry_d M a b R₁ ↔ M.mem a Q₁ ∧ M.mem b Q₁ ∧ Ft_le_d (M := M) a b)
  (low₁ : Generic_d M Q₁ R₁ Q₁ (fun a => M.mem a Q₁ ∧ G a))
  (order₂ : ∀ a b, Entry_d M a b R₂ ↔ M.mem a Q₂ ∧ M.mem b Q₂ ∧ Ft_le_d (M := M) a b)
  (low₂ : Generic_d M Q₂ R₂ Q₂ (fun a => M.mem a Q₂ ∧ G a))
  (upper : ∀ a b, Entry_d M a b S ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (high : Generic_d M P S P G)

noncomputable def ct_transition_rep_l (sub : M.MemberSubset Q₀ Q₁)
    (r : Ft_rep_m I (fun a => M.mem a Q₀ ∧ G a)) : Ft_rep_m I (fun a => M.mem a Q₁ ∧ G a) :=
  ⟨r.condition,r.support,r.union,r.graph,r.function,r.domain,⟨sub _ r.generic.1,r.generic.2⟩⟩

/-- 两座低塔的转移保持原条件、支撑和函数图。 -/
noncomputable def ct_transition_l (sub : M.MemberSubset Q₀ Q₁) :
    Ft_raw_m hZF order₀ low₀ → Ft_raw_m hZF order₁ low₁ :=
  Quotient.lift (fun r => ft_class_l hZF order₁ low₁ (ct_transition_rep_l hZF sub r)) (by
    intro r s h
    change Ft_eq_d I r s at h
    obtain_dep ⟨a,ha,ar,as,eq⟩ := h
    exact (ft_class_eq_l hZF order₁ low₁ ..).mpr ⟨a,⟨sub a ha.1,ha.2⟩,ar,as,eq⟩)

theorem ct_transition_class_l (sub : M.MemberSubset Q₀ Q₁)
    (r : Ft_rep_m I (fun a => M.mem a Q₀ ∧ G a)) :
    ct_transition_l hZF order₀ low₀ order₁ low₁ sub (ft_class_l hZF order₀ low₀ r) =
      ft_class_l hZF order₁ low₁ (ct_transition_rep_l hZF sub r) := rfl

theorem ct_transition_id_l (q : Ft_raw_m hZF order₀ low₀) :
    ct_transition_l hZF order₀ low₀ order₀ low₀ (fun _ h => h) q = q := by
  induction q using Quotient.inductionOn with
  | h r => cases r; rfl

theorem ct_transition_comp_l (sub₀ : M.MemberSubset Q₀ Q₁) (sub₁ : M.MemberSubset Q₁ Q₂)
    (q : Ft_raw_m hZF order₀ low₀) :
    ct_transition_l hZF order₁ low₁ order₂ low₂ sub₁
      (ct_transition_l hZF order₀ low₀ order₁ low₁ sub₀ q) =
      ct_transition_l hZF order₀ low₀ order₂ low₂ (fun x hx => sub₁ x (sub₀ x hx)) q := by
  induction q using Quotient.inductionOn with
  | h r => rfl

theorem ct_transition_comm_l (sub : M.MemberSubset Q₀ Q₁) (q : Ft_raw_m hZF order₀ low₀) :
    ct_factor_l hZF order₁ low₁ upper high (ct_transition_l hZF order₀ low₀ order₁ low₁ sub q) =
      ct_factor_l hZF order₀ low₀ upper high q := by
  induction q using Quotient.inductionOn with
  | h r => rfl

variable {ω δ V W : M.Domain} (hω : M.IsOmega ω)
  (rank₀ : V_d (kp_pair_l (ZF.modelsKP hZF)) δ V)
  (carrier₀ : Ct_carrier_d (kp_pair_l (ZF.modelsKP hZF)) ω V Q₀)
  (full : Ft_carrier_d (kp_pair_l (ZF.modelsKP hZF)) ω W P)

include hω rank₀ carrier₀ full upper high in
theorem ct_transition_injective_l (sub : M.MemberSubset Q₀ Q₁) :
    Function.Injective (ct_transition_l hZF order₀ low₀ order₁ low₁ sub) := by
  intro q p eq
  apply ct_factor_injective_l hZF order₀ low₀ upper high hω rank₀ carrier₀ full
  rw [← ct_transition_comm_l hZF order₀ low₀ order₁ low₁ upper high sub q,
    ← ct_transition_comm_l hZF order₀ low₀ order₁ low₁ upper high sub p,eq]

variable {ε U : M.Domain}
  (rank₁ : V_d (kp_pair_l (ZF.modelsKP hZF)) ε U)
  (carrier₁ : Ct_carrier_d (kp_pair_l (ZF.modelsKP hZF)) ω U Q₁)

include hω rank₀ rank₁ carrier₀ carrier₁ full upper high in
theorem ct_transition_member_l (sub : M.MemberSubset Q₀ Q₁) (q p : Ft_raw_m hZF order₀ low₀) :
    ft_member_d hZF order₁ low₁ (ct_transition_l hZF order₀ low₀ order₁ low₁ sub q)
      (ct_transition_l hZF order₀ low₀ order₁ low₁ sub p) ↔ ft_member_d hZF order₀ low₀ q p := by
  rw [← ct_factor_member_l hZF order₁ low₁ upper high hω rank₁ carrier₁ full,
    ct_transition_comm_l hZF order₀ low₀ order₁ low₁ upper high sub q,
    ct_transition_comm_l hZF order₀ low₀ order₁ low₁ upper high sub p]
  exact ct_factor_member_l hZF order₀ low₀ upper high hω rank₀ carrier₀ full q p

end YesMetaZFC.SetTheory.Stationary

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
variable {ω δ ε γ V U W Q₀ Q₁ P R₀ R₁ S : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω)
  (rank₀ : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ V)
  (rank₁ : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ε U)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) γ W)
  (carrier₀ : Ct_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V Q₀)
  (carrier₁ : Ct_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω U Q₁)
  (full : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω W P)
  (order₀ : ∀ a b, Entry_d M a b R₀ ↔ M.mem a Q₀ ∧ M.mem b Q₀ ∧ Ft_le_d (M := M) a b)
  (low₀ : Generic_d M Q₀ R₀ Q₀ (fun a => M.mem a Q₀ ∧ G a))
  (order₁ : ∀ a b, Entry_d M a b R₁ ↔ M.mem a Q₁ ∧ M.mem b Q₁ ∧ Ft_le_d (M := M) a b)
  (low₁ : Generic_d M Q₁ R₁ Q₁ (fun a => M.mem a Q₁ ∧ G a))
  (upper : ∀ a b, Entry_d M a b S ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (high : Generic_d M P S P G)
local_alias "L₀" => ft_structure_l (ZFC.models_zf_l hZFC) order₀ low₀
local_alias "L₁" => ft_structure_l (ZFC.models_zf_l hZFC) order₁ low₁
local_alias "N" => ft_structure_l (ZFC.models_zf_l hZFC) upper high

include hω rank₀ rank₁ rank carrier₀ carrier₁ full upper high

/-- 两个低塔的赋值沿转移后在同一上商中相等，故保全部纯公式。 -/
theorem ct_transition_elementary_l (sub : M.MemberSubset Q₀ Q₁) {n : Nat}
    (φ : Formula 0 n) (closed : φ.FreeClosed) (ρ : Env (L₀) n) (η : Env (L₁) n)
    (values : ∀ i, η.bound i = ct_transition_l Z order₀ low₀ order₁ low₁ sub (ρ.bound i)) :
    Definitional.Semantics.satisfies Semantics.interpretation η φ ↔
      Definitional.Semantics.satisfies Semantics.interpretation ρ φ := by
  let k := ct_factor_l Z order₁ low₁ upper high
  let θ : Env (N) n := ⟨fun i => k (η.bound i),fun i => k (η.free i)⟩
  have map i : θ.bound i = ct_factor_l Z order₀ low₀ upper high (ρ.bound i) := by
    exact (congrArg k (values i)).trans
      (ct_transition_comm_l Z order₀ low₀ order₁ low₁ upper high sub (ρ.bound i))
  exact (ct_factor_elementary_l hZFC hω rank₁ rank carrier₁ full order₁ low₁ upper high
    φ closed η θ (fun _ => rfl)).symm.trans
      (ct_factor_elementary_l hZFC hω rank₀ rank carrier₀ full order₀ low₀ upper high φ closed ρ θ map)

theorem ct_transition_project_elementary_l (sub : M.MemberSubset Q₀ Q₁) {n : Nat}
    (φ : Formula 1 n) (closed : φ.FreeClosed) (ρ : Env (L₀) n) (η : Env (L₁) n)
    (values : ∀ i, η.bound i = ct_transition_l Z order₀ low₀ order₁ low₁ sub (ρ.bound i)) :
    Formula.satisfies η φ ↔ Formula.satisfies ρ φ :=
  (source_core_sat_l φ η).symm.trans
    ((ct_transition_elementary_l hZFC hω rank₀ rank₁ rank carrier₀ carrier₁ full
      order₀ low₀ order₁ low₁ upper high sub (source_core_l φ) (source_core_closed_l φ closed) ρ η values).trans
      (source_core_sat_l φ ρ))

end YesMetaZFC.SetTheory.Stationary

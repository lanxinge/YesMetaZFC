import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverInitialPower

/-! # 首个遗漏关系只能出现在临界点或目标的 K 前驱基数上
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A : M.Domain} {Φ : List Lr_formula}
  (C : M.Models ZFC) (hw : M.IsOmega ω)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable (hd : M.IsHartogsNumber I δ μ) (h : Dj_lift_d k ω μ δ κ τ η B j A Φ)
local_alias "r" => (⟨κ, dj_core_ordinal_l Z κ h.limit.1⟩ : D.Domain)
local_alias "d" => (⟨δ, dj_core_ordinal_l Z δ hd.1⟩ : D.Domain)

def Dj_missing_d (k : M.Models KP) (ω κ Q A : M.Domain) : Prop :=
  ∃ R, Dj_core_d k ω R ∧ (M.MemberSubset R κ ∨ M.MemberSubset R Q) ∧ ¬ M.mem R A

def Dj_prior_d (k : M.Models KP) (ω v A : M.Domain) : Prop :=
  ∀ a, M.mem a v → ∀ Q, M.IsCartesianProduct (kp_pair_l k) Q a a → Dj_agree_d k ω a Q A

namespace Dj_lift_d
variable (no : ¬ Im_measurable_d Z) (wm : M.mem ω μ) (om : M.IsCardinal I μ)
include hw h hd no

theoremₛ prior_l {v} (ov : D.IsOrdinal v) (wv : M.mem ω v.val) (vk : D.MemberSubset v r)
    (gap : ∀ q, D.mem q v → D.IsCardinal J q → ¬ D.IsHartogsNumber J d q) :
    Dj_prior_d k ω v.val A := fun a av =>
  (h.below_power_l C hw hd no ov wv vk gap (a := ⟨a, v.property.transitive_l Z av⟩) av).2

/-- δ 在 K 中没有前驱基数时，它和它的原像 κ 都是 K 的强极限基数。 -/
theoremₛ limit_case_l (wk : M.mem ω κ)
    (gap : ∀ q, D.IsCardinal J q → ¬ D.IsHartogsNumber J d q) :
    D.IsStrongLimitCardinal J d ∧ D.IsStrongLimitCardinal J r ∧ Dj_prior_d k ω κ A := by
  have im := dj_core_inner_l Z ω
  have ok := (KP.kp_ord_image_l l k Subtype.val im.inj im.full (a := r)).mpr h.limit.1
  have card := KP.kp_cardinal_reflect_l l k Subtype.val im.inj im.full (a := d) (hd.isCardinal Z I)
  obtainₛ w, wo := ⟪ωₛ[D]⟫ via W
  have eq := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full wo hw
  have wd : D.mem w d := Eq.mpr (congrArg (fun x => M.mem x δ) eq) (hd.1.transitive κ h.upper ω wk)
  exact ⟨(dj_core_gch_l C hw no).limit_l J W wo card wd gap,
    ZF.strong_limit_of_powers_l J W ok fun _ ak =>
      (h.below_power_l C hw hd no ok wk (fun _ h => h) (fun q _ => gap q) ak).1,
    h.prior_l C hw hd no ok wk (fun _ h => h) (fun q _ => gap q)⟩

include wm om

/-- 若 δ 是 λ 的 K 后继且 λ 在临界点以下，P(λ) 在背景中也不可能装进小壳。 -/
theoremₛ predecessor_l {v} (vk : D.mem v r) (cv : D.IsCardinal J v)
    (next : D.IsHartogsNumber J d v) :
    (μ = v.val ∨ M.mem μ v.val) ∧ Dj_prior_d k ω v.val A ∧
      ∃ x, Dj_core_d k ω x ∧ M.MemberSubset x v.val ∧ ¬ M.mem x A := by
  have im := dj_core_inner_l Z ω
  let m : D.Domain := ⟨μ, dj_core_ordinal_l Z μ om.1⟩
  have cm := KP.kp_cardinal_reflect_l l k Subtype.val im.inj im.full (a := m) om
  have md : D.mem m d := (hd.2 μ om.1).mpr (ZF.exists_inclusionInjection Z I (fun _ p => p))
  have mv : μ = v.val ∨ M.mem μ v.val := by
    rcases KP.ordinal_trichotomy_l l cm.1 cv.1 with eq | lt | gt
    · exact .inl (congrArg Subtype.val eq)
    · exact .inr lt
    · exact (ZF.cardinal_not_le_member_l J W cm gt ((next.2 m cm.1).mp md)).elim
  have wv : M.mem ω v.val := mv.elim (fun e => e ▸ wm)
    (fun mv => ((KP.kp_ord_image_l l k Subtype.val im.inj im.full).mp cv.1).transitive μ mv ω wm)
  refine ⟨mv, h.prior_l C hw hd no cv.1 wv (fun x hx => h.limit.1.transitive v.val vk x.val hx) ?_, ?_⟩
  · intro q qv _ nq
    have vd := (next.2 v cv.1).mpr (ZF.exists_inclusionInjection W J (fun _ p => p))
    exact ZF.cardinal_not_le_member_l J W cv qv ((nq.2 v cv.1).mp vd)
  obtainₛ w, wo := ⟪ωₛ[D]⟫ via W
  have eq := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full wo hw
  have wv' : D.mem w v := Eq.mpr (congrArg (fun x => M.mem x v.val) eq) wv
  have inf : D.IsInfiniteCardinal J w v := ⟨cv, ZF.exists_inclusionInjection W J (cv.1.transitive w wv')⟩
  obtainₛ P, pow := ⟪𝒫(v)⟫ via W
  obtain_dep ⟨_, bij⟩ := dj_core_gch_l C hw no w v P d wo inf pow next
  obtain_dep ⟨_, inv⟩ := ZF.exists_inverseBijection W J bij
  have big := KP.kp_injection_image_l l k Subtype.val im.inj im.full inv.1
  apply Classical.byContradiction
  intro none
  have sub : M.MemberSubset P.val B := by
    intro x xp
    let y : D.Domain := ⟨x, P.property.transitive_l Z xp⟩
    have xv : M.MemberSubset x v.val := fun i ix => (pow y).mp xp ⟨i, y.property.transitive_l Z ix⟩ ix
    exact h.subLevel x (Classical.byContradiction fun xa => none ⟨x, y.property, xv, xa⟩)
  obtainₛ _, inc := ⟪P.val ↪ B⟫ using I via sub
  obtain_dep ⟨_, bm⟩ := h.size
  obtain_dep ⟨_, pm⟩ := ZF.exists_compositionInjection Z I inc bm
  exact hd.not_cardinalLessOrEqual k (ZF.exists_compositionInjection Z I big pm)

end Dj_lift_d

end YesMetaZFC.SetTheory.InnerModel

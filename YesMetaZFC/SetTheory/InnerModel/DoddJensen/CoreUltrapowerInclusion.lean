import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreUltrapowerClass
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreFront

/-! # 良基类超幂是 K 的内类

带全体序数的传递内模型中计算的短鼠模型形成真实初段。把这一事实
应用到类超幂，初等性给出目标内部的 V = K，初段恢复给出对外的包含。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {N : Structure.{u}} {ω κ V : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z

theoremₛ Im_d.dj_inclusion_l {e} (h : Im_d (M := M) (N := N) e)
    (C' : N.Models ZFC) {o x} (ho : N.IsOmega o) (hw : M.IsOmega (e o))
    (cx : Dj_core_d (ZF.modelsKP (ZFC.models_zf_l C')) o x) : Dj_core_d k (e o) (e x) := by
  let W := ZFC.models_zf_l C'
  obtain_dep ⟨θ, A, lim, _, basis, build⟩ := cx.support_l C' ho
  have front : Dj_front_d k (e o) (e θ) (e A) := by
    intro t ta
    obtain_dep ⟨b, ba, rfl⟩ := (h.full A t).mp ta
    refine ⟨(h.dj_short_l W Z ho hw).mp ((basis b).mp ba), fun s hs lt => ?_⟩
    obtain_dep ⟨a, rfl⟩ := (lt.construct_l Z hw).enclosed_l Z W e h.inj h.full h.ord
    exact h.mem_l.mpr ((basis a).mpr ((h.dj_short_l W Z ho hw).mpr hs))
  have ot := (KP.kp_ord_image_l (ZF.modelsKP W) k e h.inj h.full).mp lim.1
  obtain_dep ⟨r, B, slice, b⟩ := front.core_l C hw ot
  exact ⟨r, B, slice, b.mono_l Z ((h.dj_construct_l W Z).mp build)⟩

namespace Dj_core_ultra_d
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (u : Dj_core_ultra_d k ω κ V)
local_alias "W" => dj_core_zf_l Z hw
local_alias "L" => u.model_l C hw
local_alias "R" => ZFC.models_zf_l (u.zfc_l C hw)
include hw u

theoremₛ omega_l : Dj_jump_d k ω κ V ω ω := by
  obtain_dep ⟨X, Y, j, part, _, wx⟩ := u.cover_l C hw (dj_core_ordinal_l Z ω (hw.isOrdinal k))
  obtain_dep ⟨_, _, _, _, src, dst, m⟩ := part.2.2.elementary
  exact ⟨X, Y, j, part, m.omega_l (kp_pair_l k) Z hw part.2.1 part.2.2.trans src dst wx⟩

theoremₛ internal_l {w} (wo : L.IsOmega w) (x : L.Domain) :
    Dj_core_d (ZF.modelsKP R) w x := by
  have left := dj_core_inner_l Z ω
  have right := u.inner_l C hw
  obtainₛ o, ho := ⟪ωₛ[D]⟫ via W
  have eq₀ := KP.kp_omega_image_eq_l (ZF.modelsKP W) k Subtype.val left.inj left.full ho hw
  have eq₁ := KP.kp_omega_image_eq_l (ZF.modelsKP R) k Subtype.val right.inj right.full wo hw
  have jump : Dj_jump_d k ω κ V o.val w.val := by
    rw [eq₀, eq₁]
    exact u.omega_l C hw
  let ρ : Env D 1 := ⟨fun _ => o, fun _ => o⟩
  let ξ : Env L 1 := ⟨fun _ => w, fun _ => w⟩
  have cl : (dj_core_m (.bound 1 : Term 2) .newest).FreeClosed := by simp -implicitDefEqProofs
  apply (dj_core_sat_l (ZF.modelsKP R) (ξ.push x) (.bound 1) .newest).mp
  apply (u.cofinal_l C hw).universal_l W ho (dj_core_m (.bound 1) .newest) cl ρ ξ (fun _ => jump) _ x
  intro y
  exact (dj_core_sat_l (ZF.modelsKP W) (ρ.push y) (.bound 1) .newest).mpr (dj_core_internal_l Z hw ho y)

theoremₛ inclusion_l {x} (hx : Dj_ult_d k ω κ V x) : Dj_core_d k ω x := by
  have im := u.inner_l C hw
  obtainₛ w, wo := ⟪ωₛ[L]⟫ via R
  have eq : w.val = ω := KP.kp_omega_image_eq_l (ZF.modelsKP R) k Subtype.val im.inj im.full wo hw
  have hw' : M.IsOmega w.val := eq.symm ▸ hw
  have out := im.dj_inclusion_l C (u.zfc_l C hw) wo hw' (u.internal_l C hw wo ⟨x, hx⟩)
  exact Eq.mp (congrArg (fun z => Dj_core_d k z x) eq) out

end Dj_core_ultra_d

end YesMetaZFC.SetTheory.InnerModel

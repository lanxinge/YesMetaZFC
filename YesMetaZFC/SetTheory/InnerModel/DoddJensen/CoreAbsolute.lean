import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreUniverse

/-! # Dodd–Jensen 核心模型的最小性与幂等性

含全体鼠模型和序数的传递 ZF 内模型与背景算出同一核心模型。特别地，
K 自己满足每个集合都属于由完整鼠模型切片生成的相对构造类。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

namespace Im_d
variable {e : N.Domain → M.Domain} (W : N.Models ZF) (h : Im_d (M := M) (N := N) e)
local_alias "l" => ZF.modelsKP W
variable {o : N.Domain} (ho : N.IsOmega o) (hw : M.IsOmega (e o))
  (mice : ∀ s, Dj_mouse_code_d k (e o) s → ∃ t, e t = s)
include h ho hw mice

theorem dj_slice_eq_l {r a : N.Domain} {A : M.Domain} (p : Dj_slice_d l o r a)
    (q : Dj_slice_d k (e o) (e r) A) : e a = A := by
  obtain_dep ⟨U, hu, read⟩ := p
  obtain_dep ⟨V, hv, read'⟩ := q
  have test (t : N.Domain) : N.mem t a ↔ M.mem (e t) A :=
    (read t).trans ((and_congr (rk_image_mem_l W Z e h.inj h.full hu hv t)
      (h.dj_mouse_l W Z ho hw)).trans (read' (e t)).symm)
  apply Z.1.eq_of_same_members
  intro s
  constructor
  · intro sa
    obtain_dep ⟨t, ta, rfl⟩ := (h.full a s).mp sa
    exact (test t).mp ta
  · intro sa
    obtain_dep ⟨t, rfl⟩ := mice s ((read' s).mp sa).2
    exact h.mem_l.mpr ((test t).mpr sa)

theorem dj_core_l (x : M.Domain) :
    Dj_core_d k (e o) x ↔ ∃ y, Dj_core_d l o y ∧ e y = x := by
  constructor
  · rintro ⟨b, A, slice, hx⟩
    have ob : M.IsOrdinal b := slice.elim fun _ hv => v_ordinal_l I hv.1
    obtain_dep ⟨r, rfl⟩ := h.ord b ob
    obtain_dep ⟨a, ha⟩ := dj_slice_l W o ((KP.kp_ord_image_l l k e h.inj h.full).mpr ob)
    obtain rfl := h.dj_slice_eq_l Z W ho hw mice ha slice
    obtain_dep ⟨y, rfl⟩ := hx.enclosed_l Z W e h.inj h.full h.ord
    exact ⟨y, ⟨r, a, ha, (h.dj_construct_l W Z).mpr hx⟩, rfl⟩
  · rintro ⟨y, ⟨r, a, ha, hy⟩, rfl⟩
    have or' : N.IsOrdinal r := ha.elim fun _ hu => v_ordinal_l (kp_pair_l l) hu.1
    obtain_dep ⟨A, slice⟩ := dj_slice_l Z (e o) ((KP.kp_ord_image_l l k e h.inj h.full).mp or')
    obtain rfl := h.dj_slice_eq_l Z W ho hw mice ha slice
    exact ⟨e r, e a, slice, (h.dj_construct_l W Z).mp hy⟩

end Im_d

variable {ω : M.Domain}
local_alias "D" => dj_core_model_l Z ω

theorem dj_core_inner_l (ω : M.Domain) : Im_d (M := M) (N := dj_core_model_l Z ω) Subtype.val :=
  ⟨fun _ _ eq => Subtype.ext eq, dj_core_full_l Z, fun a oa => ⟨⟨a, dj_core_ordinal_l Z a oa⟩, rfl⟩⟩

theorem dj_core_internal_l (hw : M.IsOmega ω) {o : D.Domain} (ho : D.IsOmega o)
    (x : D.Domain) : Dj_core_d (ZF.modelsKP (dj_core_zf_l Z hw)) o x := by
  let W := dj_core_zf_l Z hw
  have h := dj_core_inner_l Z ω
  have eq : o.val = ω := KP.kp_omega_image_eq_l (ZF.modelsKP W) k Subtype.val h.inj h.full ho hw
  have wo : M.IsOmega o.val := eq.symm ▸ hw
  have mice s (hs : Dj_mouse_code_d k o.val s) : ∃ t : D.Domain, t.val = s :=
    ⟨⟨s, dj_core_of_single_l Z (.inr ⟨s, eq ▸ hs, dj_mouse_construct_self_l Z s⟩)⟩, rfl⟩
  have hx : Dj_core_d k o.val x.val := eq.symm ▸ x.property
  obtain_dep ⟨y, hy, e⟩ := (h.dj_core_l Z W ho wo mice x.val).mp hx
  exact (show y = x from Subtype.ext e) ▸ hy

end YesMetaZFC.SetTheory.InnerModel

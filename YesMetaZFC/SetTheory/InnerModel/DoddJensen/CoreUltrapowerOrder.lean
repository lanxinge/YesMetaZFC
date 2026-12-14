import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreUltrapowerDefinition

/-! # 类超幂保持真实鼠模型和它们的比较次序
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X Y j T W' q V x y z : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
open FilterZF
include hw

omit hw in
theoremₛ Dj_jump_d.endpoints_l (xy : Dj_jump_d k ω κ V x y) : Dj_core_d k ω x ∧ Dj_ult_d k ω κ V y := by
  obtain_dep ⟨X, Y, j, part, h⟩ := xy
  obtain_dep ⟨_, _, _, _, _, _, g⟩ := part.2.2.elementary
  exact ⟨part.1.transitive_l Z (g.1.1.input_mem_of_pairMember h), X, Y, j, part, g.1.1.output_mem_of_pairMember h⟩

namespace Dj_core_ultra_d
variable (u : Dj_core_ultra_d k ω κ V)
local_alias "L" => u.model_l C hw
local_alias "R" => ZFC.models_zf_l (u.zfc_l C hw)
local_alias "m" => ZF.modelsKP R
include u

private theoremₛ naturals_l : ∃ (o : D.Domain) (w : L.Domain), D.IsOmega o ∧ L.IsOmega w ∧
    o.val = ω ∧ w.val = ω ∧ Dj_jump_d k ω κ V o.val w.val := by
  have a := dj_core_inner_l Z ω
  have b := u.inner_l C hw
  obtainₛ o, ho := ⟪ωₛ[D]⟫ via W
  obtainₛ w, wo := ⟪ωₛ[L]⟫ via R
  have eo := KP.kp_omega_image_eq_l l k Subtype.val a.inj a.full ho hw
  have ew := KP.kp_omega_image_eq_l m k Subtype.val b.inj b.full wo hw
  exact ⟨o, w, ho, wo, eo, ew, by rw [eo, ew]; exact u.omega_l C hw⟩

theoremₛ mouse_l (xy) :
    Dj_mouse_code_d k ω x ↔ Dj_mouse_code_d k ω y := by
  obtain ⟨cx, cy⟩ := xy.endpoints_l C
  let s : D.Domain := ⟨x, cx⟩
  let t : L.Domain := ⟨y, cy⟩
  obtain_dep ⟨o, w, ho, wo, eo, ew, jump⟩ := u.naturals_l C hw
  let ρ : Env D 2 := ⟨Fin.cases o (fun _ => s), fun _ => o⟩
  let ξ : Env L 2 := ⟨Fin.cases w (fun _ => t), fun _ => w⟩
  have law := (u.cofinal_l C hw).elementary_l W ho (dj_mouse_code_m .newest (.bound 1))
    (by simp -implicitDefEqProofs) ρ ξ (Fin.cases jump (fun _ => xy))
  have transfer : Dj_mouse_code_d l o s ↔ Dj_mouse_code_d m w t :=
    (dj_mouse_code_sat_l l ρ .newest (.bound 1)).symm.trans
      (law.trans (dj_mouse_code_sat_l m ξ .newest (.bound 1)))
  have left := (dj_core_inner_l Z ω).dj_mouse_l W Z (s := s) ho (eo.symm ▸ hw)
  have right := (u.inner_l C hw).dj_mouse_l R Z (s := t) wo (ew.symm ▸ hw)
  rw [eo] at left
  rw [ew] at right
  exact left.symm.trans (transfer.trans right)

theoremₛ order_l {a b} (xy) (ab : Dj_jump_d k ω κ V a b)
    (mx : Dj_mouse_code_d k ω x) (ma : Dj_mouse_code_d k ω a) (lt : Dj_mouse_lt_d k ω x a) :
    Dj_mouse_lt_d k ω y b := by
  let s : D.Domain := ⟨x, (xy.endpoints_l C).1⟩
  let t : D.Domain := ⟨a, (ab.endpoints_l C).1⟩
  let h : L.Domain := ⟨y, (xy.endpoints_l C).2⟩
  let i : L.Domain := ⟨b, (ab.endpoints_l C).2⟩
  obtain_dep ⟨o, w, ho, wo, eo, ew, jump⟩ := u.naturals_l C hw
  have im := dj_core_inner_l Z ω
  have im' := u.inner_l C hw
  have oh : M.IsOmega o.val := eo.symm ▸ hw
  have wh : M.IsOmega w.val := ew.symm ▸ hw
  have ms := (im.dj_mouse_l W Z (s := s) ho oh).mpr (eo.symm ▸ mx)
  have mt := (im.dj_mouse_l W Z (s := t) ho oh).mpr (eo.symm ▸ ma)
  have mh := (im'.dj_mouse_l R Z (s := h) wo wh).mpr (ew.symm ▸ (u.mouse_l C hw xy).mp mx)
  have mi := (im'.dj_mouse_l R Z (s := i) wo wh).mpr (ew.symm ▸ (u.mouse_l C hw ab).mp ma)
  let ρ : Env D 3 := ⟨Fin.cases o (Fin.cases s (fun _ => t)), fun _ => o⟩
  let ξ : Env L 3 := ⟨Fin.cases w (Fin.cases h (fun _ => i)), fun _ => w⟩
  have law := (u.cofinal_l C hw).elementary_l W ho (dj_mouse_lt_m .newest (.bound 1) (.bound 2))
    (by simp -implicitDefEqProofs) ρ ξ (Fin.cases jump (Fin.cases xy (fun _ => ab)))
  have st := (im.dj_lt_l W Z C ho oh ms mt).mpr (eo.symm ▸ lt)
  have hi : Dj_mouse_lt_d m w h i := (dj_mouse_lt_sat_l m ξ .newest (.bound 1) (.bound 2)).mp
    (law.mp ((dj_mouse_lt_sat_l l ρ .newest (.bound 1) (.bound 2)).mpr st))
  have out := (im'.dj_lt_l R Z C wo wh mh mi).mp hi
  exact Eq.mp (congrArg (fun z => Dj_mouse_lt_d k z y b) ew) out

end Dj_core_ultra_d

end YesMetaZFC.SetTheory.InnerModel

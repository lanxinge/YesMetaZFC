import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreOperations
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreFront

/-! # 通过有界生成描述恢复核心模型的成员

描述在小模型中成立，只要参数族的像是完整基，原像族就是 K 中的初段。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω B j : M.Domain}

variable (k : M.Models KP) in
set_predicate Dj_description_d / dj_description_m (ω x) in M using k :=
  ⟪∃ θ A, Formula.satisfies_isLimitOrdinal_iff(θ) ∧ Dj_basis_d(ω,θ,A) ∧ Dj_extract_d(ω,θ,A,x)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
include hw

theoremₛ dj_description_l {x} (h : Dj_core_d k ω x) : Dj_description_d k ω x := by
  obtain_dep ⟨θ, A, lim, _, basis, hx⟩ := h.support_l C hw
  exact ⟨θ, A, lim, basis, basis.extract_l Z hw lim.1 hx⟩

section
variable {Φ : List Lr_formula} (h : Lr_map_d k ω B j Φ)
local_alias "N" => rt_model_l B h.ne_l
local_alias "l" => (KPi.models_iff_l.mp h.native).1
include h

theoremₛ Dj_extract_d.core_l {a r u : N.Domain} {θ A}
    (lim : N.IsLimitOrdinal r) (ext : Dj_basis_d k ω θ A) (aj : Rd_entry_d a.val A j)
    (ex : Dj_extract_d l ⟨ω,h.omega⟩ r a u) : Dj_core_d k ω u.val := by
  have lr := (rt_limit_l h.trans h.ne_l k r).mp lim
  have ha := (ex.front_l Z hw h ext lr aj).core_l C hw lr.1
  obtain_dep ⟨T, α, Y, tc, oa, ly, xy', _⟩ := rt_dj_construct_l Z h (a := a) (u := u) ex.1
  obtain_dep ⟨b, S, slice, base⟩ := ha
  exact ⟨b, S, slice, Dj_mouse_construct_d.mono_l Z base ⟨T, tc, α, Y, ⟨oa, ly⟩, xy'⟩⟩

end

end YesMetaZFC.SetTheory.InnerModel

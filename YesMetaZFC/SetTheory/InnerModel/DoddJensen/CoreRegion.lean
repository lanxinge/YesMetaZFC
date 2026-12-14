import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreOperations
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreAbsolute
import YesMetaZFC.SetTheory.Hereditary

/-! # 在背景中读取 K 内部的 H 层
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A : M.Domain} {Φ : List Lr_formula}
  (Z : M.Models ZF) (hw : M.IsOmega ω)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l

variable (p : M.Models KP) in
set_predicate Dj_hered_d / dj_hered_m (ω τ x) in M using p, p.1, (kp_pair_l p) :=
  ⟪∃ T i, i ∈ τ ∧ Formula.satisfies_isTransitive_iff(T) ∧ x ∈ T ∧ Dj_small_d(ω,i,T)⟫

def Dj_region_d (p : M.Models KP) (ω τ H : M.Domain) : Prop :=
  ∀ x, M.mem x H ↔ Dj_hered_d p ω τ x

include hw

theoremₛ dj_region_l {u H} (hh : H_d J u H) :
    Dj_region_d k ω u.val H.val := by
  have im := dj_core_inner_l Z ω
  intro x
  constructor
  · intro xh
    let y : D.Domain := ⟨x, H.property.transitive_l Z xh⟩
    obtain_dep ⟨T, i, tc, iu, size⟩ := (hh y).mp xh
    exact ⟨T.val, i.val, iu, (tc.image_l (ZF.models_kpi_l W) (ZF.models_kpi_l Z) Subtype.val im.inj im.full).1,
      tc.2.1, dj_core_small_l Z hw (a := T) (d := i) size⟩
  · rintro ⟨T, i, iu, tr, xt, small⟩
    let t : D.Domain := ⟨T, small.1⟩
    let a : D.Domain := ⟨i, u.property.transitive_l Z iu⟩
    have tt : D.TransitiveSet t := fun y yt z zy => tr y.val yt z.val zy
    exact (hh ⟨x, small.1.transitive_l Z xt⟩).mpr
      (ZF.hmem_of_transitive_l J W (μ := a) tt xt iu (dj_small_core_l Z hw (a := t) (d := a) small))

theoremₛ dj_region_exists_l {u} (card : D.IsCardinal J u) :
    ∃ H, Dj_core_d k ω H ∧ Dj_region_d k ω u.val H := by
  obtain_dep ⟨H, hh⟩ := ZF.h_exists_l J W card
  exact ⟨H.val, H.property, dj_region_l Z hw hh⟩

end YesMetaZFC.SetTheory.InnerModel

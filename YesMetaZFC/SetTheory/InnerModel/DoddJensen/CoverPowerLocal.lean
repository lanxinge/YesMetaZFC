import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPowerSeed

/-! # 只凭局部代表的求值排除遗传片段上的下降集
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ δ B j U V P E F G R c q T S b : M.Domain}
  {Φ : List Lr_formula} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open FilterZF
variable (hw : M.IsOmega ω) (h : Lr_map_d k ω B j Φ) (move : Rd_entry_d κ δ j) (kd : M.mem κ δ)

  (u : Ed_filter_d I j κ κ U)
include hw h move kd u

theoremₛ Dj_core_power_d.local_wf_l (ef : Rd_entry_d E F j) (vu : M.MemberSubset V U)
    (src : Smem_d I b E R) (ul : Dj_core_power_d k ω κ E V R c G q T S)
    (gb : M.MemberSubset G B) : Wf_rel_d T S := by
  obtain_dep ⟨_, _, _, _, _, tr, left, right, map, _⟩ := h.graph
  have fn {f A x} (fx : Rd_entry_d f x q) (fa : Rd_entry_d f A j) : Fn0_d δ F A :=
    (map.function_l Z hw h.trans tr left right move ef fa).mp
      ((ul.1 f).mp (ul.2.map.projection.input_mem_of_pairMember fx)).2
  intro D dt ne
  obtainₛ L, sep := ⟪a ∈ F | ∃ x ∈ D, Dj_evaluate_d(κ, j, q, x, a)⟫
  have value x (xd : M.mem x D) : ∃ a, M.mem a L ∧ Dj_evaluate_d κ j q x a := by
    obtain_dep ⟨f, fx⟩ := (ul.2.map.range x).mp (dt x xd)
    obtain_dep ⟨A, fa⟩ := h.value_l (gb f (ul.2.map.projection.input_mem_of_pairMember fx))
    obtain_dep ⟨a, af, ka⟩ := (fn fx fa).2.1 κ kd
    have e : Dj_evaluate_d κ j q x a := ⟨f, A, fx, fa, ka⟩
    exact ⟨a, (sep a).mpr ⟨af, ⟨x, xd, e⟩⟩, e⟩
  obtain_dep ⟨x, xd⟩ := ne
  obtain_dep ⟨a, al, _⟩ := value x xd
  obtain_dep ⟨b, bl, min⟩ := KP.mem_minimal_exists_d k ⟨a, al⟩
  obtain_dep ⟨y, yd, g, H, gy, gh, kb⟩ := ((sep b).mp bl).2
  refine ⟨y, yd, fun x xd xy => ?_⟩
  obtain_dep ⟨a, al, f, A, fx, fa, ka⟩ := value x xd
  obtain_dep ⟨P, pv, hold⟩ := (ul.2.relation f g x y fx gy).mp xy
  obtain_dep ⟨_, T, pt, kt⟩ := (u P).mp (vu P pv)
  have before : Dj_pointwise_d P E E f g := by
    intro i ip
    obtain_dep ⟨r, re, s, se, ir, is', rs⟩ := hold i ip
    exact ⟨r, re, s, se, ir, is', ((src.2 r s).mp rs).2.2⟩
  obtain_dep ⟨r, _, s, _, kr, ks, rs⟩ := (dj_pointwise_image_l Z hw h pt ef ef fa gh).mp before κ kt
  exact min a al ((fn0_function_l k (fn fx fa)).1.2 κ r a kr ka ▸
    (fn0_function_l k (fn gy gh)).1.2 κ s b ks kb ▸ rs)

end YesMetaZFC.SetTheory.InnerModel

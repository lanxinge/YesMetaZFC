import YesMetaZFC.SetTheory.InnerModel.DoddJensen.TowerMicro

/-! # 沿模型内部的有限构造逐层恢复全部低阶关系
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ L U δ V j X Y H : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (l : M.Models KP) in
private set_predicate Dj_finite_d / dj_finite_m (ω L δ j H F i) in M using l, l.1 :=
  ⟪∀ S, rd_entry0_sat_l(i,S,F) → ∃ D, Dj_coded_d(ω,L,δ,j,H,D) ∧ S ∈ D⟫

namespace Dj_tower_d
variable {A T : M.Domain} (t : Dj_tower_d k ω κ L U δ V j X Y H)
  (bound : ∀ z, M.mem z A → M.MemberSubset z κ) (cut : Ra_cut_d A X U) (step : Ja_step_d A L T)
include t bound cut step

/-- 归纳对象是模型内的自然数，归纳性质为「整层属于某个可编码传递集」。
取并时只需逐个元素有一个这样的容器。 -/
theoremₛ successor_l {x} (xt : M.mem x T) :
    ∃ D, Dj_coded_d k ω L δ j H D ∧ M.mem x D := by
  obtain_dep ⟨_, F, fn, start, next, tr, _, cover⟩ := ja_step_finite_l Z t.omega (t.trans_l Z) step
  have all := t.omega.induction (Dj_finite_d k ω L δ j H F) (by
    obtainₛ B, sep := ⟪i ∈ ω | Dj_finite_d(ω, L, δ, j, H, F, i)⟫
    exact ⟨B, sep⟩) (by
      intro o zero S os
      have eq := fn.1.2 o L S (start o zero) os
      exact eq ▸ (t.coded_l Z).self_l Z t) (by
      intro i iw ih l li S ls
      obtain_dep ⟨R, _, ir⟩ := fn.2.2 i iw
      obtain_dep ⟨D, cd, rd⟩ := ih R ir
      exact cd.micro_l Z t bound cut rd (tr i R ir).2 (next i l R S li ir ls))
  obtain_dep ⟨i, S, is', xs⟩ := (cover x).mp xt
  obtain_dep ⟨D, cd, sd⟩ := all i (fn.input_mem_of_pairMember is') S is'
  exact ⟨D, cd, cd.1 S sd x xs⟩

/-- 允许谓词来自外部。只要它在底层的迹给出该扩张序列，宏后继就不产生
K 外的 κ 子集或 κ 上的二元关系。 -/
theoremₛ low_l {Q x} (sq : M.IsCartesianProduct I Q κ κ) (xt)
    (small : M.MemberSubset x κ ∨ M.MemberSubset x Q) : Dj_core_d k ω x := by
  obtain_dep ⟨D, cd, xd⟩ := t.successor_l Z bound cut step xt
  obtain ⟨h⟩ := cd.chart_l Z
  exact small.elim (h.subset_l Z t xd) (h.relation_l Z t sq xd)

end Dj_tower_d

end YesMetaZFC.SetTheory.InnerModel

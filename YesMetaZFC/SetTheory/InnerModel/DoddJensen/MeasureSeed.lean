import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureStageCode

/-! # 单测度超幂的种子检验 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF
universe u
variable {M : Structure.{u}}

/-- 以恒等函数为代表的种子，在坍塌后恰为旧临界点，并检验旧测度的成员。 -/
theoremₛ Dj_succ_d.seed_l (Z : M.Models ZF) {D X U b Y V j A B}
    (next : Dj_succ_d D X U b Y V j) (stage : Dj_stage_d D X U)
    (AB : Rd_entry_d A B j) (sub : M.MemberSubset A D) : M.mem A U ↔ M.mem D B := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨a, oa, ha⟩ := stage.level
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) ha
  obtain_dep ⟨R, G, c, p, C, T, F, raw, iso, _, fn, _, read⟩ := next
  have h := (rp_model0_iff_l k).mp raw.2.2.2
  have hA := (fn.bound_l AB).1
  obtain_dep ⟨f, J, _, _, id, fJ, JD, _, _, _⟩ :=
    dj_seed_l Z oa ha stage.ordinal stage.index stage.ultra stage.normal stage.tails raw.2.1 raw.2.2.1 h iso
  obtain_dep ⟨K, ⟨g, gK, val⟩, KB⟩ := ((read A B).mp AB).2
  have funG := h.map.functions g (h.map.projection.input_mem_of_pairMember gK)
  have edge : Rd_entry_d J K T ↔ ∃ H, M.mem H U ∧ M.MemberSubset H A := by
    refine (h.relation f g J K fJ gK).trans (exists_congr fun H => and_congr_right fun hH => ?_)
    constructor
    · chaseₛ [id, raw.2]
    · intro inc i hi
      have hd := stage.ultra.base.bounds H hH i hi
      have hx := tr D stage.index i hd
      exact ⟨i, hx, A, hA, (id i i).mpr ⟨hd, rfl⟩, val i hd, (raw.2.1 i A).mpr ⟨hx, hA, inc i hi⟩⟩
  have jD := iso.function.bound_l JD
  have kB := iso.function.bound_l KB
  have large : M.mem A U ↔ ∃ H, M.mem H U ∧ M.MemberSubset H A :=
    ⟨fun hA => ⟨A, hA, fun _ hx => hx⟩, fun ⟨H, hu, inc⟩ => stage.ultra.upward H A hu hA sub inc⟩
  balance [large.trans, edge.symm.trans, iso.member, jD.1, kB.1, jD.2, kB.2]

end YesMetaZFC.SetTheory.InnerModel

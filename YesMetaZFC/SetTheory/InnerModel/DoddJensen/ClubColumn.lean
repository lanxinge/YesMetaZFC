import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCountable
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreOperations

/-! # 用一个序数同时判定有界编号的测度值
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ κ X U F P f : M.Domain} (C : M.Models ZFC)
open Ideal
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (e : Extensional M) in
private set_predicate Dj_decide_d / dj_decide_m (P U f i A) in M using e :=
  ⟪∀ x ∈ P, rd_entry0_sat_l(x,i,f) → ∀ v ∈ A, v ∈ x ↔ x ∈ U⟫

variable (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
  (club : Oc_club_filter_d κ F) (cut : Ra_cut_d F X U) (st : Dj_stage_d κ X U)
  (pow : ∀ x, M.mem x P ↔ M.MemberSubset x κ ∧ M.mem x X)
include hw wk reg club cut st pow

/-- 不要求编号在带测度层内。按每个编号单独选取测度决定的一侧，再取公共 club。 -/
theoremₛ dj_club_column_l {δ} (inj : M.IsSetInjectionFromTo I f P κ) (dk : M.mem δ κ) :
    ∃ v, M.mem v κ ∧ ∀ x i, Rd_entry_d x i f → M.mem i δ → (M.mem v x ↔ M.mem x U) := by
  obtain_dep ⟨a, oa, lx⟩ := st.level
  let φ : BinarySchema 3 := ⟨closedₛ dj_decide_m (.bound 3) (.bound 4) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨Fin.cases f (Fin.cases P (fun _ => U)), fun _ => U⟩
  have sat i A : φ.denote ρ i A ↔ Dj_decide_d P U f i A := readₛ dj_decide_sat_l Z.1 ..
  have choose i (_ : M.mem i δ) : ∃ A, M.mem A U ∧ φ.denote ρ i A := by
    by_cases hit : ∃ x, Rd_entry_d x i f
    · obtain_dep ⟨x, xi⟩ := hit
      obtain ⟨xk, xx⟩ := (pow x).mp (inj.1.input_mem_of_pairMember xi)
      suffices good : ∃ A, M.mem A U ∧ ∀ v, M.mem v A → (M.mem v x ↔ M.mem x U) by
        obtain_dep ⟨A, au, decide⟩ := good
        exact ⟨A, au, (sat i A).mpr fun y _ yi => inj.2 x y i xi yi ▸ decide⟩
      by_cases xu : M.mem x U
      · exact ⟨x, xu, fun v vx => iff_of_true vx xu⟩
      obtain_dep ⟨B, bx, diff⟩ := (ja_value_closed_l K oa lx).1.exists_l k .diff st.index xx st.index
      exact ⟨B, (st.ultra.decides x B xx xk bx diff).resolve_left xu,
        fun v vb => iff_of_false ((diff v).mp vb).2 xu⟩
    · exact ⟨κ, st.ultra.base.top, (sat i κ).mpr fun x _ xi => (hit ⟨x, xi⟩).elim⟩
  obtain_dep ⟨g, gn, sel⟩ := ZFC.uniformize_formula_l I C φ ρ (X := δ) (Y := U) choose
  have fn := (fn0_of_function_l k gn).mono_target_l (C := F) (fun x xu => (cut.1 x xu).2)
  obtain_dep ⟨H, ch, meet⟩ := oc_filter_small_inter_l C hw wk reg dk club fn
  obtain_dep ⟨v, vh, _⟩ := ch.2 ω wk
  refine ⟨v, ch.1.1 v vh, fun x i xi hi => ?_⟩
  obtain_dep ⟨A, _, ia⟩ := gn.2.2 i hi
  exact (sat i A).mp (sel i A ia) x (inj.1.input_mem_of_pairMember xi) xi v (meet i A ia v vh)

end YesMetaZFC.SetTheory.InnerModel

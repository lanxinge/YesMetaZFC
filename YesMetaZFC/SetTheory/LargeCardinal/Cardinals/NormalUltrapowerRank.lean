import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerReflect

/-! # 恒等种子处的真实累积秩层

原 Vκ 历史给代表 ξ↦Vξ。若 f(ξ)∈Vξ，其实际秩回归；正规性固定这个秩，
完备性再固定小秩层中的值。故该代表正是已构造的 Vκ 副本，Łoś 遂识别
目标中的实际 V_[id]，不将秩层一致性当作额外参数。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω κ U V : M.Domain} (hU : FilterZF.Maximal_d (ℳ := M) κ U)
local notation "N" => nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (And.left hU) (ZFC.models_zf_l hZFC)
local notation "NI" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (nu_models_zfc_l hZFC hU)))

def Nu_level_d (f : Nu_rep_m I κ) : Prop := ∀ ξ y, Rd_entry_d ξ y f.graph → V_d I ξ y

theorem nu_level_exists_l (rank : V_d I κ V) : ∃ f : Nu_rep_m I κ, Nu_level_d hZFC f := by
  obtain ⟨F, hf, _⟩ := rank
  exact ⟨⟨F, hf.1.2.1, hf.1.2.2⟩, fun ξ y h =>
    hf.recursionValue_of_pairMember (((hf.1.2.2 ξ).mpr ⟨y, h⟩)) h⟩

theorem nu_level_rank_l {s r : Nu_rep_m I κ} (id : Nu_identity_d Z s) (levels : Nu_level_d hZFC r) :
    V_d NI (nu_class_l I hU.1 s) (nu_class_l I hU.1 r) := by
  let φ : Formula 1 2 := v_m kpair_convention_l (.bound 1) (.bound 0)
  let η : Env (N) 2 := ⟨Fin.cases (nu_class_l I hU.1 r) (fun _ => nu_class_l I hU.1 s), fun _ => nu_class_l I hU.1 s⟩
  let f : Fin 2 → Nu_rep_m I κ := Fin.cases r (fun _ => s)
  obtain ⟨o⟩ := M.nonempty
  apply (v_sat_l NI (nu_extensional_l hZFC hU) η (.bound 1) (.bound 0)).mp
  apply (source_core_sat_l φ η).mp
  apply (nu_los_l hZFC hU (source_core_l φ) (source_core_closed_l φ (v_m_freeClosed _ _ _ rfl rfl)) f η
    (Fin.cases rfl (fun _ => rfl)) o).mpr
  refine ⟨κ, hU.1.2.1, fun ξ hξ => ?_⟩
  obtain ⟨y, hy⟩ := r.total_l I hξ
  refine ⟨Fin.cases y (fun _ => ξ), Fin.cases hy (fun _ => id ξ hξ), ?_⟩
  exact (source_core_sat_l φ _).mpr ((v_sat_l I Z.1 _ (.bound 1) (.bound 0)).mpr (levels ξ y hy))

variable (hω : M.IsOmega ω) (hωκ : M.mem ω κ) (hκ : M.IsOrdinal κ)
  (hn : Ed_nonprincipal_d U) (complete : Ed_complete_d κ κ U) (normal : Nm_normal_d κ U)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ V)
include hU hω hωκ hκ hn complete normal rank

theorem nu_level_member_l {r : Nu_rep_m I κ} (levels : Nu_level_d hZFC r) (f : Nu_rep_m I κ) :
    Nu_mem_d I U f r ↔ ∃ x, M.mem x V ∧ ∃ c : Nu_rep_m I κ,
      Nu_const_d I x c ∧ Nu_eq_d I U f c := by
  have measurable : Measurable_d I κ :=
    ⟨ed_cardinal_l I Z hκ hU hn complete, ω, U, hω, hωκ, hU, hn, complete⟩
  have regular := measurable.regular_l I Z
  constructor
  · rintro ⟨A, hA, all⟩
    have total ξ (hξ : M.mem ξ A) : ∃ x α, Rd_entry_d ξ x f.graph ∧ Rk_d I x α ∧ M.mem α ξ := by
      obtain ⟨x, y, hx, hy, hxy⟩ := all ξ hξ
      obtain ⟨α, ha⟩ := ZF.rk_exists_l I Z x
      exact ⟨x, α, hx, ha, (ZF.rk_mem_l I Z ha (levels ξ y hy)).mp hxy⟩
    let φ : BinarySchema 2 := {
      code := closedₛ .disj
        (.conj (.mem (.bound 1) (.bound 3)) (.existsE (.conj
          (rd_entry0_m (.bound 2) .newest (.bound 3)) (rk_m (𝒞 := kpair_convention_l) .newest (.bound 1)))))
        (.conj (.neg (.mem (.bound 1) (.bound 3))) (Formula.extensionalEq .newest (.bound 1))) }
    let ρ : Env M 2 := ⟨Fin.cases f.graph (fun _ => A), fun _ => κ⟩
    have read ξ α : φ.denote ρ ξ α ↔
        (M.mem ξ A ∧ ∃ x, Rd_entry_d ξ x f.graph ∧ Rk_d I x α) ∨ (¬M.mem ξ A ∧ α = ξ) := by
      simp only [φ, schema_eval, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_mem_iff, Formula.satisfies_exists_iff, rd_entry0_sat_l Z.1,
        rk_sat_l I Z.1, Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq Z.1]
      rfl
    obtain ⟨g, hg, graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := κ) (target := κ)
      (fun ξ _ => by
        by_cases hξ : M.mem ξ A
        · obtain ⟨x, α, hx, ha, _⟩ := total ξ hξ
          exact ⟨α, (read ξ α).mpr (.inl ⟨hξ, x, hx, ha⟩)⟩
        · exact ⟨ξ, (read ξ ξ).mpr (.inr ⟨hξ, rfl⟩)⟩)
      (fun ξ _ α β ha hb => by
        rcases (read ξ α).mp ha with ⟨_, x, hx, rx⟩ | ⟨out, eq⟩ <;>
          rcases (read ξ β).mp hb with ⟨_, y, hy, ry⟩ | ⟨out', eq'⟩
        · exact rk_unique_l I Z.1 rx ((f.function.2 ξ y x hy hx) ▸ ry)
        · contradiction
        · contradiction
        · exact eq.trans eq'.symm)
      (fun ξ α hξ ha => by
        rcases (read ξ α).mp ha with ⟨hξA, x, hx, rx⟩ | ⟨_, eq⟩
        · obtain ⟨y, β, hy, ry, hβξ⟩ := total ξ hξA
          have eq := rk_unique_l I Z.1 ((f.function.2 ξ x y hx hy) ▸ rx) ry
          exact eq.symm ▸ hκ.transitive ξ hξ β hβξ
        · exact eq.symm ▸ hξ)
    have back ξ α (hξ : M.mem ξ A) (h : Rd_entry_d ξ α g) :
        ∃ x, Rd_entry_d ξ x f.graph ∧ Rk_d I x α :=
      ((read ξ α).mp ((graph ξ α).mp h).2).elim And.right (fun h => (h.1 hξ).elim)
    obtain ⟨α, C, hα, hC, fiber⟩ := normal A g hA (fn0_of_function_l (ZF.modelsKP Z) hg)
      (fun ξ β hξ hb => by
        obtain ⟨x, hx, rx⟩ := back ξ β hξ hb
        obtain ⟨y, γ, hy, ry, hγξ⟩ := total ξ hξ
        exact (rk_unique_l I Z.1 ry ((f.function.2 ξ x y hx hy) ▸ rx)) ▸ hγξ)
    obtain ⟨β, hβ, hαβ⟩ := regular.isLimitOrdinal.2.2 α hα
    obtain ⟨W, hw⟩ := ZF.v_exists_l I Z (hκ.mem hβ)
    obtain ⟨c, constant⟩ := nu_const_exists_l I Z (κ := κ) W
    have bounded : Nu_mem_d I U f c := by
      refine ⟨C, hC, fun ξ hξ => ?_⟩
      obtain ⟨hξA, hξα⟩ := (fiber ξ).mp hξ
      obtain ⟨x, hx, rx⟩ := back ξ α hξA hξα
      exact ⟨x, W, hx, constant ξ (hU.1.1 C hC ξ hξ), (ZF.rk_mem_l I Z rx hw).mpr hαβ⟩
    obtain ⟨μ, hμ, e, small⟩ := ZFC.inaccessible_level_small_l I hZFC hω hωκ regular
      (measurable.strong_limit_l I hZFC) hβ hw
    obtain ⟨x, hx, d, hd, eq⟩ := (nu_small_member_l Z hU complete hμ small constant f).mp bounded
    exact ⟨x, v_transitive_l I rank W (ZF.v_mem_l I Z hw rank hβ) x hx, d, hd, eq⟩
  · rintro ⟨x, hx, c, constant, eq⟩
    obtain ⟨α, ha⟩ := ZF.rk_exists_l I Z x
    obtain ⟨A, hA, tail⟩ := nu_tail_l Z hκ hU hn complete ((ZF.rk_mem_l I Z ha rank).mp hx)
    have member : Nu_mem_d I U c r := by
      refine ⟨A, hA, fun ξ hξ => ?_⟩
      obtain ⟨hξκ, hαξ⟩ := (tail ξ).mp hξ
      obtain ⟨y, hy⟩ := r.total_l I hξκ
      exact ⟨x, y, constant ξ hξκ, hy, (ZF.rk_mem_l I Z ha (levels ξ y hy)).mpr hαξ⟩
    exact member.left_l I hU.1 (eq.symm_l I)

theorem nu_level_copy_l {r : Nu_rep_m I κ} (levels : Nu_level_d hZFC r) :
    Nu_copy_d hZFC hU V (nu_class_l I hU.1 r) := by
  intro q
  refine Quotient.inductionOn q (fun f => ?_)
  change Nu_mem_d I U f r ↔ ∃ x, M.mem x V ∧ Nu_image_d I hU.1 x (nu_class_l I hU.1 f)
  refine (nu_level_member_l hZFC hU hω hωκ hκ hn complete normal rank levels f).trans ?_
  exact ⟨fun ⟨x, hx, c, hc, eq⟩ => ⟨x, hx, c, hc, ((nu_class_eq_l I hU.1 f c).mpr eq).symm⟩,
    fun ⟨x, hx, c, hc, eq⟩ => ⟨x, hx, c, hc, (nu_class_eq_l I hU.1 f c).mp eq.symm⟩⟩

/-- 已构造的任何 Vκ 副本，确实是目标在恒等种子处的累积层。 -/
theorem nu_rank_identify_l {s : Nu_rep_m I κ} (id : Nu_identity_d Z s)
    {B : (N).Domain} (copy : Nu_copy_d hZFC hU V B) : V_d NI (nu_class_l I hU.1 s) B := by
  obtain ⟨r, levels⟩ := nu_level_exists_l hZFC rank
  have eq := (nu_level_copy_l hZFC hU hω hωκ hκ hn complete normal rank levels).unique_l hZFC hU copy
  exact eq ▸ nu_level_rank_l hZFC hU id levels

end YesMetaZFC.SetTheory.LargeCardinal

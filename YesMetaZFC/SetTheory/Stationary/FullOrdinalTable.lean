import YesMetaZFC.SetTheory.Stationary.FullOrdinalSeedSyntax
import YesMetaZFC.SetTheory.Stationary.FullPowerGeneric

/-! # 不依赖泛型选择的实际序数代表表

β 的规范代表以完整 P(β) 为定义域，逐点返回真实成员序型。每张代表图都在
V_m 中；唯一性把全部 β<m 的代表收集成同一张地面表，供泛型扩张内 check 读取。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP hZF)

set_predicate Fo_code_d / fo_code_m (β f) in M using I, hZF.1 :=
  ⟪Formula.satisfies_isRelation_iff(f) ∧ ∀ z α, Formula.satisfies_orderedPairMem_iff(z, α, f) ↔ z ⊆ β ∧ Fo_type_d(z, α)⟫

theorem Fo_code_d.unique_l {β f g : M.Domain} (h : Fo_code_d hZF β f) (k : Fo_code_d hZF β g) : f = g :=
  h.1.eq_of_pairMember_iff hZF.1 k.1 (fun z α => (h.2 z α).trans (k.2 z α).symm)

theorem fo_code_exists_l {β A : M.Domain} (hβ : M.IsOrdinal β) (power : M.IsPowerSetOf A β) :
    ∃ f, M.IsSetFunctionFromTo I f A A ∧ Fo_code_d hZF β f := by
  obtain ⟨_, f, _, fn, graph⟩ := fo_trace_function_l hZF hβ A
  have read z α : M.PairMember I z α f ↔ M.MemberSubset z β ∧ Fo_type_d z α := by
    rw [graph z α]
    constructor
    · rintro ⟨hz, X, cap, type⟩
      have sub := (power z).mp hz
      have self : Sp_inter_d β z z := fun x => ⟨fun hx => ⟨hx, sub x hx⟩, And.left⟩
      exact ⟨sub, cap.unique_l hZF.1 self ▸ type⟩
    · rintro ⟨sub, type⟩
      exact ⟨(power z).mpr sub, z, (fun x => ⟨fun hx => ⟨hx, sub x hx⟩, And.left⟩), type⟩
  have bound z α (edge : M.PairMember I z α f) : M.mem α A := by
    obtain ⟨sub, type⟩ := (read z α).mp edge
    apply (power α).mpr
    rcases type.bound_l hZF hβ sub with eq | lt
    · exact eq.symm ▸ (fun _ h => h)
    · exact hβ.transitive α lt
  exact ⟨f, ⟨fn.1, fn.2.1, fun z hz => (fn.2.2 z hz).imp fun α ha => ⟨bound z α ha.2, ha.2⟩⟩, fn.1.1, read⟩

theorem Fo_code_d.function_l {β A f : M.Domain} (code : Fo_code_d hZF β f)
    (hβ : M.IsOrdinal β) (power : M.IsPowerSetOf A β) : M.IsSetFunctionFromTo I f A A := by
  obtain ⟨g, fn, hc⟩ := fo_code_exists_l hZF hβ power
  exact hc.unique_l hZF code ▸ fn

/-- 规范图落在原极限秩层，无需额外小性或正规测度。 -/
theorem Fo_code_d.rank_l {m V β f : M.Domain} (code : Fo_code_d hZF β f)
    (limit : M.IsLimitOrdinal m) (rank : V_d I m V) (hβ : M.mem β m) : M.mem f V := by
  obtain ⟨A, power⟩ := ZF.exists_powerSet hZF β
  have hAV := v_power_mem_l I rank limit (ZF.v_ordinal_mem_l I hZF rank hβ) power
  have fn := code.function_l hZF (limit.1.mem hβ) power
  exact v_relation_mem_l I rank limit hAV (fn0_of_function_l (ZF.modelsKP hZF) fn).1

/-- 每个 β<m 的规范图同时收集在地模型里，整个表不依赖 G。 -/
theorem fo_table_exists_l {m V : M.Domain} (limit : M.IsLimitOrdinal m) (rank : V_d I m V) :
    ∃ T, M.IsSetFunctionFromTo I T m V ∧ ∀ β f,
      M.PairMember I β f T ↔ M.mem β m ∧ Fo_code_d hZF β f := by
  let φ : BinarySchema 0 := { code := closedₛ fo_code_m (.bound 1) .newest }
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => m⟩
  have read β f : φ.denote ρ β f ↔ Fo_code_d hZF β f := readₛ fo_code_sat_l hZF ..
  obtain ⟨T, fn, graph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ
    (source := m) (target := V) (fun β hβ => by
      obtain ⟨A, power⟩ := ZF.exists_powerSet hZF β
      obtain ⟨f, _, code⟩ := fo_code_exists_l hZF (limit.1.mem hβ) power
      exact ⟨f, (read β f).mpr code⟩)
    (fun _ _ _ _ h k => ((read _ _).mp h).unique_l hZF ((read _ _).mp k))
    (fun _ _ hβ h => ((read _ _).mp h).rank_l hZF limit rank hβ)
  exact ⟨T, fn, fun β f => (graph β f).trans (and_congr_right fun _ => read β f)⟩

end YesMetaZFC.SetTheory.Stationary

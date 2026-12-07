import YesMetaZFC.SetTheory.InnerModel.HOD.Relative
import YesMetaZFC.SetTheory.InnerModel.OD.Separation
import YesMetaZFC.SetTheory.FunctionConstruction
import YesMetaZFC.SetTheory.InnerModel.OD.Relations
import YesMetaZFC.SetTheory.TransitiveClosure
import YesMetaZFC.SetTheory.Collapse.RelationExistence

section _merged_0_Coding
/-! # 遗传可定义集合的有界序数码

对集合中的每个对象收集一个定义码的序数界，再在并集内保留全部有效代码。
解码器满射到原集合；允许重复代码，故不需要背景模型中的选择公理。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
include hZF

/-- 同一集合内的 OD[A] 对象，其定义码可以同时限制在一个内部序数中。 -/
theorem ob_code_bound_l {A T} (h : ∀ y, M.mem y T → Ob_d A y) :
    ∃ κ, M.IsOrdinal κ ∧ ∀ y, M.mem y T → ∃ q, M.mem q κ ∧ Ob_eval_d I q A y := by
  let ρ : Env M 1 := ⟨fun _ => A, fun _ => A⟩
  let φ : BinarySchema 1 := {
    code := closedₛ .conj (Formula.isOrdinal .newest)
      (Formula.existsMem .newest (ob_eval_m .newest (.bound 3) (.bound 2))) }
  have sat y α : φ.denote ρ y α ↔ M.IsOrdinal α ∧ ∃ q, M.mem q α ∧ Ob_eval_d I q A y := by
    simp only [φ, schema_eval, Formula.satisfies_conj_iff,
      Formula.satisfies_isOrdinal_iff, Formula.satisfies_existsMem_iff, ob_eval_sat_l I hZF.1]; rfl
  obtain ⟨C, hC⟩ := ZF.collection_exists_d hZF φ ρ T (fun y hy => by
    obtain_dep ⟨q, hq⟩ := (ob_code_l I hZF).mp (h y hy)
    obtain_dep ⟨α, hα, hs⟩ := KP.ordinal_successor_l (ZF.modelsKP hZF)
      (hq.elim fun _ h => od_eval_ordinal_l I hZF h.1)
    exact ⟨α, (sat y α).mpr ⟨hα, q, hs.predecessor_mem, hq⟩⟩)
  let ψ : UnarySchema 0 := { code := closedₛ Formula.isOrdinal .newest }
  obtain_dep ⟨D, hd⟩ := ZF.separation_exists_d hZF ψ ⟨Fin.elim0, fun _ => A⟩ C
  have hD α : M.mem α D ↔ M.mem α C ∧ M.IsOrdinal α := by
    simpa only [schema_read, ψ, Formula.satisfies_isOrdinal_iff] using! hd α
  obtain ⟨κ, hκ⟩ := KP.exists_union (ZF.modelsKP hZF) D
  refine ⟨κ, Structure.IsOrdinal.of_union (ZF.modelsKP hZF) hκ (fun α ha => ((hD α).mp ha).2), ?_⟩
  intro y hy
  obtain_dep ⟨α, hαC, hh⟩ := hC y hy
  obtain_dep ⟨hα, q, hqα, hq⟩ := (sat y α).mp hh
  exact ⟨q, (hκ q).mpr ⟨α, (hD α).mpr ⟨hαC, hα⟩, hqα⟩, hq⟩

/-- 实际集合解码图：源域可定义且由序数组成，值域精确覆盖给定集合。 -/
theorem ob_code_graph_l {A T} (hT : Ob_d A T) (h : ∀ y, M.mem y T → Ob_d A y) :
    ∃ κ C F, M.IsOrdinal κ ∧ M.MemberSubset C κ ∧ Ob_d A C ∧ Fn0_d C T F ∧
      (∀ q y, Rd_entry_d q y F ↔ M.mem q C ∧ Ob_eval_d I q A y) ∧
      (∀ y, M.mem y T → ∃ q, Rd_entry_d q y F) := by
  obtain_dep ⟨κ, hκ, cover⟩ := ob_code_bound_l hZF h
  let ρ : Env M 2 := (⟨fun _ => A, fun _ => A⟩ : Env M 1).push T
  let φ : UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (ob_eval_m (.bound 1) (.bound 3) .newest) }
  have sat q : φ.denote ρ q ↔ ∃ y, M.mem y T ∧ Ob_eval_d I q A y := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, ob_eval_sat_l I hZF.1]; rfl
  obtain_dep ⟨C, hCo, hc⟩ := oa_separation_l hZF false A φ ρ
    (Fin.cases (oa_bracket_l.mpr hT) (fun _ => oa_bracket_l.mpr (ob_parameter_l hZF A)))
    (oa_bracket_l.mpr (ob_ordinal_l hZF A hκ))
  have hC q : M.mem q C ↔ M.mem q κ ∧ ∃ y, M.mem y T ∧ Ob_eval_d I q A y :=
    (hc q).trans (and_congr_right fun _ => sat q)
  let η : Env M 1 := ⟨fun _ => A, fun _ => A⟩
  let ψ : BinarySchema 1 := { code := closedₛ ob_eval_m (.bound 1) (.bound 2) .newest }
  have hs q y : ψ.denote η q y ↔ Ob_eval_d I q A y := readₛ ob_eval_sat_l I hZF.1 _ _ _ _
  obtain_dep ⟨F, hf, entry⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I ψ η
    (fun q hq => ((hC q).mp hq).2.imp fun y hy => (hs q y).mpr hy.2)
    (fun q _ y z hy hz => ob_eval_unique_l I hZF ((hs q y).mp hy) ((hs q z).mp hz))
    (fun q y hq hy => by
      obtain_dep ⟨z, hz, hqz⟩ := ((hC q).mp hq).2
      exact (ob_eval_unique_l I hZF hqz ((hs q y).mp hy)) ▸ hz)
  have eqn q y : Rd_entry_d q y F ↔ M.mem q C ∧ Ob_eval_d I q A y :=
    (entry q y).trans (and_congr_right fun _ => hs q y)
  refine_pack ⟨κ, C, F, hκ, fun q hq => ((hC q).mp hq).1, oa_bracket_l.mp hCo,
    fn0_of_function_l (ZF.modelsKP hZF) hf, eqn, ?_⟩
  intro y hy
  obtain_dep ⟨q, hqκ, hq⟩ := cover y hy
  exact ⟨q, (eqn q y).mpr ⟨(hC q).mpr ⟨hqκ, y, hy, hq⟩, hq⟩⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Coding

section _merged_1_Presentation
/-! # HOD[A] 对象的序数关系呈现

先编码 TC({x}) 的全部对象，再把真实隶属关系回拉到有界定义码上。所得载体和
关系都在 OD[A] 中；解码器正是这份内部良基关系的总坍塌图。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
include hZF

/-- 序数代码、可定义关系与包含原对象的实际坍塌一次构造。 -/
theorem hb_presentation_l {A x : M.Domain} (hx : Hb_d A x) :
    ∃ κ C R T F, M.IsOrdinal κ ∧ M.MemberSubset C κ ∧
      (∀ p, M.mem p R → ∃ a b, M.mem a C ∧ M.mem b C ∧ KPair_d M p a b) ∧
      Ob_d A C ∧ Ob_d A R ∧ Fn0_d C T F ∧ Wc_graph_d C R F ∧ ∃ a, Rd_entry_d a x F := by
  obtain_dep ⟨S, htS, hxS, hS⟩ := hx
  obtain_dep ⟨T, ht⟩ := ZF.tc_exists_l I hZF x
  have hT y (hy : M.mem y T) : Ob_d A y := oa_bracket_l.mp (hS y (ht.2.2 S htS hxS y hy))
  have hoT : Ob_d A T := by
    let φ : UnarySchema 1 := { code := closedₛ tc_m (.bound 1) .newest }
    exact ob_closed_l hZF A φ ⟨fun _ => x, fun _ => x⟩ (fun _ => hT x ht.2.1)
      (fun V => by
        simp only [schema_read, φ]
        exact (tc_sat_l _ _ _).trans
          ⟨fun hV => tc_unique_l hZF.1 hV ht, fun he => he.symm ▸ ht⟩)
  obtain_dep ⟨κ, C, F, hκ, hCκ, hoC, fn, entry, cover⟩ := ob_code_graph_l hZF hoT hT
  let ρ : Env M 1 := ⟨fun _ => A, fun _ => A⟩
  let φ : BinarySchema 1 := {
    code := closedₛ .existsE (.existsE (.conj (ob_eval_m (.bound 3) (.bound 4) (.bound 1))
      (.conj (ob_eval_m (.bound 2) (.bound 4) .newest) (.mem (.bound 1) .newest)))) }
  have sat a b : φ.denote ρ a b ↔ ∃ y z, Ob_eval_d I a A y ∧ Ob_eval_d I b A z ∧ M.mem y z := by
    simp only [φ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      ob_eval_sat_l I hZF.1, Formula.satisfies_mem_iff]; rfl
  obtain_dep ⟨R, hoR, hR, rel⟩ := ob_relation_l hZF A φ ρ (fun _ => ob_parameter_l hZF A) hoC
  have bound p (hp : M.mem p R) : ∃ a b, M.mem a C ∧ M.mem b C ∧ KPair_d M p a b := by
    obtain_dep ⟨a, b, hab⟩ := hR.1 p hp
    exact ⟨a, b, (hR.2 a b ⟨p, hab, hp⟩).1, (hR.2 a b ⟨p, hab, hp⟩).2, hab⟩
  refine_pack ⟨κ, C, R, T, F, hκ, hCκ, bound, hoC, hoR, fn, ⟨?_, ?_⟩, cover x ht.2.1⟩
  · intro p hp
    obtain_dep ⟨a, _, y, _, hab⟩ := fn.1 p hp
    exact ⟨a, y, hab⟩
  · intro a y hay
    obtain_dep ⟨ha, hy⟩ := (entry a y).mp hay
    refine ⟨ha, fun b hb _ => (fn.2.1 b hb).imp fun _ h => h.2, fun z => ?_⟩
    constructor
    · intro hz
      obtain_dep ⟨b, hbz⟩ := cover z (ht.1 y (fn.bound_l hay).2 z hz)
      obtain_dep ⟨hb, hzb⟩ := (entry b z).mp hbz
      exact ⟨b, hb, (rel b a).mpr ⟨hb, ha, (sat b a).mpr ⟨z, y, hzb, hy, hz⟩⟩, hbz⟩
    · rintro ⟨b, _, hba, hbz⟩
      obtain_dep ⟨v, w, hv, hw, hvw⟩ := (sat b a).mp ((rel b a).mp hba).2.2
      have eqv := ob_eval_unique_l I hZF hv ((entry b z).mp hbz).2
      have eqw := ob_eval_unique_l I hZF hw hy
      exact eqv ▸ eqw ▸ hvw

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Presentation

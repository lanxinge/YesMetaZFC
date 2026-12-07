import YesMetaZFC.Model.Forcing.Iteration.Closed.Fusion
import YesMetaZFC.Model.Forcing.Iteration.Recursion.Basic
import YesMetaZFC.SetTheory.Card.Cofinality.Countable
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.Model.Forcing.Iteration.Closed.Rule

section _merged_0_Limit
/-! # 任意内部极限的可数闭区间

原下降链的支撑并内部可数。有界时整条链已经落在一个较早阶段；共尾时截取
指定旧前缀以上的支撑，构造严格 ω 共尾列及相容下界前缀，再精确融合。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))

theorem row_cl_limit_l {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {ω δ F G b β}
    (hω : M.IsOmega ω) (hRule : Row_rule_d I true ω φ ρ) (h : Row_iteration_d I true ω b φ ρ δ F G)
    (hβ : M.IsLimitOrdinal β) (hPast : ∀ ξ, M.mem ξ β → Row_cl_stage_d I ω F G ξ) :
    Row_cl_stage_d I ω F G β := by
  intro α B R D V hαβ hB hR hD hV
  have hαδ := (h.1.conditions.2.2 α).mpr ⟨B, hB⟩
  have hβδ := (h.1.conditions.2.2 β).mpr ⟨D, hD⟩
  rcases h.1.conditions.1.wellOrder.linear.compare α hαδ β hβδ with he | hαβ' | hβα
  · have he := hZFC.1.eq_of_same_members α β he
    subst α
    have heB := h.1.conditions.2.1.2 β B D hB hD
    have heR := h.1.relations.2.1.2 β R V hR hV
    subst B R
    exact row_cl_id_l hZFC.1 (KP.exists_pair (ZF.modelsKP hZF)) (h.1.stages β D V hD hV)
  · intro f p hf hp hpf
    obtain_dep ⟨J, hJ⟩ := ZF.exists_range_of_setFunction hZF I hf.1.1 hf.1.2.1
    have hFJ : M.IsSetFunctionFromTo I f ω J := ⟨hf.1.1, hf.1.2.1, fun i hi => by
      obtain_dep ⟨r, _, hir⟩ := hf.1.2.2 i hi
      exact ⟨r, (hJ r).mpr ⟨i, hir⟩, hir⟩⟩
    have hJc : M.CardinalLessOrEqual I J ω := ZFC.surjection_bound_l I hZFC hFJ (fun r hr => by
      obtain_dep ⟨i, hir⟩ := (hJ r).mp hr
      exact ⟨i, hf.1.input_mem_of_pairMember hir, hir⟩)
    obtain_dep ⟨C, hC, hCc⟩ := row_countable_coords_l hZFC hω hJc (fun r hr => by
      obtain_dep ⟨i, hir⟩ := (hJ r).mp hr
      exact h.2.1 β D hD r (hf.1.output_mem_of_pairMember hir))
    have hCβ : M.MemberSubset C β := by
      intro ξ hξ
      obtain_dep ⟨r, hr, s, hξs⟩ := (hC ξ).mp hξ
      obtain_dep ⟨i, hir⟩ := (hJ r).mp hr
      exact (h.1.stages β D V hD hV).rows r (hf.1.output_mem_of_pairMember hir) |>.domain ξ s hξs
    rcases Structure.bounded_or_cofinalSubset hZF hβ hCβ with hBound | hCof
    · obtain_dep ⟨η, hηβ, hCη⟩ := hBound.exists_bound
      have upper : ∃ γ, M.mem γ β ∧ M.mem α γ ∧ M.mem η γ := by
        rcases hβ.1.wellOrder.linear.compare α hαβ' η hηβ with he | haη | hηa
        · obtain_dep ⟨γ, hγ, hηγ⟩ := hβ.2.2 η hηβ
          exact ⟨γ, hγ, (hZFC.1.eq_of_same_members α η he).symm ▸ hηγ, hηγ⟩
        · obtain_dep ⟨γ, hγ, hηγ⟩ := hβ.2.2 η hηβ
          exact ⟨γ, hγ, (hβ.1.mem hγ).transitive η hηγ α haη, hηγ⟩
        · obtain_dep ⟨γ, hγ, hαγ⟩ := hβ.2.2 α hαβ'
          exact ⟨γ, hγ, hαγ, (hβ.1.mem hγ).transitive α hαγ η hηa⟩
      obtain_dep ⟨γ, hγβ, hαγ, hηγ⟩ := upper
      have hCγ : M.MemberSubset C γ := fun ξ hξ => (hCη ξ hξ).elim
        (fun he => he.symm ▸ hηγ) (fun hξη => (hβ.1.mem hγβ).transitive η hηγ ξ hξη)
      have hγδ := h.1.conditions.1.transitive β hβδ γ hγβ
      obtain_dep ⟨E, hE⟩ := (h.1.conditions.2.2 γ).mp hγδ
      obtain_dep ⟨T, hT⟩ := (h.1.relations.2.2 γ).mp hγδ
      have k := h.1.links γ β E T D V hE hT hD hV (hβ.1.transitive.memberSubset hγβ)
      have earlier {i r} (hir : Entry_d M i r f) : M.mem r E := by
        have hrD := hf.1.output_mem_of_pairMember hir
        have hr := (h.1.stages β D V hD hV).rows r hrD
        have hrγ : Row_d M γ r := ⟨hr.graph, hr.functional,
          fun ξ s hξs => hCγ ξ ((hC ξ).mpr ⟨r, (hJ r).mpr ⟨i, hir⟩, s, hξs⟩)⟩
        obtain_dep ⟨a, ha, har⟩ := k.restrict r hrD
        have he := har.eq hZFC.1 ⟨hrγ.graph, fun ξ s => ⟨fun hξs => ⟨hrγ.domain ξ s hξs, hξs⟩, And.right⟩⟩
        exact he ▸ ha
      have hfe : Chain_d I E T E ω f := by
        refine ⟨⟨hf.1.1, hf.1.2.1, fun i hi => ?_⟩,
          fun i r hir he => KP.mem_irrefl_d (ZF.modelsKP hZF) E (he ▸ earlier hir), ?_⟩
        · obtain_dep ⟨r, _, hir⟩ := hf.1.2.2 i hi
          exact ⟨r, earlier hir, hir⟩
        · intro i j r s hij hir hjs
          exact (k.order s r (earlier hjs) (earlier hir)).mp (hf.2.2 i j r s hij hir hjs)
      obtain_dep ⟨q, hq, hpq, hqf⟩ := hPast γ hγβ α B R E T ((hβ.1.mem hγβ).transitive.memberSubset hαγ)
        hB hR hE hT f p hfe hp hpf
      exact ⟨q, k.mem q hq, hpq, fun i r hir => (k.order q r hq (earlier hir)).mpr (hqf i r hir)⟩
    · -- 去掉旧前缀以下的支撑后仍然共尾，并保持原来的可数单射界。
      let η : Env M 1 := ⟨fun _ => α, fun _ => α⟩
      let ψ : UnarySchema 1 := { code := .mem 1 0 }
      obtain_dep ⟨C', hC'⟩ := ZF.separation_exists_d hZF ψ η C
      have mem x : M.mem x C' ↔ M.mem x C ∧ M.mem α x := by
        simpa only [ψ, Formula.satisfies_mem_iff] using! hC' x
      have hC'β : M.MemberSubset C' β := fun x hx => hCβ x ((mem x).mp hx).1
      have hc' : M.IsCofinalSubset C' β := by
        refine ⟨hβ, hC'β, fun x => ⟨fun hx => ?_, ?_⟩⟩
        · obtain_dep ⟨a, ha, hαa⟩ := (hCof.2.2 α).mp hαβ'
          rcases hβ.1.wellOrder.linear.compare x hx α hαβ' with he | hxa | hαx
          · exact ⟨a, (mem a).mpr ⟨ha, hαa⟩, (hZFC.1.eq_of_same_members x α he).symm ▸ hαa⟩
          · exact ⟨a, (mem a).mpr ⟨ha, hαa⟩, (hβ.1.mem (hCβ a ha)).transitive α hαa x hxa⟩
          · obtain_dep ⟨y, hy, hxy⟩ := (hCof.2.2 x).mp hx
            exact ⟨y, (mem y).mpr ⟨hy, (hβ.1.mem (hCβ y hy)).transitive x hxy α hαx⟩, hxy⟩
        · rintro ⟨y, hy, hxy⟩
          exact hβ.1.transitive y (hC'β y hy) x hxy
      obtain_dep ⟨j, hj⟩ := ZF.exists_inclusionInjection hZF I (fun x hx => ((mem x).mp hx).1)
      obtain_dep ⟨k, hk⟩ := hCc
      obtain_dep ⟨A, hAC, hA⟩ := ZF.cc_strict_cofinal_l I hZF hω hc' (ZF.exists_compositionInjection hZF I hj hk)
      have ha i ξ (hiξ : Entry_d M i ξ A) : M.MemberSubset α ξ :=
        (hβ.1.mem (hAC.mono_target_l I hC'β |>.output_mem_of_pairMember hiξ)).transitive.memberSubset
          ((mem ξ).mp (hAC.output_mem_of_pairMember hiξ)).2
      obtain_dep ⟨X, Q, q₀, hQ, hq₀, hpq₀, hv, hs⟩ := row_cl_thread_l hZFC hω h.1 hD hV hf hA hPast hB hR hp hpf ha
      obtain_dep ⟨F', G', hF', hG', _, hl⟩ := row_iteration_limit_l hZF hω hRule h hβ hD hV
      obtain_dep ⟨q, hq, hpre, hqf⟩ := row_cl_fuse_l hZFC hω h.1 hD hV hF' hG' h.2.1 hl hA hQ
        (fun _ _ hir => hf.1.output_mem_of_pairMember hir) hv hs
      obtain_dep ⟨ξ₀, _, hiξ₀⟩ := hAC.2.2 b (hQ.input_mem_of_pairMember hq₀)
      exact ⟨q, hq, hpq₀.comp_l (hpre b ξ₀ q₀ hiξ₀ hq₀) (ha b ξ₀ hiξ₀), hqf⟩
  · exact (KP.mem_irrefl_d (ZF.modelsKP hZF) β (hαβ β hβα)).elim

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_Limit

section _merged_1_Induction
/-! # 可数支撑闭迭代的内部超限归纳

实际原公式分离反例集。恒等、后继复合和任意极限的整链下界构造给出全部闭区间，
再从零前缀取得各阶段的可数闭性；不要求地模型外部良基或 ω 标准。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))

theorem row_cl_induction_l {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {ω δ F G b}
    (hω : M.IsOmega ω) (hRule : Row_rule_d I true ω φ ρ) (hCl : Row_cl_rule_d I ω φ ρ)
    (h : Row_iteration_d I true ω b φ ρ δ F G) : ∀ β, Row_cl_stage_d I ω F G β := by
  have same {α β B R D V} (he : α = β) (hB : Entry_d M α B F) (hR : Entry_d M α R G)
      (hD : Entry_d M β D F) (hV : Entry_d M β V G) : Row_cl_d I ω α B R D V := by
    subst β
    have heB := h.1.conditions.2.1.2 α B D hB hD
    have heR := h.1.relations.2.1.2 α R V hR hV
    subst D V
    exact row_cl_id_l hZFC.1 (KP.exists_pair (ZF.modelsKP hZF)) (h.1.stages α B R hB hR)
  let η : Env M 3 := ((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push F).push G
  let ψ : UnarySchema 3 := { code := closedₛ row_cl_stage_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have hψ β : ψ.denote η β ↔ Row_cl_stage_d I ω F G β := readₛ row_cl_stage_sat_l I hZFC.1 _ _ _ _ _
  intro β α B R D V hαβ hB hR hD hV
  apply (hψ β).mp ?_ α B R D V hαβ hB hR hD hV
  apply (h.1.conditions.1.mem ((h.1.conditions.2.2 β).mpr ⟨D, hD⟩)).induction (fun ξ => ψ.denote η ξ)
  · obtain_dep ⟨C, hC⟩ := ZF.separation_exists_d hZF ψ.neg η β
    exact ⟨C, fun ξ => by simpa only [schema_eval, UnarySchema.neg, Formula.satisfies_neg_iff] using hC ξ⟩
  · intro ξ hξ ih
    apply (hψ ξ).mpr
    rcases Structure.IsOrdinal.classify hZFC.1 hξ with hz | hs | hl
    · intro α B R D V hαξ hB hR hD hV
      exact same (hZFC.1.eq_of_same_members α ξ (fun x => iff_of_false (fun hx => hz x (hαξ x hx)) (hz x))) hB hR hD hV
    · obtain_dep ⟨γ, hγ, hξγ⟩ := hs
      have prev := (hψ γ).mp (ih γ hξγ.predecessor_mem)
      intro α B R D V hαξ hB hR hD hV
      have hαδ := (h.1.conditions.2.2 α).mpr ⟨B, hB⟩
      have hξδ := (h.1.conditions.2.2 ξ).mpr ⟨D, hD⟩
      have hγδ := h.1.conditions.1.transitive ξ hξδ γ hξγ.predecessor_mem
      rcases h.1.conditions.1.wellOrder.linear.compare α hαδ ξ hξδ with he | ha | hξα
      · exact same (hZFC.1.eq_of_same_members α ξ he) hB hR hD hV
      · have hαγ : M.MemberSubset α γ := by
          rcases (hξγ α).mp ha with ha | he
          · exact hγ.transitive.memberSubset ha
          · exact fun x hx => (he x).mp hx
        obtain_dep ⟨C, hC⟩ := (h.1.conditions.2.2 γ).mp hγδ
        obtain_dep ⟨T, hT⟩ := (h.1.relations.2.2 γ).mp hγδ
        exact row_cl_comp_l hZF hαγ (h.1.links γ ξ C T D V hC hT hD hV (fun x hx => (hξγ x).mpr (Or.inl hx)))
          (prev α B R C T hαγ hB hR hC hT) (row_iteration_cl_next_l hZFC hω hRule hCl h hξγ hC hT hD hV)
      · exact (KP.mem_irrefl_d (ZF.modelsKP hZF) ξ (hαξ ξ hξα)).elim
    · exact row_cl_limit_l hZFC hω hRule h hl (fun γ hγξ => (hψ γ).mp (ih γ hγξ))

/-- 真实可数闭名称规则的任意内部长度可数支撑迭代，全部阶段均可数闭。 -/
theorem row_iteration_closed_l {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {ω δ F G b}
    (hω : M.IsOmega ω) (hRule : Row_rule_d I true ω φ ρ) (hCl : Row_cl_rule_d I ω φ ρ)
    (h : Row_iteration_d I true ω b φ ρ δ F G) :
    ∀ β D V, Entry_d M β D F → Entry_d M β V G → Closed_d I D V D ω := by
  have all := row_cl_induction_l hZFC hω hRule hCl h
  intro β D V hD hV f hf
  have hβδ := (h.1.conditions.2.2 β).mpr ⟨D, hD⟩
  have hbδ := h.1.conditions.1.empty_mem_of_nonempty (ZF.modelsKP hZF) ⟨β, hβδ⟩ h.1.empty
  obtain_dep ⟨B, hB⟩ := (h.1.conditions.2.2 b).mp hbδ
  obtain_dep ⟨R, hR⟩ := (h.1.relations.2.2 b).mp hbδ
  have stage := h.1.stages b B R hB hR
  obtain_dep ⟨q, hq, _, hqf⟩ := all β b B R D V (fun x hx => (h.1.empty x hx).elim) hB hR hD hV f b hf stage.base (by
    intro i r a _ har
    have ha : ∀ v, ¬ M.mem v a := by
      intro v hv
      obtain_dep ⟨x, y, hxy⟩ := har.1 v hv
      exact h.1.empty x ((har.2 x y).mp ⟨v, hxy, hv⟩).1
    have he := hZFC.1.eq_of_same_members a b (fun v => iff_of_false (ha v) (h.1.empty v))
    exact he.symm ▸ stage.order.refl b stage.base)
  exact ⟨q, hq, fun he => KP.mem_irrefl_d (ZF.modelsKP hZF) D (he ▸ hq), hqf⟩

/-- 同时构造整个可数闭迭代及全部闭区间，调用者只需给出已实现的原公式规则。 -/
theorem row_iteration_closed_exists_l {n} {φ : BinarySchema (n+4)} {ρ : Env M n} {ω δ}
    (hω : M.IsOmega ω) (hδ : M.IsOrdinal δ) (hRule : Row_rule_d I true ω φ ρ) (hCl : Row_cl_rule_d I ω φ ρ) :
    ∃ b F G, Row_iteration_d I true ω b φ ρ δ F G ∧
      (∀ β, Row_cl_stage_d I ω F G β) ∧ ∀ β D V, Entry_d M β D F → Entry_d M β V G → Closed_d I D V D ω := by
  obtain_dep ⟨b, hb⟩ := KP.exists_empty (ZF.modelsKP hZF)
  obtain_dep ⟨F, G, h⟩ := row_iteration_l hZF hω hb hRule hδ
  exact_pack ⟨b, F, G, h, row_cl_induction_l hZFC hω hRule hCl h, row_iteration_closed_l hZFC hω hRule hCl h⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_Induction

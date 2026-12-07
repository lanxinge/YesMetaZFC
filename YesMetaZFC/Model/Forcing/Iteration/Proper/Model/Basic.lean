import YesMetaZFC.Model.Forcing.Proper.Name
import YesMetaZFC.Model.Forcing.Iteration.Stage.Basic
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.Model.Forcing.Iteration.Stage.System
import YesMetaZFC.SetTheory.CollectionChoice
import YesMetaZFC.Model.Forcing.Iteration.Proper.SuccessorGeneric
import YesMetaZFC.Model.Forcing.Iteration.Proper.Natural
import YesMetaZFC.Model.Forcing.Proper.Generic.Ground

section _merged_0_Witness
/-! # proper 后继的实际辅助见证

辅助码只保存同一个 N 必须包含的四个对象：顶名称、二步条件集、内部 ω 名称、
proper club 名称。名称库及其余装配见证由实际原公式量化，不加入新的存在前提。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

noncomputable def Row_pr_next_d (α B R b D V : M.Domain) : Prop := ∃ A T t, Name_d M B T ∧
  Forces_d M B R B (proper_exists_m .newest (.bound 1)) (ord_env_l M A T) b ∧ Row_next_d M α B R b A T t D V

set_predicate Row_pr_wit_d / row_pr_wit_m (α B R b D V t C w J) in M :=
  ⟪∃ A T W S X, name_pool_sat_l(B, A, t, W) ∧ two_step_sat_l(B, R, B, b, A, T, W, C, S) ∧
    row_repr_sat_l(α, t, C, S, D, V) ∧ pr_name_sat_l(B, R, B, b, A, T, w, X, J)⟫


set_predicate Row_pr_aux_d / row_pr_aux_m (α B R b D V x) in M :=
  ⟪∃ t C w J u v, kpair_sat_l(x, t, u) ∧ kpair_sat_l(u, C, v) ∧ kpair_sat_l(v, w, J) ∧
    row_pr_wit_sat_l(α, B, R, b, D, V, t, C, w, J)⟫


/-- 每个实际被迫 proper 的后继都产生一个辅助码；整个构造只在对象 ZFC 中选择。 -/
theorem row_pr_aux_exists_l (hZFC : M.Models ZFC) {α B R b D V}
    (h : Row_stage_d M α B R b) (hp : Row_pr_next_d (M := M) α B R b D V) : ∃ x, Row_pr_aux_d (M := M) α B R b D V x := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  obtain_dep ⟨A, T, t, hT, hPr, W, C, S, hW, hStep, hRep⟩ := hp
  have hA : Name_d M B A := ⟨W, hW.left, hStep.closed⟩
  obtain_dep ⟨w, X, J, hJ⟩ := pr_name_exists_l h.order hZFC hA hT h.base
    (fun he => KP.mem_irrefl_d (ZF.modelsKP hZF) B (he ▸ h.base)) hPr
  obtain_dep ⟨v, hv⟩ := I.total w J
  obtain_dep ⟨u, hu⟩ := I.total C v
  obtain_dep ⟨x, hx⟩ := I.total t u
  exact_pack ⟨x, t, C, w, J, u, v, hx, hu, hv, A, T, W, S, X, hW, hStep, hRep, hJ⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_Witness

section _merged_1_Family
/-! # 整个迭代共用的 proper 辅助图

图的定义域恰为后继阶段仍在系统内的索引。每个值保存该后继索引及实际辅助码，
整张图由对象收集与选择构造，不枚举外部序数，也不预设见证名称的秩界。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

set_predicate Row_pr_pick_d / row_pr_pick_m (F G b α x) in M :=
  ⟪∃ β B R D V y, Formula.satisfies_isSuccessor_iff(β, α) ∧ entry_sat_l(α, B, F) ∧ entry_sat_l(α, R, G) ∧
    entry_sat_l(β, D, F) ∧ entry_sat_l(β, V, G) ∧ kpair_sat_l(x, β, y) ∧
    row_pr_aux_sat_l(α, B, R, b, D, V, y)⟫


structure Row_pr_family_d (I : kpair_convention_l.Interpretation M) (δ F G b U : M.Domain) : Prop where
  function : M.IsSetFunction I U
  domain : ∀ α, (∃ x, Entry_d M α x U) ↔ ∃ β, M.mem β δ ∧ M.SuccessorOf β α
  picks : ∀ α x, Entry_d M α x U → Row_pr_pick_d F G b α x

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Row_pr_family_formula_d / row_pr_family_m (δ F G b U) in M using I satisfies row_pr_family_formula_l :=
  ⟪Formula.satisfies_isFunction_iff(U) ∧ (∀ x, (∃ y, entry_sat_l(x, y, U)) ↔ (∃ y, y ∈ δ ∧
    Formula.satisfies_isSuccessor_iff(y, x))) ∧ (∀ x y, entry_sat_l(x, y, U) →
    row_pr_pick_sat_l(F, G, b, x, y))⟫

theorem row_pr_family_sat_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M) {n}
    (ρ : Env M n) (δ F G b U : Term n) : Formula.satisfies ρ (row_pr_family_m δ F G b U) ↔
      Row_pr_family_d I (δ.eval ρ) (F.eval ρ) (G.eval ρ) (b.eval ρ) (U.eval ρ) := by
  simp only [row_pr_family_m, Formula.satisfies_conj_iff, Formula.satisfies_isFunction_iff I hE,
    Formula.satisfies_forall_iff, Formula.satisfies_iff_iff, Formula.satisfies_exists_iff, entry_sat_l M hE,
    Formula.satisfies_mem_iff, Formula.satisfies_isSuccessor_iff, Formula.satisfies_imp_iff,
    row_pr_pick_sat_l hE, Definitional.Term.eval_weaken]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.function, h.domain, h.picks⟩⟩

/-- 任意实际 proper 名称后继系统都有统一的内部辅助函数图。 -/
theorem row_pr_family_l (hZFC : M.Models ZFC) {δ F G b}
    (h : Row_system_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) δ F G b)
    (hn : ∀ α β D V, M.SuccessorOf β α → Entry_d M β D F → Entry_d M β V G →
      ∃ B R, Entry_d M α B F ∧ Entry_d M α R G ∧ Row_pr_next_d (M := M) α B R b D V) :
    ∃ U, Row_pr_family_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) δ F G b U := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  let θ : UnarySchema 1 := { code := closedₛ .existsE (.conj (.mem .newest (.bound 2)) (Formula.isSuccessor .newest (.bound 1))) }
  obtain_dep ⟨J, hJ⟩ := ZF.separation_exists_d hZF θ ⟨fun _ => δ, fun _ => δ⟩ δ
  have mem α : M.mem α J ↔ ∃ β, M.mem β δ ∧ M.SuccessorOf β α := by
    have ht : θ.denote (⟨fun _ => δ, fun _ => δ⟩ : Env M 1) α ↔ ∃ β, M.mem β δ ∧ M.SuccessorOf β α := by
      simp only [schema_eval, θ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_mem_iff, Formula.satisfies_isSuccessor_iff]
      rfl
    exact (hJ α).trans ((and_congr_right fun _ => ht).trans
      ⟨And.right, fun ⟨β, hβ, hβα⟩ => ⟨h.conditions.1.transitive β hβ α hβα.predecessor_mem, β, hβ, hβα⟩⟩)
  let ρ : Env M 3 := ((⟨fun _ => F, fun _ => F⟩ : Env M 1).push G).push b
  let φ : BinarySchema 3 := { code := closedₛ row_pr_pick_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have hφ α x : φ.denote ρ α x ↔ Row_pr_pick_d (M := M) F G b α x := readₛ row_pr_pick_sat_l hZF.1 _ _ _ _ _ _
  obtain_dep ⟨X, U, hU, hu⟩ := ZFC.collect_choice_l I hZFC φ ρ J (by
    intro α hα
    obtain_dep ⟨β, hβ, hβα⟩ := (mem α).mp hα
    obtain_dep ⟨D, hD⟩ := (h.conditions.2.2 β).mp hβ
    obtain_dep ⟨V, hV⟩ := (h.relations.2.2 β).mp hβ
    obtain_dep ⟨B, R, hB, hR, hp⟩ := hn α β D V hβα hD hV
    obtain_dep ⟨y, hy⟩ := row_pr_aux_exists_l hZFC (h.stages α B R hB hR) hp
    obtain_dep ⟨x, hx⟩ := I.total β y
    exact ⟨x, (hφ α x).mpr ⟨β, B, R, D, V, y, hβα, hB, hR, hD, hV, hx, hy⟩⟩)
  exact ⟨U, hU.1, fun α => (hU.2.1 α).symm.trans (mem α), fun α x hx => (hφ α x).mp (hu α x hx)⟩

/-- 实际阶段函数的单值性使所选辅助码同时适用于该后继的任意给定解码。 -/
theorem row_pr_pick_resolve_l (hE : Extensional M) {F G b α β B R D V x}
    (hF : ∀ i a b, Entry_d M i a F → Entry_d M i b F → a = b)
    (hG : ∀ i a b, Entry_d M i a G → Entry_d M i b G → a = b) (hβ : M.SuccessorOf β α)
    (hB : Entry_d M α B F) (hR : Entry_d M α R G) (hD : Entry_d M β D F) (hV : Entry_d M β V G)
    (hx : Row_pr_pick_d (M := M) F G b α x) : ∃ y, KPair_d M x β y ∧ Row_pr_aux_d (M := M) α B R b D V y := by
  obtain_dep ⟨β', B', R', D', V', y, hβ', hB', hR', hD', hV', hxy, hy⟩ := hx
  have hb := hE.eq_of_same_members β' β (fun t => (hβ' t).trans (hβ t).symm)
  subst β'
  have hBB := hF α B' B hB' hB
  have hRR := hG α R' R hR' hR
  have hDD := hF β D' D hD' hD
  have hVV := hG β V' V hV' hV
  subst B'; subst R'; subst D'; subst V'
  exact ⟨y, hxy, hy⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_Family

section _merged_2_Basic
/-! # 全部 proper 后继共用的内部初等模型

将实际辅助图加入可数种子。函数求值与有序对坐标闭包自动把每个成员阶段的
后继索引和必要名称取回同一个 N，再直接调用已证明的名称后继迭代引理。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))

/-- 辅助图属于 N 即足以统一取得其全部成员阶段的相邻后继迭代引理。 -/
theorem row_pr_family_pil_l {ω δ F G b U χ H N w v}
    (h : Row_system_d I δ F G b) (hU : Row_pr_family_d I δ F G b U)
    (hN : Hsub_d I ω χ H N) (hLift : Hlift_d M ω δ F G b χ H N w v)
    (hFN : M.mem F N) (hGN : M.mem G N) (hUN : M.mem U N) :
    ∀ α β B R D V, M.mem α N → M.SuccessorOf β α → Entry_d M α B F → Entry_d M α R G →
      Entry_d M β D F → Entry_d M β V G → Row_pil_d I α B R b D V N := by
  obtain_dep ⟨hω, hχ, hωχ, hH, _, c, J, d, S, hM, hSub, hElem⟩ := hN
  have htr := ZF.h_transitive_l I hZF hH
  intro α β B R D V hαN hβ hB hR hD hV
  have hαδ := (h.conditions.2.2 α).mpr ⟨B, hB⟩
  have hβδ := (h.conditions.2.2 β).mpr ⟨D, hD⟩
  obtain_dep ⟨x, hx⟩ := (hU.domain α).mpr ⟨β, hβδ, hβ⟩
  have hxN := selem_entry_value_l I hM.2 htr hZF hω hSub hElem hUN hαN hU.function.2 hx
  obtain_dep ⟨y, hxy, hy⟩ := row_pr_pick_resolve_l hZF.1 h.conditions.2.1.2 h.relations.2.1.2 hβ hB hR hD hV (hU.picks α x hx)
  obtain ⟨hβN, hyN⟩ := selem_kpair_coords_l I hZF hω htr hM.2 hSub hElem hxN hxy
  obtain_dep ⟨t, C, w', J', u, v', hyt, hu, hv, A, T, W, Q, X, hPool, hStep, hRep, hPr⟩ := hy
  obtain_dep ⟨htN, huN⟩ := selem_kpair_coords_l I hZF hω htr hM.2 hSub hElem hyN hyt
  obtain_dep ⟨hCN, hvN⟩ := selem_kpair_coords_l I hZF hω htr hM.2 hSub hElem huN hu
  obtain_dep ⟨hwN, hJN⟩ := selem_kpair_coords_l I hZF hω htr hM.2 hSub hElem hvN hv
  have hDN := selem_entry_value_l I hM.2 htr hZF hω hSub hElem hFN hβN h.conditions.2.1.2 hD
  exact row_step_pil_l hZFC hω hχ hωχ hH hM.2 hSub hElem hLift h.conditions.2.1 h.relations.2.1
    hFN hGN hαδ hαN hB hR htN hCN hDN (h.stages α B R hB hR) hStep hPool hRep
    (h.stages β D V hD hV).order (h.links α β B R D V hB hR hD hV (fun i hi => (hβ i).mpr (Or.inl hi))) hPr hwN hJN

/-- 从真实 proper 后继和种子一次构造共同 N、相邻区间及全部内部有限区间。 -/
theorem row_pr_prepare_l {ω δ F G b A U} (hω : M.IsOmega ω) (h : Row_system_d I δ F G b)
    (hU : Row_pr_family_d I δ F G b U)
    (ha : M.CardinalLessOrEqual I A ω) :
    ∃ U χ H N w v J, Row_pr_family_d I δ F G b U ∧ Hsub_d I ω χ H N ∧ M.MemberSubset A N ∧
      M.mem ω N ∧ M.mem F N ∧ M.mem G N ∧ M.mem δ N ∧ M.mem b N ∧ M.mem U N ∧ M.mem J N ∧
      Hlift_d M ω δ F G b χ H N w v ∧ Check_graph_d M b J ∧
      (∀ i P, Entry_d M i P F → ∃ t, Entry_d M P t J) ∧
      (∀ α β B R D V, M.mem α N → M.SuccessorOf β α → Entry_d M α B F → Entry_d M α R G →
        Entry_d M β D F → Entry_d M β V G → Row_pil_d I α B R b D V N) ∧
      ∀ i, M.mem i ω → Row_pil_stage_d I F G b N i := by
  obtain ⟨A₀, hA₀⟩ := KP.exists_insert (ZF.modelsKP hZF) A ω
  obtain ⟨A₁, hA₁⟩ := KP.exists_insert (ZF.modelsKP hZF) A₀ U
  obtain_dep ⟨χ, H, N, w, v, J, hN, hA, hFN, hGN, hδN, hbN, hJN, hLift, hJ, hCheck⟩ :=
    ng_family_ground_l (δ := δ) (b := b) hZFC hω h.conditions.2.1 h.relations.2.1
      (ZF.countable_insert_l I hZF hω (ZF.countable_insert_l I hZF hω ha hA₀) hA₁)
  have hAN a (ha : M.mem a A) : M.mem a N := hA a ((hA₁ a).mpr (Or.inl ((hA₀ a).mpr (Or.inl ha))))
  have hωN := hA ω ((hA₁ ω).mpr (Or.inl ((hA₀ ω).mpr (Or.inr rfl))))
  have hUN := hA U ((hA₁ U).mpr (Or.inr rfl))
  have hStep := row_pr_family_pil_l hZFC h hU hN hLift hFN hGN hUN
  have hN' := hN
  obtain_dep ⟨_, hχ, _, hH, _, c, T, d, S, hM, hSub, hElem⟩ := hN'
  have hNat := row_pil_nat_l hZF hω hχ.isLimitOrdinal hH hM.2 hSub hElem hωN h hStep
  exact_pack ⟨U, χ, H, N, w, v, J, hU, hN, hAN, hωN, hFN, hGN, hδN, hbN, hUN, hJN, hLift, hJ, hCheck,
    hStep, hNat⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_2_Basic

import YesMetaZFC.Model.Forcing.Iteration.Proper.Prefix.Comparison
import YesMetaZFC.Model.Forcing.Iteration.Proper.Lemma
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.Model.Forcing.Iteration.Proper.Natural
import YesMetaZFC.Model.SetTheory.ClassChoice

section _merged_0_Syntax
/-! # 变动主前缀与商名称的内部递归状态

状态只编码当前条件和当前商名称。一步保留精确前缀，选择指定稠密集中的名称，
并记录在下一阶段的实际比较；全部不变量均有原公式，可用于模型内部的归纳与选择。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Row_pr_state_d / row_pr_state_m (α B R b D N x) in M using I :=
  ⟪∃ p τ K, kpair_sat_l(x, p, τ) ∧ mstr_sat_l(B, R, B, N, p) ∧ name_sat_l(B, τ) ∧
    row_quot_sat_l(α, B, b, D, N, K) ∧ mem_force_sat_l(B, R, B, p, τ, K)⟫


variable (I : kpair_convention_l.Interpretation M) in
set_predicate Row_pr_move_d / row_pr_move_m (α B R b D V N β T E x y) in M using I :=
  ⟪∃ p τ q σ K ν η, kpair_sat_l(x, p, τ) ∧ kpair_sat_l(y, q, σ) ∧ Formula.satisfies_isRestriction_iff(p, q, α) ∧
    name_sat_l(B, σ) ∧ row_quot_sat_l(α, B, b, D, N, K) ∧ check_sat_l(b, V, ν) ∧ check_sat_l(b, E, η) ∧
    mem_force_sat_l(B, R, B, p, σ, K) ∧ mem_force_sat_l(B, R, B, p, σ, η) ∧
    rel_force_sat_l(B, R, B, ν, p, σ, τ) ∧ row_cut_lower_sat_l(α, B, R, b, D, N, σ, p, β, T, q)⟫


variable (I : kpair_convention_l.Interpretation M) in
set_predicate Row_pr_thread_d / row_pr_thread_m (F G b D N A i x) in M using I :=
  ⟪∃ α B R, entry_sat_l(i, α, A) ∧ entry_sat_l(α, B, F) ∧ entry_sat_l(α, R, G) ∧
    row_pr_state_sat_l(α, B, R, b, D, N, x)⟫


variable (I : kpair_convention_l.Interpretation M) in
set_predicate Row_pr_advance_d / row_pr_advance_m (F G b D V N A E i x y) in M using I :=
  ⟪∃ j α B R β C T U, Formula.satisfies_isSuccessor_iff(j, i) ∧ entry_sat_l(i, α, A) ∧ entry_sat_l(j, β, A) ∧
    entry_sat_l(α, B, F) ∧ entry_sat_l(α, R, G) ∧ entry_sat_l(β, C, F) ∧ entry_sat_l(β, T, G) ∧
    entry_sat_l(i, U, E) ∧ row_pr_move_sat_l(α, B, R, b, D, V, N, β, T, U, x, y)⟫


end YesMetaZFC.Model.Forcing.Internal
end _merged_0_Syntax

section _merged_1_Step
/-! # 指定稠密集的变动前缀递归步

从真实主条件与商名称出发，先在原前缀选择稠密加强名称，再投影到下一阶段。
已证明区间的迭代引理给出新主前缀；商换段和逐阶段比较同时得到实际证明。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))

theorem row_pr_move_l {ω χ H c J d N S α B R b β C T D V E x}
    (hω : M.IsOmega ω) (hχ : M.IsLimitOrdinal χ) (hH : H_d I χ H)
    (hJ : ∀ u v, M.PairMember I u v J ↔ M.mem u H ∧ M.mem v H ∧ M.mem u v)
    (hSub : Ssub_d I c d H J N S) (hElem : Selem_d I ω c d)
    (hβN : M.mem β N) (hαβ : M.MemberSubset α β)
    (hB : M.mem B N) (hR : M.mem R N) (hD : M.mem D N) (hV : M.mem V N) (hE : M.mem E N)
    (h : Row_stage_d M α B R b) (L : Cond_order_d M C T C) (O : Cond_order_d M D V D)
    (k : Row_link_d I α B R C T) (l : Row_link_d I β C T D V)
    (hP : Row_pil_d I α B R b C T N) (hd : Dense_set_d M D V D E)
    (hx : Row_pr_state_d I α B R b D N x) :
    ∃ y, Row_pr_state_d I β C T b D N y ∧ Row_pr_move_d I α B R b D V N β T E x y := by
  obtain_dep ⟨p, τ, K, hx, hm, hτ, hK, hτK⟩ := hx
  have kl := row_link_comp_l hZF O hαβ k l
  obtain_dep ⟨σ, ν, η, hσ, hν, hη, hσK, hση, hστ⟩ :=
    row_dense_name_l hZFC hω hχ hH hJ hSub hElem hB hR hD hV hE h O kl hd hm hK hτ hτK
  obtain_dep ⟨ρ, K', f, F, hρ, hK', hf, hF, happ, hρK, hσρ⟩ :=
    row_project_name_l hZF hω hχ hH hJ hSub hElem hβN hαβ h l hK hσ hσK
  obtain_dep ⟨q, hq, hpq, hqm, hl⟩ := hP ρ p K' hK' hρ hρK hm
  obtain ⟨γ, hγ⟩ := gname_exists_l hZF (k.mem b h.base)
  have hργ := row_quot_accept_l hZF h.order L k hρ hq hpq hK' hρK hγ hl
  obtain_dep ⟨K'', hK'', hσ', hσK'⟩ := row_quot_transfer_l hZF h L k hq hpq hf hF hK hσ hρ hσK hσρ hγ hργ
  obtain_dep ⟨y, hy⟩ := (I).total q σ
  exact_pack ⟨y, ⟨q, σ, K'', hy, hqm, hσ', hK'', hσK'⟩,
    p, τ, q, σ, K, ν, η, hx, hy, hpq, hσ, hK, hν, hη, hσK, hση, hστ,
    row_cut_project_l hZF hω hχ hH hJ hSub hElem hβN hαβ h hf happ hl⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_Step

section _merged_2_Basic
/-! # 变动主前缀与稠密名称的实际内部 ω 序列

原状态公式直接输入类上带指标依赖选择。每一转移的存在性由稠密名称、实际
投影和已证明的较短区间给出；返回的序列是模型内集合，覆盖非标准内部指标。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))

theorem row_pr_thread_l {ω χ H c J d N S δ F G b β D V A Z E x}
    (hω : M.IsOmega ω) (hχ : M.IsLimitOrdinal χ) (hH : H_d I χ H)
    (hJ : ∀ u v, M.PairMember I u v J ↔ M.mem u H ∧ M.mem v H ∧ M.mem u v)
    (hSub : Ssub_d I c d H J N S) (hElem : Selem_d I ω c d)
    (h : Row_system_d I δ F G b) (hD : Entry_d M β D F) (hV : Entry_d M β V G)
    (hFN : M.mem F N) (hGN : M.mem G N) (hDN : M.mem D N) (hVN : M.mem V N)
    (hA : M.IsSetFunctionFromTo I A ω Z)
    (hi : ∀ i α, Entry_d M i α A → M.mem α N ∧ M.mem α β)
    (hm : Cc_increasing_d I A)
    (hP : ∀ i α, Entry_d M i α A → Row_pil_stage_d I F G b N α)
    (hE : M.IsSetFunctionFromTo I E ω N)
    (hd : ∀ i U, Entry_d M i U E → Dense_set_d M D V D U)
    (hx : Row_pr_thread_d I F G b D N A b x) :
    ∃ X Q, M.IsSetFunctionFromTo I Q ω X ∧ Entry_d M b x Q ∧
      (∀ i y, Entry_d M i y Q → Row_pr_thread_d I F G b D N A i y) ∧
      ∀ i j y z, M.SuccessorOf j i → Entry_d M i y Q → Entry_d M j z Q →
        Row_pr_advance_d I F G b D V N A E i y z := by
  let ρ : Env M 8 := ⟨Fin.cases F (Fin.cases G (Fin.cases b (Fin.cases D
    (Fin.cases V (Fin.cases N (Fin.cases A (fun _ => E))))))), fun _ => b⟩
  let θ : BinarySchema 8 := {
    code := closedₛ row_pr_thread_m (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 7) (.bound 8) (.bound 1) .newest }
  let φ : UnarySchema 10 := {
    code := closedₛ row_pr_advance_m (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 2) (.bound 1) .newest }
  have hθ i y : θ.denote ρ i y ↔ Row_pr_thread_d I F G b D N A i y :=
    readₛ row_pr_thread_sat_l I hZFC.1 _ _ _ _ _ _ _ _ _
  have hφ i y z : φ.denote ((ρ.push i).push y) z ↔ Row_pr_advance_d I F G b D V N A E i y z :=
    readₛ row_pr_advance_sat_l I hZFC.1 _ _ _ _ _ _ _ _ _ _ _ _
  have hβ := h.conditions.1.mem ((h.conditions.2.2 β).mpr ⟨D, hD⟩)
  have htr := ZF.h_transitive_l I hZF hH
  obtain_dep ⟨X, Q, hQ, hz, hv, hs⟩ := ZFC.class_indexed_choice_l I hZFC θ φ ρ hω h.empty ((hθ b x).mpr hx) (by
    intro i j y hiω hj hy
    obtain_dep ⟨α, B, R, hiα, hB, hR, hy⟩ := (hθ i y).mp hy
    obtain_dep ⟨j', hj', hjω⟩ := hω.1.2 i hiω
    have he := hZFC.1.eq_of_same_members j' j (fun t => (hj' t).trans (hj t).symm)
    have hjω := he ▸ hjω
    obtain_dep ⟨γ, _, hjγ⟩ := hA.2.2 j hjω
    have hγδ := h.conditions.1.transitive β ((h.conditions.2.2 β).mpr ⟨D, hD⟩) γ (hi j γ hjγ).2
    obtain_dep ⟨C, hC⟩ := (h.conditions.2.2 γ).mp hγδ
    obtain_dep ⟨T, hT⟩ := (h.relations.2.2 γ).mp hγδ
    obtain_dep ⟨U, hUN, hiU⟩ := hE.2.2 i hiω
    have hαγ := hm i j α γ hj.predecessor_mem hiα hjγ
    have hBN := selem_entry_value_l I hJ htr hZF hω hSub hElem hFN (hi i α hiα).1 h.conditions.2.1.2 hB
    have hRN := selem_entry_value_l I hJ htr hZF hω hSub hElem hGN (hi i α hiα).1 h.relations.2.1.2 hR
    obtain_dep ⟨z, hz, hm⟩ := row_pr_move_l hZFC hω hχ hH hJ hSub hElem (hi j γ hjγ).1 hαγ
      hBN hRN hDN hVN hUN (h.stages α B R hB hR) (h.stages γ C T hC hT).order
      (h.stages β D V hD hV).order (h.links α γ B R C T hB hR hC hT hαγ)
      (h.links γ β C T D V hC hT hD hV (hβ.transitive.memberSubset (hi j γ hjγ).2))
      (hP j γ hjγ α B R C T (hi i α hiα).1 hαγ hB hR hC hT) (hd i U hiU) hy
    exact ⟨z, (hθ j z).mpr ⟨γ, C, T, hjγ, hC, hT, hz⟩,
      (hφ i y z).mpr ⟨j, α, B, R, γ, C, T, U, hj, hiα, hjγ, hB, hR, hC, hT, hiU, hm⟩⟩)
  exact_pack ⟨X, Q, hQ, hz, fun i y hy => (hθ i y).mp (hv i y hy),
    fun i j y z hj hy hz => (hφ i y z).mp (hs i j y z hj hy hz)⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_2_Basic

section _merged_3_Coherence
/-! # 内部递归序列的全部前缀一致性

相邻限制等式通过原公式的内部 ω 归纳传播到任意两个指标。即使阶段指标重复，
条件也完全相等，故可以按阶段重新编号为已有融合定理所需的前缀族。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

theorem row_pr_coherent_l {ω δ F G b D V N A Z E X Q}
    (hω : M.IsOmega ω) (h : Row_system_d I δ F G b)
    (hA : M.IsSetFunctionFromTo I A ω Z) (hm : Cc_increasing_d I A)
    (hQ : M.IsSetFunctionFromTo I Q ω X)
    (hv : ∀ i y, Entry_d M i y Q → Row_pr_thread_d I F G b D N A i y)
    (hs : ∀ i j y z, M.SuccessorOf j i → Entry_d M i y Q → Entry_d M j z Q →
      Row_pr_advance_d I F G b D V N A E i y z) :
    ∀ i j x y α β p τ q σ, Entry_d M i x Q → Entry_d M j y Q →
      Entry_d M i α A → Entry_d M j β A → KPair_d M x p τ → KPair_d M y q σ →
      M.MemberSubset α β → M.IsRestrictionOf I p q α := by
  have rows i x α p τ (hx : Entry_d M i x Q) (hα : Entry_d M i α A) (hp : KPair_d M x p τ) : Row_d M α p := by
    obtain_dep ⟨β, B, R, hβ, hB, hR, q, σ, K, hq, hqm, _⟩ := hv i x hx
    have he := hA.1.2 i β α hβ hα
    obtain_dep ⟨hep, _⟩ := kpair_injective_l M hq hp
    exact he ▸ hep ▸ (h.stages β B R hB hR).rows q hqm.1
  have self {α β p} (hp : Row_d M α p) (hαβ : M.MemberSubset α β) : M.IsRestrictionOf I p p β :=
    ⟨hp.graph, fun k t => ⟨fun hk => ⟨hαβ k (hp.domain k t hk), hk⟩, And.right⟩⟩
  have earlier i x α p τ (hx : Entry_d M i x Q) (hα : Entry_d M i α A) (hp : KPair_d M x p τ) :
      ∀ j, M.mem j ω → ∀ y β q σ, Entry_d M j y Q → Entry_d M j β A → KPair_d M y q σ →
        M.mem i j → M.IsRestrictionOf I p q α := by
    let ρ : Env M 5 := ((((⟨fun _ => i, fun _ => i⟩ : Env M 1).push α).push p).push A).push Q
    let φ : UnarySchema 5 := {
      code := closedₛ .forallE (.forallE (.forallE (.forallE
        (.imp (entry_m (.bound 4) (.bound 3) (.bound 5))
          (.imp (entry_m (.bound 4) (.bound 2) (.bound 6))
            (.imp (kpair_m (.bound 3) (.bound 1) .newest) (.imp (.mem (.bound 9) (.bound 4))
              (Formula.isRestriction kpair_convention_l (.bound 7) (.bound 1) (.bound 8))))))))) }
    have hφ j : φ.denote ρ j ↔ ∀ y β q σ, Entry_d M j y Q → Entry_d M j β A → KPair_d M y q σ →
        M.mem i j → M.IsRestrictionOf I p q α := by
      simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
        entry_sat_l M hZF.1, kpair_sat_l M hZF.1, Formula.satisfies_mem_iff, Formula.satisfies_isRestriction_iff I]
      rfl
    apply hω.induction (fun j => ∀ y β q σ, Entry_d M j y Q → Entry_d M j β A → KPair_d M y q σ →
      M.mem i j → M.IsRestrictionOf I p q α)
    · obtain_dep ⟨C, hC⟩ := ZF.separation_exists_d hZF φ ρ ω
      exact ⟨C, fun j => (hC j).trans (and_congr_right fun _ => hφ j)⟩
    · exact fun e he _ _ _ _ _ _ _ hij => (he i hij).elim
    · intro j hj ih k hk y β q σ hy hβ hq hik
      obtain_dep ⟨z, _, hz⟩ := hQ.2.2 j hj
      obtain_dep ⟨γ, B, R, hγ, _, _, r, η, K, hr, _⟩ := hv j z hz
      obtain_dep ⟨k', γ', B', R', β', C', T', U, hk', hγ', hβ', _, _, _, _, _, hmove⟩ := hs j k z y hk hz hy
      have hek := hZF.1.eq_of_same_members k' k (fun t => (hk' t).trans (hk t).symm)
      subst k'
      have heγ := hA.1.2 j γ' γ hγ' hγ
      have heβ := hA.1.2 k β' β hβ' hβ
      subst γ'; subst β'
      obtain_dep ⟨r', η', q', σ', _, _, _, hr', hq', hpre, _⟩ := hmove
      obtain_dep ⟨her, _⟩ := kpair_injective_l M hr' hr
      obtain_dep ⟨heq, _⟩ := kpair_injective_l M hq' hq
      subst r'; subst q'
      rcases (hk i).mp hik with hij | heij
      · exact (ih z γ r η hz hγ hr hij).comp_l hpre (hm i j α γ hij hα hγ)
      · have heij := hZF.1.eq_of_same_members i j heij
        subst j
        have hez := hQ.1.2 i x z hx hz
        have heγ := hA.1.2 i γ α hγ hα
        have her := (kpair_injective_l M (hez.symm ▸ hr) hp).1
        exact heγ ▸ her ▸ hpre
  intro i j x y α β p τ q σ hx hy hα hβ hp hq hαβ
  have hi := hQ.input_mem_of_pairMember hx
  have hj := hQ.input_mem_of_pairMember hy
  rcases (hω.isOrdinal (ZF.modelsKP hZF)).wellOrder.linear.compare i hi j hj with he | hij | hji
  · have heij := hZF.1.eq_of_same_members i j he
    subst j
    have hexy := hQ.1.2 i x y hx hy
    have hepq := (kpair_injective_l M (hexy ▸ hp) hq).1
    exact hepq ▸ self (rows i x α p τ hx hα hp) (fun _ h => h)
  · exact earlier i x α p τ hx hα hp j hj y β q σ hy hβ hq hij
  · have hqp := earlier j y β q σ hy hβ hq i hi x α p τ hx hα hp hji
    have hepq := hqp.eq hZF.1 (self (rows i x α p τ hx hα hp) hαβ)
    exact hepq.symm ▸ self (rows i x α p τ hx hα hp) (fun _ h => h)

end YesMetaZFC.Model.Forcing.Internal
end _merged_3_Coherence

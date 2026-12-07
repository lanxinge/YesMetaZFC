import YesMetaZFC.Model.Forcing.Iteration.Closed.Successor
import YesMetaZFC.Model.Forcing.Iteration.Names.ProjectionName
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 保留指定前缀的可数闭区间

区间性质量化真实内部下降链及共同旧前缀，返回精确保留该前缀的整链下界。
限制函数图给出链投影；恒等、相邻后继与区间复合均直接构造实际见证。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Row_chain_lower_d / row_chain_lower_m (α R f p) in M using I :=
  ⟪∀ i r a, entry_sat_l(i, r, f) → Formula.satisfies_isRestriction_iff(a, r, α) → entry_sat_l(p, a, R)⟫


variable (I : kpair_convention_l.Interpretation M) in
set_predicate Row_cl_d / row_cl_m (ω α B R D V) in M using I :=
  ⟪∀ f p, chain_sat_l(D, V, D, ω, f) → p ∈ B → row_chain_lower_sat_l(α, R, f, p) → (∃ q, q ∈ D ∧
    Formula.satisfies_isRestriction_iff(p, q, α) ∧ (∀ i r, entry_sat_l(i, r, f) → entry_sat_l(q, r, V)))⟫


variable (I : kpair_convention_l.Interpretation M) in
set_predicate Row_cl_stage_d / row_cl_stage_m (ω F G β) in M using I :=
  ⟪∀ α B R D V, α ⊆ β → entry_sat_l(α, B, F) → entry_sat_l(α, R, G) → entry_sat_l(β, D, F) →
    entry_sat_l(β, V, G) → row_cl_sat_l(ω, α, B, R, D, V)⟫


variable (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

/-- 下降链沿原阶段限制投影，输出逐项限制方程和实际下降性。 -/
theorem row_chain_project_l {α B R D V ω f} (k : Row_link_d I α B R D V) (hf : Chain_d I D V D ω f) :
    ∃ g, Chain_d I B R B ω g ∧ ∀ i a, Entry_d M i a g ↔ ∃ r, Entry_d M i r f ∧ M.IsRestrictionOf I a r α := by
  obtain_dep ⟨P, hP⟩ := row_proj_exists_l hZF k
  obtain_dep ⟨g, hg, hGraph⟩ := ZF.exists_compositionFunction hZF I hf.1 hP.1
  have edge i a : Entry_d M i a g ↔ ∃ r, Entry_d M i r f ∧ M.IsRestrictionOf I a r α := by
    change (M.PairMember I i a g ↔ _)
    rw [hGraph i a]
    exact ⟨fun ⟨_, r, hir, hra⟩ => ⟨r, hir, ((hP.2 r a).mp hra).2⟩,
      fun ⟨r, hir, hra⟩ => ⟨hf.1.input_mem_of_pairMember hir, r, hir,
        (hP.2 r a).mpr ⟨hf.1.output_mem_of_pairMember hir, hra⟩⟩⟩
  refine ⟨g, ⟨hg, fun i a hia he => KP.mem_irrefl_d (ZF.modelsKP hZF) B (he ▸ hg.output_mem_of_pairMember hia),
    fun i j a b hij hia hjb => ?_⟩, edge⟩
  obtain_dep ⟨r, hir, har⟩ := (edge i a).mp hia
  obtain_dep ⟨s, hjs, hbs⟩ := (edge j b).mp hjb
  exact k.mono s r b a (hf.1.output_mem_of_pairMember hjs) (hf.1.output_mem_of_pairMember hir)
    hbs har (hf.2.2 i j r s hij hir hjs)

omit hZF in
theorem row_cl_id_l (hE : Extensional M) (hP : ∀ a b, ∃ p, Pair_d M p a b) {ω α B R b}
    (h : Row_stage_d M α B R b) : Row_cl_d (kpair_interpretation_l M hE hP) ω α B R B R := by
  have self p (hp : M.mem p B) : M.IsRestrictionOf (kpair_interpretation_l M hE hP) p p α :=
    ⟨(h.rows p hp).graph, fun i s => ⟨fun his => ⟨(h.rows p hp).domain i s his, his⟩, And.right⟩⟩
  exact fun f p hf hp hpf => ⟨p, hp, self p hp, fun i r hir => hpf i r r hir (self r (hf.1.output_mem_of_pairMember hir))⟩

/-- 在较短闭区间内构造下界，同时保存对原长链的全部前缀比较。 -/
theorem row_cl_project_l {ω α β B R C S D V f p} (hαβ : M.MemberSubset α β)
    (k : Row_link_d I β C S D V) (h₁ : Row_cl_d I ω α B R C S)
    (hf : Chain_d I D V D ω f) (hp : M.mem p B) (hpf : Row_chain_lower_d I α R f p) :
    ∃ a, M.mem a C ∧ M.IsRestrictionOf I p a α ∧ Row_chain_lower_d I β S f a := by
  obtain_dep ⟨g, hg, he⟩ := row_chain_project_l hZF k hf
  obtain_dep ⟨a, ha, hpa, hag⟩ := h₁ g p hg hp (fun i r b hir hbr => by
    obtain_dep ⟨s, his, hrs⟩ := (he i r).mp hir
    exact hpf i s b his (hbr.comp_l hrs hαβ))
  exact ⟨a, ha, hpa, fun i r b hir hbr => hag i b ((he i b).mpr ⟨r, hir, hbr⟩)⟩

/-- 两段保留前缀的闭区间复合；中间链由实际投影图生成。 -/
theorem row_cl_comp_l {ω α β B R C S D V} (hαβ : M.MemberSubset α β)
    (k : Row_link_d I β C S D V) (h₁ : Row_cl_d I ω α B R C S) (h₂ : Row_cl_d I ω β C S D V) :
    Row_cl_d I ω α B R D V := by
  intro f p hf hp hpf
  obtain_dep ⟨a, ha, hpa, hpf'⟩ := row_cl_project_l hZF hαβ k h₁ hf hp hpf
  obtain_dep ⟨q, hq, haq, hqf⟩ := h₂ f a hf ha hpf'
  exact ⟨q, hq, hpa.comp_l haq hαβ, hqf⟩

omit hZF in
/-- 已构造的名称后继是完整的闭区间；不要求先给首阶段闭性。 -/
theorem row_cl_next_l (hZFC : M.Models ZFC) {ω α B R b A T t D V w}
    (h : Row_stage_d M α B R b) (hNext : Row_next_d M α B R b A T t D V)
    (L : Cond_order_d M D V D) (hT : Name_d M B T) (hω : M.IsOmega ω) (hw : Check_d M b ω w)
    (hc : Forces_d M B R B (closed_m (.bound 1) .newest (.bound 1) (.bound 2))
      (((⟨fun _ => w, fun _ => w⟩ : Env M 1).push A).push T) b) :
    Row_cl_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω α B R D V := by
  have hZF := ZFC.models_zf_l hZFC
  obtain_dep ⟨W, C, S, hW, hs, hk⟩ := hNext
  have hA : Name_d M B A := ⟨W, hs.root, hs.closed⟩
  have hwN := check_name_l M (check_range_l M hZF) h.base hw
  have hn : ∀ a : Term 3, Name_d M B
      (a.eval (((⟨fun _ => w, fun _ => w⟩ : Env M 1).push A).push T)) := by
    intro a
    cases a with
    | free _ => exact hwN
    | bound i => exact Fin.cases hT (Fin.cases hA (fun _ => hwN)) i
  intro f p hf hp hpf
  have hp' := below_refl_l h.order hp (fun he => KP.mem_irrefl_d (ZF.modelsKP hZF) B (he ▸ hp))
  exact row_next_chain_bound_l hZFC h ⟨W, C, S, hW, hs, hk⟩ L hT hω hw hf hp hpf
    ((forces_regular_l h.order hZF _ _ hn).1 b p h.base ⟨hp, hp'.2.1, h.top p hp⟩ hc)

end YesMetaZFC.Model.Forcing.Internal

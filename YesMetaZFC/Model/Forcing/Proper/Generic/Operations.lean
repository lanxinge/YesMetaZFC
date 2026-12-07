import YesMetaZFC.Model.Forcing.Names.SequenceForcing
import YesMetaZFC.Model.Forcing.Proper.Master.Basic
import YesMetaZFC.Model.Forcing.Truth.OrderCongruence
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.SetTheory.Card.FiniteSequenceEnd
import YesMetaZFC.SetTheory.FinitaryClub

section _merged_0_Rule
/-! # 对内部公式标签及有限名称列统一构造判定集

标签为 (公式码,变量号)，两者用规范名称传入；参数列由唯一的函数图名称传入。
见证限定在给定的实际地集合 X 中，判定集始终是 B 的子集。正文是固定原公式，
可取内部满足关系的统一定义，而标签和参数长度均不限制为外部标准值。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

variable (hE : Extensional M) {n : Nat} (φ : UnarySchema (n+3)) in
set_predicate Ng_rule_d / ng_rule_m (ρ:assign[n] B R z b l f p t) in M using hE :=
  ⟪name_sat_l(B, t) ∧ ∃ a i c d s, kpair_sat_l(l, a, i) ∧ check_sat_l(b, a, c) ∧
    check_sat_l(b, i, d) ∧ nseq_sat_l(B, b, f, s) ∧
    force_at_sat_l[φ.code.erase] (consₛ(t, consₛ(s, consₛ(d, consₛ(c, ρ)))), B, R, z, p)⟫

theorem ng_rule_decode_l (hZF : M.Models ZF) {n} (φ : UnarySchema (n+3)) (ρ : Env M n)
    {B R z b l f p t a i c d s} (hl : KPair_d M l a i)
    (hc : Check_d M b a c) (hd : Check_d M b i d) (hs : Nseq_d M B b f s) :
    Ng_rule_d φ ρ B R z b l f p t ↔ Name_d M B t ∧
      Forces_d M B R z φ.code.erase ((((ρ.push c).push d).push s).push t) p := by
  have row : (⟨Surface.sp_cons t (Surface.sp_cons s (Surface.sp_cons d (Surface.sp_cons c ρ.bound))),
      ρ.free⟩ : Env M (n+4)) = (((ρ.push c).push d).push s).push t := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))), rfl⟩
  rw [← row]
  constructor
  · rintro ⟨ht, a', i', c', d', s', hl', hc', hd', hs', hp⟩
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hl' hl
    have hcc := check_unique_l M hZF.1 (check_ind_l M hZF) b a' c' c hc' hc
    have hdd := check_unique_l M hZF.1 (check_ind_l M hZF) b i' d' d hd' hd
    have hss := nseq_unique_l M hZF.1 hs' hs
    subst c' d' s'
    exact ⟨ht, hp⟩
  · exact fun ⟨ht, hp⟩ => ⟨ht, a, i, c, d, s, hl, hc, hd, hs, hp⟩

variable (hE : Extensional M) {n : Nat} (φ : UnarySchema (n+3)) in
set_predicate Ng_rule_has_d / ng_rule_has_m (ρ:assign[n] B R z b X l f p) in M using hE, φ :=
  ⟪∃ t, t ∈ X ∧ Ng_rule_d(ρ, B, R, z, b, l, f, p, t)⟫

variable (hE : Extensional M) {n : Nat} (φ : UnarySchema (n+3)) in
set_predicate Ng_rule_decide_d / ng_rule_decide_m (ρ:assign[n] B R z b X l f D) in M using hE, φ :=
  ⟪∀ p, p ∈ D ↔ p ∈ B ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(p, z) ∧
    (Ng_rule_has_d(ρ, B, R, z, b, X, l, f, p) ∨
      ∀ q, below_sat_l(B, R, z, q, p) → ¬ Ng_rule_has_d(ρ, B, R, z, b, X, l, f, q))⟫

/-- 每个内部标签和每条参数图都有实际判定集，无需先假定小模型的闭包。 -/
theorem ng_rule_decide_exists_l (hZF : M.Models ZF) {n} (φ : UnarySchema (n+3))
    (ρ : Env M n) (B R z b X l f : M.Domain) : ∃ D, Ng_rule_decide_d φ ρ B R z b X l f D := by
  let η := (((((((ρ.push B).push R).push z).push b).push X).push l).push f)
  let ψ : UnarySchema (n+7) := {
    code := closedₛ ng_rule_has_m φ (fun i => .bound ⟨i.val+8, by omega⟩)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have hψ p : ψ.denote η p ↔ Ng_rule_has_d φ ρ B R z b X l f p := by
    simp only [schema_read, ψ]
    exact ng_rule_has_sat_l hZF.1 φ (η.push p) (fun i => .bound ⟨i.val+8, by omega⟩)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨k, χ, δ, hχ⟩ := defined_decide_l M hZF.1 ⟨n+7, ψ, η, hψ⟩ B R z
  let θ : UnarySchema (k+1) := {
    code := closedₛ .conj (.neg (Formula.extensionalEq .newest (.bound 1)))
      (pred_m χ (fun i => .bound ⟨i.val+2, by omega⟩) .newest) }
  obtain_dep ⟨D, hD⟩ := ZF.separation_exists_d hZF θ (δ.push z) B
  refine ⟨D, fun p => (hD p).trans (and_congr_right fun _ => ?_)⟩
  simp only [schema_read, θ, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
    Formula.satisfies_extensionalEq_iff_eq hZF.1, pred_sat_l M]
  exact and_congr Iff.rfl (hχ p)

theorem Ng_rule_decide_d.dense_l {n φ ρ B R z b X l f D}
    (O : Cond_order_d M B R z) (h : @Ng_rule_decide_d M n φ ρ B R z b X l f D) :
    Dense_set_d M B R z D := by
  classical
  refine ⟨fun p hp => ⟨((h p).mp hp).1, ((h p).mp hp).2.1⟩, fun p hp hz => ?_⟩
  by_cases he : ∃ q, Below_d M B R z q p ∧ Ng_rule_has_d φ ρ B R z b X l f q
  · obtain_dep ⟨q, hq, hφ⟩ := he
    exact ⟨q, hq, (h q).mpr ⟨hq.1, hq.2.1, Or.inl hφ⟩⟩
  · exact ⟨p, below_refl_l O hp hz, (h p).mpr
      ⟨hp, hz, Or.inr (fun q hq hφ => he ⟨q, hq, hφ⟩)⟩⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_Rule

section _merged_1_Operations
/-! # 统一判定与见证选择的实际有限元运算

第一张图输出稠密判定集，第二张图读取参数列的末项条件并选择 X 中的名称见证。
无见证时第二张图返回既定基点。两张图都由原集合论公理实际构造，随后可在任意
proper club 中同时闭包，不预设小模型对力迫满足关系的封闭性。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

variable (hE : Extensional M) {n : Nat} (φ : UnarySchema (n+3)) in
set_predicate Ng_dense_op_d / ng_dense_op_m (ρ:assign[n] B R z b X k D) in M using hE, φ :=
  ⟪∃ l f, kpair_sat_l(k, l, f) ∧ Ng_rule_decide_d(ρ, B, R, z, b, X, l, f, D)⟫

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) {n : Nat}
    (φ : UnarySchema (n+3)) in
set_predicate Ng_select_at_d / ng_select_at_m (ρ:assign[n] B R z b ω l F t) in M using I, hE, φ :=
  ⟪∃ f p, fseq_end_sat_l(ω, F, f, p) ∧ Ng_rule_d(ρ, B, R, z, b, l, f, p, t)⟫

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) {n : Nat}
    (φ : UnarySchema (n+3)) in
set_predicate Ng_select_op_d / ng_select_op_m (ρ:assign[n] B R z b ω X u k t) in M using I, hE, φ :=
  ⟪∃ l F, kpair_sat_l(k, l, F) ∧ (Ng_select_at_d(ρ, B, R, z, b, ω, l, F, t) ∨
    ¬ (∃ s, s ∈ X ∧ Ng_select_at_d(ρ, B, R, z, b, ω, l, F, s)) ∧
      Formula.satisfies_extensionalEq_iff_eq(t, u))⟫

variable (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))

/-- 两张运算图均实际存在；唯一额外集合界是所有 B 的子集属于 X。 -/
theorem ng_operations_l {n} (φ : UnarySchema (n+3)) (ρ : Env M n) (B R z b ω : M.Domain)
    {X u T S D} (hu : M.mem u X) (hX : ∀ A, M.MemberSubset A B → M.mem A X)
    (hD : M.IsCartesianProduct I D T S) : ∃ K L,
      M.IsSetFunctionFromTo I K D X ∧ M.IsSetFunctionFromTo I L D X ∧
      (∀ k A, Entry_d M k A K → Ng_dense_op_d φ ρ B R z b X k A) ∧
      (∀ k t, Entry_d M k t L → Ng_select_op_d I φ ρ B R z b ω X u k t) := by
  classical
  let η := ((((((ρ.push B).push R).push z).push b).push ω).push X).push u
  let ψ : BinarySchema (n+7) := {
    code := closedₛ ng_dense_op_m φ (fun i => .bound ⟨i.val+9, by omega⟩)
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 3) (.bound 1) .newest }
  let χ : BinarySchema (n+7) := {
    code := closedₛ ng_select_op_m φ (fun i => .bound ⟨i.val+9, by omega⟩)
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have hψ k A : ψ.denote η k A ↔ Ng_dense_op_d φ ρ B R z b X k A := readₛ ng_dense_op_sat_l hZFC.1 _ _ _ _ _ _ _ _ _ _
  have hχ k t : χ.denote η k t ↔ Ng_select_op_d I φ ρ B R z b ω X u k t := readₛ ng_select_op_sat_l I hZFC.1 _ _ _ _ _ _ _ _ _ _ _ _
  obtain_dep ⟨K, hK, hk⟩ := ZFC.uniformize_formula_l I hZFC ψ η (X := D) (Y := X) (by
    intro k hk
    obtain_dep ⟨l, _, f, _, hlf⟩ := (hD k).mp hk
    obtain_dep ⟨A, hA⟩ := ng_rule_decide_exists_l hZF φ ρ B R z b X l f
    exact ⟨A, hX A (fun p hp => ((hA p).mp hp).1), (hψ k A).mpr ⟨l, f, hlf, hA⟩⟩)
  obtain_dep ⟨L, hL, hl⟩ := ZFC.uniformize_formula_l I hZFC χ η (X := D) (Y := X) (by
    intro k hk
    obtain_dep ⟨l, _, F, _, hlf⟩ := (hD k).mp hk
    by_cases h : ∃ t, M.mem t X ∧ Ng_select_at_d I φ ρ B R z b ω l F t
    · obtain_dep ⟨t, ht, h⟩ := h
      exact ⟨t, ht, (hχ k t).mpr ⟨l, F, hlf, Or.inl h⟩⟩
    · exact ⟨u, hu, (hχ k u).mpr ⟨l, F, hlf, Or.inr ⟨h, rfl⟩⟩⟩)
  exact_pack ⟨K, L, hK, hL, fun k A h => (hψ k A).mp (hk k A h), fun k t h => (hχ k t).mp (hl k t h)⟩

omit hZFC in
/-- 规则正文自由闭合，故有限赋值相同便决定同一个名称选择关系。 -/
theorem ng_rule_env_l (hE : Extensional M) {n} (φ : UnarySchema (n+3))
    (ρ σ : Env M n) (he : ∀ i, ρ.bound i = σ.bound i) (B R z b l f p t) :
    Ng_rule_d φ ρ B R z b l f p t ↔ Ng_rule_d φ σ B R z b l f p t := by
  unfold Ng_rule_d
  apply and_congr_right
  intro _
  iterate 5 (apply exists_congr; intro)
  iterate 4 apply and_congr Iff.rfl
  exact forces_env_l hE φ.code.erase φ.code.closed _ _
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl he)))) p

omit hZFC in
theorem ng_dense_env_l (hE : Extensional M) {n} (φ : UnarySchema (n+3))
    (ρ σ : Env M n) (he : ∀ i, ρ.bound i = σ.bound i) (B R z b X k D) :
    Ng_dense_op_d φ ρ B R z b X k D ↔ Ng_dense_op_d φ σ B R z b X k D := by
  simp only [Ng_dense_op_d, Ng_rule_decide_d, Ng_rule_has_d,
    ng_rule_env_l hE φ ρ σ he]

omit hZFC in
theorem ng_select_env_l (J : kpair_convention_l.Interpretation M) (hE : Extensional M) {n} (φ : UnarySchema (n+3))
    (ρ σ : Env M n) (he : ∀ i, ρ.bound i = σ.bound i) (B R z b ω X u k t) :
    Ng_select_op_d J φ ρ B R z b ω X u k t ↔ Ng_select_op_d J φ σ B R z b ω X u k t := by
  simp only [Ng_select_op_d, Ng_select_at_d, ng_rule_env_l hE φ ρ σ he]

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_Operations

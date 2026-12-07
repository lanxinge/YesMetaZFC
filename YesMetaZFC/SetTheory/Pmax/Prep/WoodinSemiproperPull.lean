import YesMetaZFC.Model.Forcing.Truth.ClosedReading
import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperNice

/-! # §7.3a `NS_κ⁺` 预稠密族向落入 `V_η` 的 nice 名称阵列的混合回拉（单行力迫与求值）

将 `ns_nice_array_from_ext_l` 的语法助手、单行精确求值引理 `arr_row_eval_eq_l` 及单行
`e₀`-力迫引理 `arr_row_force_predense_l` 独立封装，控制模块体积并供
`WoodinSemiproperArray` 调用。

核心技巧为在每个 `ξ = e₀` 槽位混入与主条件 `p₀` 不相容的极大反链 `A_perp`（配对整个 `κ`）：
- 在一切接受 `p₀` 的泛型中，`A_perp` 贡献为空，名称精确求值为 `f'_n(e(ξ))`；
- 在一切拒绝 `p₀` 的泛型中，泛型必遇 `A_perp`，从而第 `e₀` 个成员求值为 `e(κ)`，
  自动在任何平稳测试下成为预稠密证人，使得每行直接由 `e₀` 力迫为预稠密族。
-/

namespace YesMetaZFC.SetTheory.Pmax.Prep
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.LargeCardinal
open YesMetaZFC.SetTheory.InnerModel
universe u

section SyntaxHelpers

noncomputable def arr_term4_d {d} (t₀ t₁ t₂ t₃ : Term d) : Fin 4 → Term d :=
  fun i => match i.1 with | 0 => t₀ | 1 => t₁ | 2 => t₂ | _ => t₃

noncomputable def arr_term5_d {d} (t₀ t₁ t₂ t₃ t₄ : Term d) : Fin 5 → Term d :=
  fun i => match i.1 with | 0 => t₀ | 1 => t₁ | 2 => t₂ | 3 => t₃ | _ => t₄

theorem arr_term4_closed_l {d} {t₀ t₁ t₂ t₃ : Term d}
    (h0 : t₀.freeSupport = []) (h1 : t₁.freeSupport = [])
    (h2 : t₂.freeSupport = []) (h3 : t₃.freeSupport = []) :
    ∀ i, (arr_term4_d t₀ t₁ t₂ t₃ i).freeSupport = [] := fun ⟨k, _⟩ => by
  match k with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | _ + 3 => exact h3

theorem arr_term5_closed_l {d} {t₀ t₁ t₂ t₃ t₄ : Term d}
    (h0 : t₀.freeSupport = []) (h1 : t₁.freeSupport = [])
    (h2 : t₂.freeSupport = []) (h3 : t₃.freeSupport = []) (h4 : t₄.freeSupport = []) :
    ∀ i, (arr_term5_d t₀ t₁ t₂ t₃ t₄ i).freeSupport = [] := fun ⟨k, _⟩ => by
  match k with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | _ + 4 => exact h4

noncomputable def arr_env4_d {M : Structure.{u}} (a₀ a₁ a₂ a₃ : M.Domain) (f : Nat → M.Domain) : Env M 4 :=
  ⟨fun i => match i.1 with | 0 => a₀ | 1 => a₁ | 2 => a₂ | _ => a₃, f⟩

noncomputable def arr_env5_d {M : Structure.{u}} (a₀ a₁ a₂ a₃ a₄ : M.Domain) (f : Nat → M.Domain) : Env M 5 :=
  ⟨fun i => match i.1 with | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃ | _ => a₄, f⟩

theorem arr_eval_const_l {M : Structure.{u}} {d : Nat} (a : M.Domain) (k : Fin d) :
    Definitional.Term.eval (⟨fun _ => a, fun _ => a⟩ : Env M d) (.bound k) = a := rfl

theorem arr_eval_bound_eight_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 8)) {value : M.Domain} :
    Definitional.Term.eval (ρ.push value) (.bound 8) = Definitional.Term.eval ρ (.bound 7) := rfl

theorem arr_eval_bound_nine_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 9)) {value : M.Domain} :
    Definitional.Term.eval (ρ.push value) (.bound 9) = Definitional.Term.eval ρ (.bound 8) := rfl

theorem arr_eval_bound_ten_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 10)) {value : M.Domain} :
    Definitional.Term.eval (ρ.push value) (.bound 10) = Definitional.Term.eval ρ (.bound 9) := rfl

theorem arr_eval_bound_eleven_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 11)) {value : M.Domain} :
    Definitional.Term.eval (ρ.push value) (.bound 11) = Definitional.Term.eval ρ (.bound 10) := rfl

theorem arr_eval_bound_twelve_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 12)) {value : M.Domain} :
    Definitional.Term.eval (ρ.push value) (.bound 12) = Definitional.Term.eval ρ (.bound 11) := rfl

noncomputable def arr_pw3_d {d} (t : Term d) : Term (d + 3) := t.weaken.weaken.weaken
noncomputable def arr_pw6_d {d} (t : Term d) : Term (d + 6) := t.weaken.weaken.weaken.weaken.weaken.weaken
noncomputable def arr_pw7_d {d} (t : Term d) : Term (d + 7) := t.weaken.weaken.weaken.weaken.weaken.weaken.weaken

theorem arr_fs_w1_l {d} {t : Term d} (h : t.freeSupport = []) : t.weaken.freeSupport = [] := by
  simp [h]

theorem arr_fs_w2_l {d} {t : Term d} (h : t.freeSupport = []) : t.weaken.weaken.freeSupport = [] := by
  simp [h]

theorem arr_fs_pw3_l {d} {t : Term d} (h : t.freeSupport = []) : (arr_pw3_d t).freeSupport = [] := by
  simp [arr_pw3_d, h]

theorem arr_fs_pw6_l {d} {t : Term d} (h : t.freeSupport = []) : (arr_pw6_d t).freeSupport = [] := by
  simp [arr_pw6_d, h]

theorem arr_fs_pw7_l {d} {t : Term d} (h : t.freeSupport = []) : (arr_pw7_d t).freeSupport = [] := by
  simp [arr_pw7_d, h]

theorem arr_eval_pw6_l {M : Structure.{u}} {d} (ρ : Env M d) (t : Term d)
    (a₀ a₁ a₂ a₃ a₄ a₅ : M.Domain) :
    (arr_pw6_d t).eval ((((((ρ.push a₀).push a₁).push a₂).push a₃).push a₄).push a₅) = t.eval ρ := by
  simp only [arr_pw6_d, Definitional.Term.eval_weaken]

theorem arr_eval_pw7_l {M : Structure.{u}} {d} (ρ : Env M d) (t : Term d)
    (a₀ a₁ a₂ a₃ a₄ a₅ a₆ : M.Domain) :
    (arr_pw7_d t).eval (((((((ρ.push a₀).push a₁).push a₂).push a₃).push a₄).push a₅).push a₆) = t.eval ρ := by
  simp only [arr_pw7_d, Definitional.Term.eval_weaken]

theorem arr_kpair_iff_l {M : Structure.{u}} (hE : Extensional M)
    (I : kpair_convention_l.Interpretation M) (q a b : M.Domain) :
    I.Codes q a b ↔ KPair_d M q a b := by
  let σ : Env M 3 := ((⟨fun _ => q, fun _ => q⟩ : Env M 1).push a).push b
  exact (I.satisfies_code_iff σ (.bound 2) (.bound 1) .newest).symm.trans
    (kpair_sat_l M hE σ (.bound 2) (.bound 1) .newest)

theorem arr_pm_iff_l {M : Structure.{u}} (hE : Extensional M)
    (I : kpair_convention_l.Interpretation M) (F a b : M.Domain) :
    M.PairMember I a b F ↔ Entry_d M a b F :=
  ⟨fun ⟨q, hC, hq⟩ => ⟨q, (arr_kpair_iff_l hE I q a b).mp hC, hq⟩,
   fun ⟨q, hK, hq⟩ => ⟨q, (arr_kpair_iff_l hE I q a b).mpr hK, hq⟩⟩

section
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)

/-- 扩张中 `ω`-序列 `(A'_n)_{n < ω}` 均为 `NS_{e(κ)}⁺` 预稠密族且逐项由 `e(η)` 满射枚举的一阶规格。 -/
set_predicate arr_ext_spec_native_d / arr_ext_spec_m (c_ω c_κ c_η α_A α_F) in M using I satisfies arr_ext_spec_shape_l :=
  ⟪Formula.satisfies_isFunction_iff(α_A) ∧ Formula.satisfies_isDomain_iff(c_ω, α_A) ∧
    Formula.satisfies_isFunction_iff(α_F) ∧ Formula.satisfies_isDomain_iff(c_ω, α_F) ∧ (∀ i A F,
    Formula.satisfies_orderedPairMem_iff(i, A, α_A) ∧ Formula.satisfies_orderedPairMem_iff(i, F, α_F) →
    ns_predense_fam_sat_l(c_κ, A) ∧ Formula.satisfies_isFunctionFromTo_iff(F, c_η, A) ∧
    Formula.satisfies_isSurjectiveOnto_iff(F, c_η, A))⟫

end

/-- `arr_ext_spec_m` 在结构中的满足刻画。 -/
theorem arr_ext_spec_sat_l {M : Structure.{u}} (hE : Extensional M)
    (I : kpair_convention_l.Interpretation M) {d} (ρ : Env M d)
    (c_ω c_κ c_η α_A α_F : Term d) :
    Formula.satisfies ρ (arr_ext_spec_m c_ω c_κ c_η α_A α_F) ↔
      M.IsSetFunction I (α_A.eval ρ) ∧ M.IsDomainOf I (c_ω.eval ρ) (α_A.eval ρ) ∧
      M.IsSetFunction I (α_F.eval ρ) ∧ M.IsDomainOf I (c_ω.eval ρ) (α_F.eval ρ) ∧
      ∀ n A' f', M.PairMember I n A' (α_A.eval ρ) → M.PairMember I n f' (α_F.eval ρ) →
        Ns_predense_fam_d (c_κ.eval ρ) A' ∧
        M.IsSetFunctionFromTo I f' (c_η.eval ρ) A' ∧
        M.IsSetSurjectiveOnto I f' (c_η.eval ρ) A' := by
  simp only [arr_ext_spec_m, Formula.satisfies_conj_iff, Formula.satisfies_isFunction_iff I hE,
    Formula.satisfies_isDomain_iff I, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_orderedPairMem_iff I, ns_predense_fam_sat_l,
    Formula.satisfies_isFunctionFromTo_iff I hE, Formula.satisfies_isSurjectiveOnto_iff I,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  exact ⟨fun h n A' f' h1 h2 => h n A' f' ⟨h1, h2⟩, fun h n A' f' ⟨h1, h2⟩ => h n A' f' h1 h2⟩

section
variable (I : kpair_convention_l.Interpretation M)

/-- 在 `α_F` 下断言 `α ∈ f'_n(ξ)` 的力迫核心公式。 -/
set_predicate arr_mem_native_d / arr_mem_m (v0 v1 v2 v3) bound in M using I satisfies arr_mem_native_sat_l :=
  ⟪∃ x4 x5, Formula.satisfies_orderedPairMem_iff(v2, x4, v3) ∧ Formula.satisfies_orderedPairMem_iff(v1, x5, x4) ∧ v0 ∈ x5⟫

end

/-- `arr_mem_m` 满足刻画。 -/
theorem arr_mem_sat_l {M : Structure.{u}} (_ : Extensional M)
    (I : kpair_convention_l.Interpretation M) (ρ : Env M 4) :
    Formula.satisfies ρ arr_mem_m ↔
      ∃ f' B', M.PairMember I (ρ.bound 2) f' (ρ.bound 3) ∧
        M.PairMember I (ρ.bound 1) B' f' ∧ M.mem (ρ.bound 0) B' := by
  simp only [arr_mem_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_mem_iff,
    Definitional.Term.eval_newest]
  rfl

section
variable {M : Structure.{u}}

private set_predicate arr_perp_dense_native_d / arr_perp_dense_m (B R A_perp p₀) in M satisfies arr_perp_dense_shape_l :=
  ⟪(∀ p ∈ A_perp, p ∈ B ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(p, B) ∧ ¬ cmp_sat_l(B, R, B, p, p₀)) ∧ (∀
    q, q ∈ B → ¬ Formula.satisfies_extensionalEq_iff_eq(q, B) → (∃ r, below_sat_l(B, R, B, r, q) ∧
    (below_sat_l(B, R, B, r, p₀) ∨ (∃ s ∈ A_perp, below_sat_l(B, R, B, r, s)))))⟫

end

private theorem arr_perp_dense_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (B R A_perp p₀ : Term d) :
    Formula.satisfies ρ (arr_perp_dense_m B R A_perp p₀) ↔
      (∀ a, M.mem a (A_perp.eval ρ) → M.mem a (B.eval ρ) ∧ a ≠ B.eval ρ ∧
        ¬ Cmp_d M (B.eval ρ) (R.eval ρ) (B.eval ρ) a (p₀.eval ρ)) ∧
      ∀ r, M.mem r (B.eval ρ) → r ≠ B.eval ρ →
        ∃ v, Below_d M (B.eval ρ) (R.eval ρ) (B.eval ρ) v r ∧
          (Below_d M (B.eval ρ) (R.eval ρ) (B.eval ρ) v (p₀.eval ρ) ∨
            ∃ a, M.mem a (A_perp.eval ρ) ∧ Below_d M (B.eval ρ) (R.eval ρ) (B.eval ρ) v a) := by
  simp only [arr_perp_dense_m, Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hE,
    cmp_sat_l M hE, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_exists_iff, below_sat_l M hE, Formula.satisfies_disj_iff,
    Formula.satisfies_existsMem_iff, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]

section
variable {M : Structure.{u}}

/-- `F_n` 在避开 `A_perp` 处的健全性一阶表达。 -/
set_predicate arr_sound_native_d / arr_sound_m (B R e₀ p₀ κ η α_F c_n F_n A_perp) in M satisfies arr_sound_shape_l :=
  ⟪∀ i ∈ η, ∀ F, entry_sat_l(i, F, F_n) → (∀ ξ ∈ κ, ∀ c j q, check_sat_l(e₀, ξ, c) → check_sat_l(e₀, i, j) →
    entry_sat_l(c, q, F) → ¬ q ∈ A_perp → below_sat_l(B, R, B, q, p₀) ∧ force_closed_read_l[⟨arr_mem_m, arr_mem_m_freeClosed⟩]
    (consₛ(c, consₛ(j, consₛ(c_n, constₛ(1, α_F)))), B, R, B, q, c))⟫

end

/-- 四个束缚坐标一致，闭公式的强迫关系与自由赋值无关。 -/
private theorem arr_mem_row_l {M : Structure.{u}} (hE : Extensional M)
    (B R z p a b c d : M.Domain) (f : Nat → M.Domain) :
    Forces_d M B R z arr_mem_m (arr_env4_d a b c d f) p ↔
      Forces_d M B R z arr_mem_m
        ⟨Surface.sp_cons a (Surface.sp_cons b (Surface.sp_cons c (fun _ : Fin 1 => d))), fun _ => a⟩ p := by
  apply forces_env_l hE arr_mem_m arr_mem_m_freeClosed
  intro i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))) i

/-- `arr_sound_m` 满足刻画。 -/
theorem arr_sound_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (B R e₀ p₀ κ η α_F c_n F_n A_perp : Term d) :
    Formula.satisfies ρ (arr_sound_m B R e₀ p₀ κ η α_F c_n F_n A_perp) ↔
      ∀ ξ, M.mem ξ (η.eval ρ) → ∀ τ, Entry_d M ξ τ (F_n.eval ρ) →
        ∀ α, M.mem α (κ.eval ρ) → ∀ c_α c_ξ q,
          Check_d M (e₀.eval ρ) α c_α → Check_d M (e₀.eval ρ) ξ c_ξ →
          Entry_d M c_α q τ → ¬ M.mem q (A_perp.eval ρ) →
          Below_d M (B.eval ρ) (R.eval ρ) (B.eval ρ) q (p₀.eval ρ) ∧
          Forces_d M (B.eval ρ) (R.eval ρ) (B.eval ρ) arr_mem_m
            (arr_env4_d c_α c_ξ (c_n.eval ρ) (α_F.eval ρ) ρ.free) q := by
  rw [arr_sound_shape_l hE]
  simp only [arr_sound_native_d, arr_mem_row_l hE]

section
variable {M : Structure.{u}}

/-- `F_n` 在 `p₀` 之下的极大反链完备性一阶表达。 -/
set_predicate arr_comp_native_d / arr_comp_m (B R e₀ p₀ κ η α_F c_n F_n) in M satisfies arr_comp_shape_l :=
  ⟪∀ i ∈ η, ∀ F, entry_sat_l(i, F, F_n) → (∀ ξ ∈ κ, ∀ c j p, check_sat_l(e₀, i, c) → check_sat_l(e₀, ξ, j) →
    below_sat_l(B, R, B, p, p₀) → force_closed_read_l[⟨arr_mem_m, arr_mem_m_freeClosed⟩] (consₛ(j, consₛ(c, consₛ(c_n, constₛ(1,
    α_F)))), B, R, B, p, j) → (∃ q, entry_sat_l(j, q, F) ∧ cmp_sat_l(B, R, B, p, q)))⟫

end

/-- `arr_comp_m` 满足刻画。 -/
theorem arr_comp_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (B R e₀ p₀ κ η α_F c_n F_n : Term d) :
    Formula.satisfies ρ (arr_comp_m B R e₀ p₀ κ η α_F c_n F_n) ↔
      ∀ ξ, M.mem ξ (η.eval ρ) → ∀ τ, Entry_d M ξ τ (F_n.eval ρ) →
        ∀ α, M.mem α (κ.eval ρ) → ∀ c_ξ c_α r,
          Check_d M (e₀.eval ρ) ξ c_ξ → Check_d M (e₀.eval ρ) α c_α →
          Below_d M (B.eval ρ) (R.eval ρ) (B.eval ρ) r (p₀.eval ρ) →
          Forces_d M (B.eval ρ) (R.eval ρ) (B.eval ρ) arr_mem_m
            (arr_env4_d c_α c_ξ (c_n.eval ρ) (α_F.eval ρ) ρ.free) r →
          ∃ q, Entry_d M c_α q τ ∧ Cmp_d M (B.eval ρ) (R.eval ρ) (B.eval ρ) r q := by
  rw [arr_comp_shape_l hE]
  simp only [arr_comp_native_d, arr_mem_row_l hE]

section
variable {M : Structure.{u}}

/-- `e₀` 槽位混入 `A_perp` 覆盖整个 `κ` 的一阶表达。 -/
set_predicate arr_top_cover_native_d / arr_top_cover_m (e₀ κ η A_perp F_n) in M satisfies arr_top_cover_shape_l :=
  ⟪e₀ ∈ η ∧ (∃ t, entry_sat_l(e₀, t, F_n) ∧ (∀ i ∈ κ, ∀ c, check_sat_l(e₀, i, c) → (∀ q ∈ A_perp,
    entry_sat_l(c, q, t))))⟫

end

/-- `arr_top_cover_m` 满足刻画。 -/
theorem arr_top_cover_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (e₀ κ η A_perp F_n : Term d) :
    Formula.satisfies ρ (arr_top_cover_m e₀ κ η A_perp F_n) ↔
      M.mem (e₀.eval ρ) (η.eval ρ) ∧
      ∃ τ₀, Entry_d M (e₀.eval ρ) τ₀ (F_n.eval ρ) ∧
        ∀ α, M.mem α (κ.eval ρ) → ∀ c_α, Check_d M (e₀.eval ρ) α c_α →
          ∀ a, M.mem a (A_perp.eval ρ) → Entry_d M c_α a τ₀ := by
  simp only [arr_top_cover_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_exists_iff, entry_sat_l M hE, Formula.satisfies_forallMem_iff,
    Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, check_sat_l M hE,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]

section
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)

private set_predicate arr_row_force_hyp_native_d / arr_row_force_hyp_m (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16) bound in M using I satisfies arr_row_force_hyp_shape_l :=
  ⟪p12 ∈ p16 ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(p12, p16) ∧ cond_order_sat_l(p16, p15, p16) ∧ (∀ x0,
    x0 ∈ p16 → entry_sat_l(x0, p12, p15)) ∧ p3 ∈ p16 ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(p3, p16) ∧ p13
    ∈ p14 ∧ check_sat_l(p12, p14, p9) ∧ check_sat_l(p12, p11, p8) ∧ check_sat_l(p12, p10, p7) ∧
    check_sat_l(p12, p13, p6) ∧ name_sat_l(p16, p5) ∧ name_sat_l(p16, p4) ∧
    force_closed_read_l[⟨(arr_ext_spec_m (.bound 0 : Term 5) (.bound 1) (.bound 2) (.bound 3) (.bound 4) : Formula 1 5), arr_ext_spec_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl⟩] (consₛ(p9, consₛ(p8, consₛ(p7, consₛ(p5, constₛ(1, p4))))), p16, p15, p16, p3, p9) ∧
    arr_perp_dense_shape_l(p16, p15, p2, p3) ∧ Formula.satisfies_isFunction_iff(p1) ∧
    Formula.satisfies_isDomain_iff(p10, p1) ∧ (∀ x1 ∈ p10, ∀ x2, entry_sat_l(x1, x2, p1) →
    lcoll_nice_sub_sat_l(p12, p11, p16, x2)) ∧ ns_nice_fam_name_sat_l(p12, p10, p1, p0) ∧
    arr_sound_shape_l(p16, p15, p12, p3, p11, p10, p4, p6, p1, p2) ∧ arr_comp_shape_l(p16, p15, p12, p3, p11,
    p10, p4, p6, p1) ∧ arr_top_cover_shape_l(p12, p11, p10, p2, p1)⟫

end

end SyntaxHelpers

section RowForcing

/-- 在接受主条件 `p₀` 且避开 `A_perp` 的泛型 `U` 中，行名称 `A_n` 精确求值为 `A'`。 -/
theorem arr_row_eval_eq_l {K : Structure.{u}} (hK : K.Models ZF)
    {B_η R_η e₀ κ η n p₀ A_perp c_n α_F F_n A_n : K.Domain}
    (L : Cond_order_d K B_η R_η B_η) {U : K.Domain → Prop} (hU : Generic_d K B_η R_η B_η U)
    {hEKext : Extensional (extension_l K hK B_η R_η B_η U)}
    {J : kpair_convention_l.Interpretation (extension_l K hK B_η R_η B_η U)}
    (he₀U : U e₀) (hp₀U : U p₀)
    (e : K.Domain → (extension_l K hK B_η R_η B_η U).Domain)
    (hi : Function.Injective e)
    (he : ∀ a y, (extension_l K hK B_η R_η B_η U).mem y (e a) ↔ ∃ x, K.mem x a ∧ e x = y)
    (hv : ∀ a s, Check_d K e₀ a s → Qval_d K B_η R_η B_η U s (e a))
    (hPerpDisj : ∀ a, K.mem a A_perp → ¬ Cmp_d K B_η R_η B_η a p₀)
    (hFnDom : K.IsDomainOf (kpair_interpretation_l K hK.1 (KP.exists_pair (ZF.modelsKP hK))) η F_n)
    (hNice : ∀ ξ τ, K.mem ξ η → Entry_d K ξ τ F_n → Lcoll_nice_sub_d K e₀ κ B_η τ)
    (hFam : Ns_nice_fam_name_d K e₀ η F_n A_n)
    (hSound : ∀ ξ, K.mem ξ η → ∀ τ, Entry_d K ξ τ F_n → ∀ α, K.mem α κ → ∀ c_α c_ξ q,
      Check_d K e₀ α c_α → Check_d K e₀ ξ c_ξ → Entry_d K c_α q τ → ¬ K.mem q A_perp →
        Below_d K B_η R_η B_η q p₀ ∧ Forces_d K B_η R_η B_η arr_mem_m
          (arr_env4_d c_α c_ξ c_n α_F (fun _ => B_η)) q)
    (hComp : ∀ ξ, K.mem ξ η → ∀ τ, Entry_d K ξ τ F_n → ∀ α, K.mem α κ → ∀ c_ξ c_α r,
      Check_d K e₀ ξ c_ξ → Check_d K e₀ α c_α → Below_d K B_η R_η B_η r p₀ →
      Forces_d K B_η R_η B_η arr_mem_m
        (arr_env4_d c_α c_ξ c_n α_F (fun _ => B_η)) r →
      ∃ q, Entry_d K c_α q τ ∧ Cmp_d K B_η R_η B_η r q)
    (hcn : Check_d K e₀ n c_n) (hAFN : Name_d K B_η α_F)
    {α_F_val A' f' A_n_val : (extension_l K hK B_η R_η B_η U).Domain}
    (hAFVal : Qval_d K B_η R_η B_η U α_F α_F_val)
    (hf'Fn : (extension_l K hK B_η R_η B_η U).IsSetFunctionFromTo J f' (e η) A')
    (hf'Surj : (extension_l K hK B_η R_η B_η U).IsSetSurjectiveOnto J f' (e η) A')
    (hA'Sub : ∀ B, (extension_l K hK B_η R_η B_η U).mem B A' →
      (extension_l K hK B_η R_η B_η U).MemberSubset B (e κ))
    (hAFMem : (extension_l K hK B_η R_η B_η U).PairMember J (e n) f' α_F_val)
    (hAFFun : (extension_l K hK B_η R_η B_η U).IsSetFunction J α_F_val)
    (hAnVal : Qval_d K B_η R_η B_η U A_n A_n_val) :
    A_n_val = A' := by
  let hKP := ZF.modelsKP hK
  let IK := kpair_interpretation_l K hK.1 (KP.exists_pair hKP)
  have he₀B := (hU.proper e₀ he₀U).1
  have hRowEq : ∀ ξ τ, K.mem ξ η → Entry_d K ξ τ F_n →
      ∀ B_τ B_f, Qval_d K B_η R_η B_η U τ B_τ →
        (extension_l K hK B_η R_η B_η U).PairMember J (e ξ) B_f f' → B_τ = B_f := by
    intro ξ τ hξ hEnt B_τ B_f hValτ hf'ξ
    have hNiceτ := hNice ξ τ hξ hEnt
    obtain ⟨hSubτ, hPtτ⟩ := lcoll_nice_sub_val_l L hK hU e hi he hv hNiceτ hValτ
    have hBfIn : (extension_l K hK B_η R_η B_η U).mem B_f A' :=
      hf'Fn.output_mem_of_pairMember hf'ξ
    have hBfSub := hA'Sub B_f hBfIn
    apply hEKext.eq_of_same_members
    intro x
    constructor
    · intro hx
      obtain ⟨α, hακ, rfl⟩ := (he κ x).mp (hSubτ x hx)
      obtain_dep ⟨s, q, hs, hsq, hqU⟩ := (hPtτ α hακ).mp hx
      obtain_dep ⟨c_α, hcα, _, _⟩ := zf_check_l K hK he₀B α
      obtain_dep ⟨c_ξ, hcξ, _, _⟩ := zf_check_l K hK he₀B ξ
      have hsEq : s = c_α := check_unique_l K hK.1 (check_ind_l K hK) e₀ α s c_α hs hcα
      subst s
      have hqNotAp : ¬ K.mem q A_perp := fun hqAp => by
        obtain_dep ⟨r, hrU, hrq, hrp₀⟩ := hU.directed q p₀ hqU hp₀U
        exact hPerpDisj q hqAp ⟨r, ⟨(hU.proper r hrU).1, (hU.proper r hrU).2, hrq⟩, hrp₀⟩
      have hFrc := (hSound ξ hξ τ hEnt α hακ c_α c_ξ q hcα hcξ hsq hqNotAp).2
      let σM : Env K 4 := arr_env4_d c_α c_ξ c_n α_F (fun _ => α_F)
      let ξM : Env (extension_l K hK B_η R_η B_η U) 4 :=
        arr_env4_d (e α) (e ξ) (e n) α_F_val (fun _ => α_F_val)
      have hEnvM : Env_val_d hK σM ξM := fun v => by
        cases v with
        | free _ => exact hAFVal
        | bound i =>
          obtain_dep ⟨k, _⟩ := i
          match k with
          | 0 => exact hv _ _ hcα
          | 1 => exact hv _ _ hcξ
          | 2 => exact hv _ _ hcn
          | _ + 3 => exact hAFVal
      have hFrc' : Forces_d K B_η R_η B_η arr_mem_m σM q :=
        (forces_env_l (B := B_η) (R := R_η) (z := B_η) hK.1 arr_mem_m arr_mem_m_freeClosed
          (arr_env4_d c_α c_ξ c_n α_F (fun _ => B_η)) σM (fun _ => rfl) q).mp hFrc
      obtain_dep ⟨f'', B'', h1, h2, hMem⟩ := (arr_mem_sat_l hEKext J ξM).mp
        ((forcing_truth_l L hK hU arr_mem_m arr_mem_m_freeClosed σM ξM hEnvM).mp ⟨q, hqU, hFrc'⟩)
      obtain rfl := hAFFun.2 (e n) f'' f' h1 hAFMem
      obtain rfl := hf'Fn.1.2 (e ξ) B'' B_f h2 hf'ξ
      exact hMem
    · intro hx
      obtain ⟨α, hακ, rfl⟩ := (he κ x).mp (hBfSub x hx)
      obtain_dep ⟨c_α, hcα, hcαN, _⟩ := zf_check_l K hK he₀B α
      obtain_dep ⟨c_ξ, hcξ, hcξN, _⟩ := zf_check_l K hK he₀B ξ
      let σM : Env K 4 := arr_env4_d c_α c_ξ c_n α_F (fun _ => α_F)
      let ξM : Env (extension_l K hK B_η R_η B_η U) 4 :=
        arr_env4_d (e α) (e ξ) (e n) α_F_val (fun _ => α_F_val)
      have hEnvM : Env_val_d hK σM ξM := fun v => by
        cases v with
        | free _ => exact hAFVal
        | bound i =>
          obtain_dep ⟨k, _⟩ := i
          match k with
          | 0 => exact hv _ _ hcα
          | 1 => exact hv _ _ hcξ
          | 2 => exact hv _ _ hcn
          | _ + 3 => exact hAFVal
      have hMemM : Formula.satisfies ξM arr_mem_m :=
        (arr_mem_sat_l hEKext J ξM).mpr ⟨f', B_f, hAFMem, hf'ξ, hx⟩
      obtain_dep ⟨r₀, hr₀U, hr₀F⟩ := (forcing_truth_l L hK hU arr_mem_m arr_mem_m_freeClosed σM ξM hEnvM).mpr hMemM
      obtain_dep ⟨r, hrU, hrr₀, hrp₀⟩ := hU.directed r₀ p₀ hr₀U hp₀U
      have hrP := hU.proper r hrU
      have hr₀P := hU.proper r₀ hr₀U
      have hσN : ∀ t : Term 4, Name_d K B_η (t.eval σM) := fun t => by
        cases t with
        | free _ => exact hAFN
        | bound i =>
          obtain_dep ⟨k, _⟩ := i
          match k with
          | 0 => exact hcαN
          | 1 => exact hcξN
          | 2 => exact check_name_l K (check_range_l K hK) he₀B hcn
          | _ + 3 => exact hAFN
      have hrF := (forces_regular_l L hK arr_mem_m σM hσN).1 r₀ r hr₀P.1
        ⟨hrP.1, hrP.2, hrr₀⟩ hr₀F
      let ηD : Env K 4 := (((⟨Fin.elim0, fun _ => B_η⟩ : Env K 0).push B_η).push R_η).push c_α |>.push τ
      let ψDense : UnarySchema 4 := {
        code := closedₛ[⟨entry_m_freeClosed _ _ _ rfl rfl rfl, below_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl⟩] .existsE (.conj (entry_m (.bound 3) .newest (.bound 2))
          (below_m (.bound 5) (.bound 4) (.bound 5) (.bound 1) .newest)) }
      have hψDense u : ψDense.denote ηD u ↔ ∃ q, Entry_d K c_α q τ ∧ Below_d K B_η R_η B_η u q := by
        simp only [schema_eval, ψDense, ηD, Formula.satisfies_exists_iff,
          Formula.satisfies_conj_iff, entry_sat_l K hK.1, below_sat_l K hK.1,
          Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
          Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push,
          Term.eval_bound_five_push]
      obtain_dep ⟨D_meet, hDmeet⟩ := ZF.separation_exists_d hK ψDense ηD B_η
      have hDense : Dense_d K B_η R_η B_η (fun u => K.mem u D_meet) r := by
        intro u hu
        have huF := (forces_regular_l L hK arr_mem_m σM hσN).1 r u hrP.1 hu hrF
        have hup₀ : Below_d K B_η R_η B_η u p₀ :=
          ⟨hu.1, hu.2.1, L.trans u r p₀ hu.1 hrP.1 (hU.proper p₀ hp₀U).1 hu.2.2 hrp₀⟩
        have huF' := (forces_env_l (B := B_η) (R := R_η) (z := B_η) hK.1 arr_mem_m arr_mem_m_freeClosed σM
          (arr_env4_d c_α c_ξ c_n α_F (fun _ => B_η)) (fun _ => rfl) u).mp huF
        obtain_dep ⟨q, hqEntry, u', hu'u, hu'q⟩ :=
          hComp ξ hξ τ hEnt α hακ c_ξ c_α u hcξ hcα hup₀ huF'
        exact ⟨u', hu'u, (hDmeet u').mpr ⟨hu'u.1, (hψDense u').mpr ⟨q, hqEntry, ⟨hu'u.1, hu'u.2.1, hu'q⟩⟩⟩⟩
      obtain_dep ⟨u, huU, huD⟩ := hU.meets r hrU D_meet hDense
      obtain_dep ⟨q, hqEntry, huq⟩ := (hψDense u).mp ((hDmeet u).mp huD).2
      have hqB : K.mem q B_η := by
        obtain_dep ⟨w, hKw, hwτ⟩ := hqEntry
        obtain_dep ⟨_, _, q', _, _, hq'B, _, hKw'⟩ := hNiceτ w hwτ
        exact (kpair_injective_l K hKw hKw').2 ▸ hq'B
      exact (hPtτ α hακ).mpr ⟨c_α, q, hcα, hqEntry, hU.upward u q huU hqB huq.2.2⟩
  apply hEKext.eq_of_same_members
  intro B'
  constructor
  · intro hB'
    obtain_dep ⟨ξ, τ, hξ, hEnt, hValτ⟩ := (ns_nice_fam_name_val_l L hK hU he₀U hFam hAnVal B').mp hB'
    obtain_dep ⟨B_f, hBfIn, hf'ξ⟩ := hf'Fn.2.2 (e ξ) ((he η (e ξ)).mpr ⟨ξ, hξ, rfl⟩)
    exact (hRowEq ξ τ hξ hEnt B' B_f hValτ hf'ξ) ▸ hBfIn
  · intro hB'
    obtain_dep ⟨y, hyη, hyB'⟩ := hf'Surj B' hB'
    obtain ⟨ξ, hξ, rfl⟩ := (he η y).mp hyη
    obtain ⟨τ, hτPm⟩ := (hFnDom ξ).mp hξ
    have hEnt : Entry_d K ξ τ F_n := (arr_pm_iff_l hK.1 IK F_n ξ τ).mp hτPm
    have hτName := lcoll_nice_sub_name_l hK he₀B (hNice ξ τ hξ hEnt)
    obtain ⟨B_τ, hValτ⟩ := name_value_l (R := B_η |> fun _ => R_η) (z := B_η) (U := U) hτName
    have hEq := hRowEq ξ τ hξ hEnt B_τ B' hValτ hyB'
    exact (ns_nice_fam_name_val_l L hK hU he₀U hFam hAnVal B').mpr ⟨ξ, τ, hξ, hEnt, hEq ▸ hValτ⟩

/-- 由泛型外推与反链条件直接力迫行名称 `A_n` 在任意 `Coll(ω₁, < η)` 扩张中为 `NS_{e(κ)}⁺` 预稠密族。 -/
theorem arr_row_force_predense_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {B_η R_η e₀ ω κ η n p₀ A_perp c_ω c_κ c_η c_n α_A α_F F_n A_n : M.Domain}
    (O : Cond_order_d M B_η R_η B_η)
    (he₀B : M.mem e₀ B_η) (he₀Bne : e₀ ≠ B_η) (hTop : ∀ p, M.mem p B_η → Entry_d M p e₀ R_η)
    (hp₀B : M.mem p₀ B_η) (hp₀ne : p₀ ≠ B_η) (hnω : M.mem n ω)
    (hcω : Check_d M e₀ ω c_ω) (hcκ : Check_d M e₀ κ c_κ) (hcη : Check_d M e₀ η c_η)
    (hcn : Check_d M e₀ n c_n)
    (hcκN : Name_d M B_η c_κ)
    (hAAN : Name_d M B_η α_A) (hAFN : Name_d M B_η α_F) (hAnN : Name_d M B_η A_n)
    (hForceExt : Forces_d M B_η R_η B_η (arr_ext_spec_m (.bound 0 : Term 5) (.bound 1) (.bound 2) (.bound 3) (.bound 4))
      (arr_env5_d c_ω c_κ c_η α_A α_F (fun _ => B_η)) p₀)
    (hPerpD : (∀ a, M.mem a A_perp → M.mem a B_η ∧ a ≠ B_η ∧ ¬ Cmp_d M B_η R_η B_η a p₀) ∧
      ∀ r, M.mem r B_η → r ≠ B_η → ∃ v, Below_d M B_η R_η B_η v r ∧
        (Below_d M B_η R_η B_η v p₀ ∨ ∃ a, M.mem a A_perp ∧ Below_d M B_η R_η B_η v a))
    (hFnFun : M.IsSetFunction (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) F_n)
    (hFnDom : M.IsDomainOf (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η F_n)
    (hNice : ∀ ξ τ, M.mem ξ η → Entry_d M ξ τ F_n → Lcoll_nice_sub_d M e₀ κ B_η τ)
    (hFam : Ns_nice_fam_name_d M e₀ η F_n A_n)
    (hSound : ∀ ξ, M.mem ξ η → ∀ τ, Entry_d M ξ τ F_n → ∀ α, M.mem α κ → ∀ c_α c_ξ q,
      Check_d M e₀ α c_α → Check_d M e₀ ξ c_ξ → Entry_d M c_α q τ → ¬ M.mem q A_perp →
        Below_d M B_η R_η B_η q p₀ ∧ Forces_d M B_η R_η B_η arr_mem_m
          (arr_env4_d c_α c_ξ c_n α_F (fun _ => B_η)) q)
    (hComp : ∀ ξ, M.mem ξ η → ∀ τ, Entry_d M ξ τ F_n → ∀ α, M.mem α κ → ∀ c_ξ c_α r,
      Check_d M e₀ ξ c_ξ → Check_d M e₀ α c_α → Below_d M B_η R_η B_η r p₀ →
      Forces_d M B_η R_η B_η arr_mem_m
        (arr_env4_d c_α c_ξ c_n α_F (fun _ => B_η)) r →
      ∃ q, Entry_d M c_α q τ ∧ Cmp_d M B_η R_η B_η r q)
    (hTopCov : M.mem e₀ η ∧ ∃ τ₀, Entry_d M e₀ τ₀ F_n ∧
      ∀ α, M.mem α κ → ∀ c_α, Check_d M e₀ α c_α → ∀ a, M.mem a A_perp → Entry_d M c_α a τ₀) :
    Forces_d M B_η R_η B_η (ns_predense_fam_m (.bound 0) (.bound 1) : Formula 1 2)
      ⟨Fin.cases c_κ (fun _ => A_n), fun _ => B_η⟩ e₀ := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let ρ : Env M 17 := (⟨Fin.elim0, fun _ => B_η⟩ : Env M 0) |>.push B_η |>.push R_η |>.push ω
    |>.push n |>.push e₀ |>.push κ |>.push η |>.push c_ω |>.push c_κ |>.push c_η
    |>.push c_n |>.push α_A |>.push α_F |>.push p₀ |>.push A_perp |>.push F_n |>.push A_n
  let eArgs : Fin 2 → Term 17 := Fin.cases (.bound 8) (fun _ => .newest)
  have hArgs : ∀ i, (eArgs i).freeSupport = [] := Fin.cases rfl (fun _ => rfl)
  have hRaw (K : Structure.{u}) (hK : K.Models ZF) (δ : Env K 17) :
      Formula.satisfies δ arr_row_force_hyp_m ↔
      let I_K := kpair_interpretation_l K hK.1 (KP.exists_pair (ZF.modelsKP hK))
      K.mem (δ.bound 12) (δ.bound 16) ∧ δ.bound 12 ≠ δ.bound 16 ∧
      Cond_order_d K (δ.bound 16) (δ.bound 15) (δ.bound 16) ∧
      (∀ p, K.mem p (δ.bound 16) → Entry_d K p (δ.bound 12) (δ.bound 15)) ∧
      K.mem (δ.bound 3) (δ.bound 16) ∧ δ.bound 3 ≠ δ.bound 16 ∧
      K.mem (δ.bound 13) (δ.bound 14) ∧
      Check_d K (δ.bound 12) (δ.bound 14) (δ.bound 9) ∧
      Check_d K (δ.bound 12) (δ.bound 11) (δ.bound 8) ∧
      Check_d K (δ.bound 12) (δ.bound 10) (δ.bound 7) ∧
      Check_d K (δ.bound 12) (δ.bound 13) (δ.bound 6) ∧
      Name_d K (δ.bound 16) (δ.bound 5) ∧ Name_d K (δ.bound 16) (δ.bound 4) ∧
      Forces_d K (δ.bound 16) (δ.bound 15) (δ.bound 16)
        (arr_ext_spec_m (.bound 0 : Term 5) (.bound 1) (.bound 2) (.bound 3) (.bound 4))
        (arr_env5_d (δ.bound 9) (δ.bound 8) (δ.bound 7) (δ.bound 5) (δ.bound 4) δ.free) (δ.bound 3) ∧
      ((∀ a, K.mem a (δ.bound 2) → K.mem a (δ.bound 16) ∧ a ≠ δ.bound 16 ∧
          ¬ Cmp_d K (δ.bound 16) (δ.bound 15) (δ.bound 16) a (δ.bound 3)) ∧
        ∀ r, K.mem r (δ.bound 16) → r ≠ δ.bound 16 →
          ∃ v, Below_d K (δ.bound 16) (δ.bound 15) (δ.bound 16) v r ∧
            (Below_d K (δ.bound 16) (δ.bound 15) (δ.bound 16) v (δ.bound 3) ∨
              ∃ a, K.mem a (δ.bound 2) ∧ Below_d K (δ.bound 16) (δ.bound 15) (δ.bound 16) v a)) ∧
      K.IsSetFunction I_K (δ.bound 1) ∧ K.IsDomainOf I_K (δ.bound 10) (δ.bound 1) ∧
      (∀ ξ, K.mem ξ (δ.bound 10) → ∀ τ, Entry_d K ξ τ (δ.bound 1) →
        Lcoll_nice_sub_d K (δ.bound 12) (δ.bound 11) (δ.bound 16) τ) ∧
      Ns_nice_fam_name_d K (δ.bound 12) (δ.bound 10) (δ.bound 1) (δ.bound 0) ∧
      (∀ ξ, K.mem ξ (δ.bound 10) → ∀ τ, Entry_d K ξ τ (δ.bound 1) →
        ∀ α, K.mem α (δ.bound 11) → ∀ c_α c_ξ q,
          Check_d K (δ.bound 12) α c_α → Check_d K (δ.bound 12) ξ c_ξ →
          Entry_d K c_α q τ → ¬ K.mem q (δ.bound 2) →
          Below_d K (δ.bound 16) (δ.bound 15) (δ.bound 16) q (δ.bound 3) ∧
          Forces_d K (δ.bound 16) (δ.bound 15) (δ.bound 16) arr_mem_m
            (arr_env4_d c_α c_ξ (δ.bound 6) (δ.bound 4) δ.free) q) ∧
      (∀ ξ, K.mem ξ (δ.bound 10) → ∀ τ, Entry_d K ξ τ (δ.bound 1) →
        ∀ α, K.mem α (δ.bound 11) → ∀ c_ξ c_α r,
          Check_d K (δ.bound 12) ξ c_ξ → Check_d K (δ.bound 12) α c_α →
          Below_d K (δ.bound 16) (δ.bound 15) (δ.bound 16) r (δ.bound 3) →
          Forces_d K (δ.bound 16) (δ.bound 15) (δ.bound 16) arr_mem_m
            (arr_env4_d c_α c_ξ (δ.bound 6) (δ.bound 4) δ.free) r →
          ∃ q, Entry_d K c_α q τ ∧ Cmp_d K (δ.bound 16) (δ.bound 15) (δ.bound 16) r q) ∧
      (K.mem (δ.bound 12) (δ.bound 10) ∧ ∃ τ₀, Entry_d K (δ.bound 12) τ₀ (δ.bound 1) ∧
        ∀ α, K.mem α (δ.bound 11) → ∀ c_α, Check_d K (δ.bound 12) α c_α →
          ∀ a, K.mem a (δ.bound 2) → Entry_d K c_α a τ₀) := by
    dsimp only [arr_row_force_hyp_m]
    simp only [Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, Formula.satisfies_neg_iff,
      Formula.satisfies_extensionalEq_iff_eq hK.1, cond_order_sat_l hK.1, Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff, entry_sat_l K hK.1, check_sat_l K hK.1, name_sat_l K hK.1,
      force_at_sat_l, arr_perp_dense_sat_l hK.1,
      Formula.satisfies_isFunction_iff (kpair_interpretation_l K hK.1 (KP.exists_pair (ZF.modelsKP hK))) hK.1,
      Formula.satisfies_isDomain_iff (kpair_interpretation_l K hK.1 (KP.exists_pair (ZF.modelsKP hK))),
      Formula.satisfies_forallMem_iff, lcoll_nice_sub_sat_l hK.1, ns_nice_fam_name_sat_l hK.1,
      arr_sound_sat_l hK.1, arr_comp_sat_l hK.1, arr_top_cover_sat_l hK.1,
      Definitional.Term.eval_newest]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr Iff.rfl (and_congr ?_ ?_)))))))))))))
    · refine forces_env_l hK.1 _ (arr_ext_spec_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl) _ _ ?_ _
      intro ⟨k, _⟩
      match k with
      | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => rfl
    · refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_
        (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl Iff.rfl))))))
      exact ⟨fun h ξ hξ τ hEnt => h ξ hξ τ hEnt, fun h ξ hξ τ hEnt => h ξ hξ τ hEnt⟩
  have hNames : ∀ i, Name_d M B_η ((eArgs i).eval ρ) :=
    Fin.cases hcκN (fun _ => hAnN)
  have hHypM : Formula.satisfies ρ arr_row_force_hyp_m := (hRaw M hZF ρ).mpr
    ⟨he₀B, he₀Bne, O, hTop, hp₀B, hp₀ne, hnω, hcω, hcκ, hcη, hcn, hAAN, hAFN,
     hForceExt, hPerpD, hFnFun, hFnDom, fun ξ hξ τ hEnt => hNice ξ τ hξ hEnt, hFam,
     hSound, hComp, hTopCov⟩
  have hFrc := forces_of_generics_l (ns_predense_fam_m (.bound 0) (.bound 1) : Formula 1 2)
    (ns_predense_fam_m_freeClosed _ _ rfl rfl)
    arr_row_force_hyp_m arr_row_force_hyp_m_freeClosed eArgs
    (.bound 16) (.bound 15) (.bound 16) (.bound 12) hArgs rfl rfl rfl rfl
    (fun K hK δ L _ he₀K _ hh U hU he₀U ζ hζ => by
      obtain_dep ⟨_, _, _, _, hp₀BK, _, hnωK, hcωK, hcκK, hcηK, hcnK, hAANK, hAFNK,
        hForceK, hPerpDK, _, hFnDomK, hNiceK, hFamK, hSoundK, hCompK, hTopCovK⟩ := (hRaw K hK δ).mp hh
      let EK := extension_l K hK (δ.bound 16) (δ.bound 15) (δ.bound 16) U
      let hEKext := extension_ext_l L hK hU
      let JK := kpair_interpretation_l EK hEKext (internal_pair_l L hK hU)
      obtain_dep ⟨e, hv, he, hi⟩ := check_map_l L hK hU he₀U
      have hκVal : ζ.bound 0 = e (δ.bound 11) := (qval_unique_l (hv _ _ hcκK) (hζ 0)).symm
      apply (ns_predense_fam_sat_l ζ (.bound 0) (.bound 1)).mpr
      change Ns_predense_fam_d (ζ.bound 0) (ζ.bound 1)
      rw [hκVal]
      have hAnVal : Qval_d K (δ.bound 16) (δ.bound 15) (δ.bound 16) U (δ.bound 0) (ζ.bound 1) := hζ 1
      by_cases hp₀U : U (δ.bound 3)
      · obtain ⟨α_A_val, hAAVal⟩ := name_value_l (R := δ.bound 15) (z := δ.bound 16) (U := U) hAANK
        obtain ⟨α_F_val, hAFVal⟩ := name_value_l (R := δ.bound 15) (z := δ.bound 16) (U := U) hAFNK
        let σExt : Env K 5 :=
          arr_env5_d (δ.bound 9) (δ.bound 8) (δ.bound 7) (δ.bound 5) (δ.bound 4) (fun _ => δ.bound 5)
        let ξExt : Env EK 5 :=
          arr_env5_d (e (δ.bound 14)) (e (δ.bound 11)) (e (δ.bound 10)) α_A_val α_F_val (fun _ => α_A_val)
        have hEnvVal : Env_val_d hK σExt ξExt := fun v => by
          cases v with
          | free _ => exact hAAVal
          | bound i =>
            obtain_dep ⟨k, _⟩ := i
            match k with
            | 0 => exact hv _ _ hcωK
            | 1 => exact hv _ _ hcκK
            | 2 => exact hv _ _ hcηK
            | 3 => exact hAAVal
            | _ + 4 => exact hAFVal
        have hForceK' : Forces_d K (δ.bound 16) (δ.bound 15) (δ.bound 16)
            (arr_ext_spec_m (.bound 0 : Term 5) (.bound 1) (.bound 2) (.bound 3) (.bound 4))
            σExt (δ.bound 3) :=
          (forces_env_l (B := δ.bound 16) (R := δ.bound 15) (z := δ.bound 16) hK.1
            (arr_ext_spec_m (.bound 0 : Term 5) (.bound 1) (.bound 2) (.bound 3) (.bound 4))
            (arr_ext_spec_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl)
            (arr_env5_d (δ.bound 9) (δ.bound 8) (δ.bound 7) (δ.bound 5) (δ.bound 4) δ.free)
            σExt (fun _ => rfl) (δ.bound 3)).mp hForceK
        obtain_dep ⟨hAAFn, hAADom, hAFFn, hAFDom, hPairSpec⟩ := (arr_ext_spec_sat_l hEKext JK ξExt
          (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
          ((forcing_truth_l L hK hU _ (arr_ext_spec_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl)
            σExt ξExt hEnvVal).mp ⟨δ.bound 3, hp₀U, hForceK'⟩)
        have henMem : EK.mem (e (δ.bound 13)) (e (δ.bound 14)) :=
          (he (δ.bound 14) (e (δ.bound 13))).mpr ⟨_, hnωK, rfl⟩
        obtain_dep ⟨A', hA'Mem⟩ := (hAADom (e (δ.bound 13))).mp henMem
        obtain_dep ⟨f', hf'Mem⟩ := (hAFDom (e (δ.bound 13))).mp henMem
        obtain_dep ⟨hPredA', hf'Fn, hf'Surj⟩ := hPairSpec (e (δ.bound 13)) A' f' hA'Mem hf'Mem
        have hSoundK' : ∀ ξ, K.mem ξ (δ.bound 10) → ∀ τ, Entry_d K ξ τ (δ.bound 1) →
            ∀ α, K.mem α (δ.bound 11) → ∀ c_α c_ξ q,
              Check_d K (δ.bound 12) α c_α → Check_d K (δ.bound 12) ξ c_ξ →
              Entry_d K c_α q τ → ¬ K.mem q (δ.bound 2) →
              Below_d K (δ.bound 16) (δ.bound 15) (δ.bound 16) q (δ.bound 3) ∧
              Forces_d K (δ.bound 16) (δ.bound 15) (δ.bound 16) arr_mem_m
                (arr_env4_d c_α c_ξ (δ.bound 6) (δ.bound 4) (fun _ => δ.bound 16)) q :=
          fun ξ hξ τ hEnt α hα c_α c_ξ q hc1 hc2 hq1 hq2 =>
            let hS := hSoundK ξ hξ τ hEnt α hα c_α c_ξ q hc1 hc2 hq1 hq2
            ⟨hS.1, (forces_env_l (B := δ.bound 16) (R := δ.bound 15) (z := δ.bound 16) hK.1
              arr_mem_m arr_mem_m_freeClosed
              (arr_env4_d c_α c_ξ (δ.bound 6) (δ.bound 4) δ.free)
              (arr_env4_d c_α c_ξ (δ.bound 6) (δ.bound 4) (fun _ => δ.bound 16))
              (fun _ => rfl) q).mp hS.2⟩
        have hCompK' : ∀ ξ, K.mem ξ (δ.bound 10) → ∀ τ, Entry_d K ξ τ (δ.bound 1) →
            ∀ α, K.mem α (δ.bound 11) → ∀ c_ξ c_α r,
              Check_d K (δ.bound 12) ξ c_ξ → Check_d K (δ.bound 12) α c_α →
              Below_d K (δ.bound 16) (δ.bound 15) (δ.bound 16) r (δ.bound 3) →
              Forces_d K (δ.bound 16) (δ.bound 15) (δ.bound 16) arr_mem_m
                (arr_env4_d c_α c_ξ (δ.bound 6) (δ.bound 4) (fun _ => δ.bound 16)) r →
              ∃ q, Entry_d K c_α q τ ∧ Cmp_d K (δ.bound 16) (δ.bound 15) (δ.bound 16) r q :=
          fun ξ hξ τ hEnt α hα c_ξ c_α r hc1 hc2 hr hf =>
            hCompK ξ hξ τ hEnt α hα c_ξ c_α r hc1 hc2 hr
              ((forces_env_l (B := δ.bound 16) (R := δ.bound 15) (z := δ.bound 16) hK.1
                arr_mem_m arr_mem_m_freeClosed
                (arr_env4_d c_α c_ξ (δ.bound 6) (δ.bound 4) (fun _ => δ.bound 16))
                (arr_env4_d c_α c_ξ (δ.bound 6) (δ.bound 4) δ.free)
                (fun _ => rfl) r).mp hf)
        have hEqA' : ζ.bound 1 = A' := arr_row_eval_eq_l hK L hU (hEKext := hEKext) (J := JK)
          he₀U hp₀U e hi he hv (fun a ha => (hPerpDK.1 a ha).2.2) hFnDomK
          (fun ξ τ hξ hEnt => hNiceK ξ hξ τ hEnt) hFamK
          hSoundK' hCompK' hcnK hAFNK hAFVal hf'Fn hf'Surj hPredA'.1 hf'Mem hAFFn hAnVal
        exact hEqA' ▸ hPredA'
      · let r₀ := δ.bound 12
        have hr₀U : U r₀ := he₀U
        let ηP : Env K 4 :=
          (((⟨Fin.elim0, fun _ => δ.bound 16⟩ : Env K 0).push (δ.bound 16)).push (δ.bound 15)).push
            (δ.bound 2) |>.push (δ.bound 3)
        let ψP : UnarySchema 4 := {
          code := closedₛ[⟨(Formula.extensionalEq_freeClosed_iff _ _).mpr ⟨rfl, rfl⟩,
            below_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
            (Formula.existsMem_freeClosed _ _).mpr ⟨rfl, below_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl⟩⟩] .conj (.neg (Formula.extensionalEq .newest (.bound 4)))
            (.disj (below_m (.bound 4) (.bound 3) (.bound 4) .newest (.bound 1))
              (Formula.existsMem (.bound 2) (below_m (.bound 5) (.bound 4) (.bound 5) (.bound 1) .newest))) }
        have hψP v : ψP.denote ηP v ↔ v ≠ δ.bound 16 ∧
            (Below_d K (δ.bound 16) (δ.bound 15) (δ.bound 16) v (δ.bound 3) ∨
              ∃ a, K.mem a (δ.bound 2) ∧ Below_d K (δ.bound 16) (δ.bound 15) (δ.bound 16) v a) := by
          simp only [schema_eval, ψP, ηP, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
            Formula.satisfies_extensionalEq_iff_eq hK.1, Formula.satisfies_disj_iff,
            below_sat_l K hK.1, Formula.satisfies_existsMem_iff, Definitional.Term.eval_newest,
            Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
            Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push]
        obtain_dep ⟨D_bot, hDbot⟩ := ZF.separation_exists_d hK ψP ηP (δ.bound 16)
        have hDenseBot : Dense_d K (δ.bound 16) (δ.bound 15) (δ.bound 16) (fun v => K.mem v D_bot) r₀ := by
          intro u hu
          obtain_dep ⟨v, hvu, hvChoice⟩ := hPerpDK.2 u hu.1 hu.2.1
          exact ⟨v, hvu, (hDbot v).mpr ⟨hvu.1, (hψP v).mpr ⟨hvu.2.1, hvChoice⟩⟩⟩
        obtain_dep ⟨v, hvU, hvD⟩ := hU.meets r₀ hr₀U D_bot hDenseBot
        obtain_dep ⟨_, hvChoice⟩ := (hψP v).mp ((hDbot v).mp hvD).2
        obtain ⟨a, haAp, hva⟩ :
            ∃ a, K.mem a (δ.bound 2) ∧ Below_d K (δ.bound 16) (δ.bound 15) (δ.bound 16) v a := by
          rcases hvChoice with hvp₀ | ⟨a, haAp, hva⟩
          · exact False.elim (hp₀U (hU.upward v (δ.bound 3) hvU hp₀BK hvp₀.2.2))
          · exact ⟨a, haAp, hva⟩
        have haU : U a := hU.upward v a hvU (hPerpDK.1 a haAp).1 hva.2.2
        obtain_dep ⟨he₀η', τ₀, hτ₀F, hτ₀Cov⟩ := hTopCovK
        have hτ₀Nice := hNiceK (δ.bound 12) he₀η' τ₀ hτ₀F
        have hτ₀Name := lcoll_nice_sub_name_l hK he₀K hτ₀Nice
        obtain ⟨V₀, hV₀Val⟩ := name_value_l (R := δ.bound 15) (z := δ.bound 16) (U := U) hτ₀Name
        obtain ⟨hV₀Sub, hV₀Pt⟩ := lcoll_nice_sub_val_l L hK hU e hi he hv hτ₀Nice hV₀Val
        have hV₀Eq : V₀ = e (δ.bound 11) := by
          apply hEKext.eq_of_same_members
          intro x
          refine ⟨fun hx => hV₀Sub x hx, fun hx => ?_⟩
          obtain ⟨α, hακ, rfl⟩ := (he (δ.bound 11) x).mp hx
          obtain_dep ⟨c_α, hcα, _, _⟩ := zf_check_l K hK he₀K α
          exact (hV₀Pt α hακ).mpr ⟨c_α, a, hcα, hτ₀Cov α hακ c_α hcα a haAp, haU⟩
        have heκMem : EK.mem (e (δ.bound 11)) (ζ.bound 1) :=
          (ns_nice_fam_name_val_l L hK hU he₀U hFamK hAnVal (e (δ.bound 11))).mpr
            ⟨δ.bound 12, τ₀, he₀η', hτ₀F, hV₀Eq ▸ hV₀Val⟩
        refine ⟨fun B' hB' x hx => ?_, fun T hTκ hStatT => ?_⟩
        · obtain_dep ⟨ξ, τ, hξ, hEnt, hValτ⟩ := (ns_nice_fam_name_val_l L hK hU he₀U hFamK hAnVal B').mp hB'
          exact (lcoll_nice_sub_val_l L hK hU e hi he hv (hNiceK ξ hξ τ hEnt) hValτ).1 x hx
        · exact_pack ⟨e (δ.bound 11), T, heκMem, hStatT, fun _ h => h, hTκ⟩)
    hZF ρ O hNames he₀B he₀Bne hHypM
  exact (forces_env_l hZF.1 (ns_predense_fam_m (.bound 0) (.bound 1) : Formula 1 2)
    (ns_predense_fam_m_freeClosed _ _ rfl rfl) _ _
    (fun i => by cases i using Fin.cases <;> rfl) e₀).mp hFrc

end RowForcing

end YesMetaZFC.SetTheory.Pmax.Prep

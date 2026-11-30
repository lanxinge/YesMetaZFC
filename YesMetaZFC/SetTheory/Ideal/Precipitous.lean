import YesMetaZFC.SetTheory.Ideal.Dual
import YesMetaZFC.SetTheory.Ideal.QuotientOrder
import YesMetaZFC.SetTheory.Collapse.RelationRank
import YesMetaZFC.SetTheory.Collapse.RelationSequence
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureNormalization

/-! # Precipitous 理想、正规超滤对偶与无分支树秩函数

定义 Jech–Prikry 分割树刻画的内部 precipitous 理想 `Id_precipitous_d ω D J`：
1. 对偶为 κ-完备正规超滤的理想自动 precipitous（纯 ZF），从而每个可测基数都携带
   一个 κ-完备、非主、正规、precipitous 的非主理想（ZFDC）；
2. 若内部 ZFDC 模型中存在一列无分支分割树 `(S, F)`，则包含关系的尝试树内部良基，
   利用 `wr_exists_l` 在序数秩以下构造映射序列 `G : ⟨n, A⟩ ↦ (D → θ)`，
   满足沿细化分割在交点上严格递减，为 `GenericUltrapower.lean` 提供反证桥梁。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

private theorem eval_bound_eight_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 9)) :
    (Term.bound 8 : Term (d + 9)).eval ρ = ρ.bound 8 := rfl

private theorem eval_bound_nine_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 10)) :
    (Term.bound 9 : Term (d + 10)).eval ρ = ρ.bound 9 := rfl

private theorem successor_inj_l (hE : Extensional M) {ω j₁ j₂ k : M.Domain}
    (hω : M.IsOrdinal ω) (hj₁ : M.mem j₁ ω) (hj₂ : M.mem j₂ ω)
    (h₁ : M.SuccessorOf k j₁) (h₂ : M.SuccessorOf k j₂) : j₁ = j₂ := by
  have hj₂k := (h₂ j₂).mpr (Or.inr fun _ => Iff.rfl)
  have hj₁k := (h₁ j₁).mpr (Or.inr fun _ => Iff.rfl)
  rcases (h₁ j₂).mp hj₂k with hj₂₁ | hs₂₁
  · rcases (h₂ j₁).mp hj₁k with hj₁₂ | hs₁₂
    · exact False.elim ((hω.mem hj₁).wellOrder.linear.irrefl j₂ hj₂₁
        ((hω.mem hj₂).transitive j₁ hj₁₂ j₂ hj₂₁))
    · exact (hE.eq_of_same_members j₁ j₂ hs₁₂)
  · exact (hE.eq_of_same_members j₂ j₁ hs₂₁).symm

private theorem omega_zero_or_succ_l (hZF : M.Models ZF) {ω : M.Domain} (hω : M.IsOmega ω) :
    ∀ k, M.mem k ω → (∀ z, ¬ M.mem z k) ∨ ∃ m, M.mem m ω ∧ M.SuccessorOf k m := by
  let φ : UnarySchema 1 := {
    code := closedₛ .disj (.forallE (.neg (.mem .newest (.bound 1))))
      (.existsE (.conj (.mem .newest (.bound 2)) (Formula.isSuccessor (.bound 1) .newest))) }
  let ρ : Env M 1 := (⟨Fin.elim0, fun _ => ω⟩ : Env M 0).push ω
  have hφ k : φ.denote ρ k ↔ (∀ z, ¬ M.mem z k) ∨ ∃ m, M.mem m ω ∧ M.SuccessorOf k m := by
    simp only [schema_eval, φ, ρ, Formula.satisfies_disj_iff, Formula.satisfies_forall_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_mem_iff, Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_isSuccessor_iff,
      Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_two_push]
    rfl
  intro k hk
  refine (hφ k).mp (hω.induction (fun x => φ.denote ρ x) (ZF.separation_exists_d hZF φ ρ ω)
    (fun z hz => (hφ z).mpr (Or.inl hz))
    (fun m hm _ s hsm => (hφ s).mpr (Or.inr ⟨m, hm, hsm⟩)) k hk)

/-- ω 长度的一列逐渐细化的 `S` 以下 J-分割：对每个 `n ∈ ω`，`F(n)` 是 `S` 的 `J`-分割，
且当 `m = succ n` 时，`F(m)` 的每一项都包含于 `F(n)` 的某一项。 -/
def Id_part_seq_d (ω D J S F : M.Domain) : Prop :=
  Id_pos_d D J S ∧
  (∀ p, M.mem p F → ∃ n W, M.mem n ω ∧ KPair_d M p n W) ∧
  (∀ n, M.mem n ω → ∃ W, Rd_entry_d n W F) ∧
  (∀ n W₁ W₂, Rd_entry_d n W₁ F → Rd_entry_d n W₂ F → W₁ = W₂) ∧
  (∀ n W, M.mem n ω → Rd_entry_d n W F → Id_part_d D J S W) ∧
  (∀ n m Wn Wm B, M.mem n ω → M.SuccessorOf m n → Rd_entry_d n Wn F → Rd_entry_d m Wm F →
    M.mem B Wm → ∃ A, M.mem A Wn ∧ M.MemberSubset B A)

set_predicate id_part_seq_native_d / id_part_seq_m (ω D J S F) in M satisfies id_part_seq_native_sat_l :=
  ⟪Id_pos_d(D, J, S) ∧ (∀ x5 ∈ F,  ∃ x6 x7, x6 ∈ ω ∧ KPair_d(x5, x6, x7)) ∧ (∀ x8 ∈ ω, 
    ∃ x9, rd_entry0_sat_l(x8, x9, F)) ∧ (∀ x10 x11 x12, rd_entry0_sat_l(x10, x11, F) ∧ rd_entry0_sat_l(x10, x12, F) →
    Formula.satisfies_extensionalEq_iff_eq(x11, x12)) ∧ (∀ x13 ∈ ω,  ∀ x14, rd_entry0_sat_l(x13, x14, F) →
    Id_part_d(D, J, S, x14)) ∧ ∀ x15 ∈ ω,  ∀ x16, Formula.satisfies_isSuccessor_iff(x16, x15) →
    ∀ x17 x18, rd_entry0_sat_l(x15, x17, F) ∧ rd_entry0_sat_l(x16, x18, F) → ∀ x19 ∈ x18,  ∃ x20 ∈ x17, x19 ⊆ x20⟫

theorem id_part_seq_sat_l (hE : Extensional M) {d} (ρ : Env M d) (ω D J S F : Term d) :
    Formula.satisfies ρ (id_part_seq_m ω D J S F) ↔
      Id_part_seq_d (ω.eval ρ) (D.eval ρ) (J.eval ρ) (S.eval ρ) (F.eval ρ) := by
  simp only [id_part_seq_m, Id_part_seq_d, Formula.satisfies_conj_iff, id_pos_sat_l,
    Formula.satisfies_forallMem_iff, Formula.satisfies_exists_iff, Formula.satisfies_mem_iff,
    kpair_sat_l M hE, rd_entry0_sat_l hE, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_extensionalEq_iff_eq hE, id_part_sat_l hE, Formula.satisfies_isSuccessor_iff,
    Formula.satisfies_existsMem_iff, Formula.satisfies_subset_iff, Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_))))
  · exact ⟨fun h n W₁ W₂ h₁ h₂ => h n W₁ W₂ ⟨h₁, h₂⟩, fun h n W₁ W₂ ⟨h₁, h₂⟩ => h n W₁ W₂ h₁ h₂⟩
  · exact ⟨fun h n W hn hW => h n hn W hW, fun h n hn W hW => h n W hn hW⟩
  · exact ⟨fun h n m Wn Wm B hn hm hWn hWm hB => h n hn m hm Wn Wm ⟨hWn, hWm⟩ B hB,
      fun h n hn m hm Wn Wm ⟨hWn, hWm⟩ B hB => h n m Wn Wm B hn hm hWn hWm hB⟩

/-- 分割序列 `F` 中的一条降序列支 `B : ω → M` 且其全交非空。 -/
def Id_part_branch_d (ω F B : M.Domain) : Prop :=
  (∀ p, M.mem p B → ∃ n A, M.mem n ω ∧ KPair_d M p n A) ∧
  (∀ n, M.mem n ω → ∃ A, Rd_entry_d n A B) ∧
  (∀ n A₁ A₂, Rd_entry_d n A₁ B → Rd_entry_d n A₂ B → A₁ = A₂) ∧
  (∀ n W A, M.mem n ω → Rd_entry_d n W F → Rd_entry_d n A B → M.mem A W) ∧
  (∀ n m An Am, M.mem n ω → M.SuccessorOf m n → Rd_entry_d n An B → Rd_entry_d m Am B →
    M.MemberSubset Am An) ∧
  (∃ x, ∀ n A, M.mem n ω → Rd_entry_d n A B → M.mem x A)

set_predicate id_part_branch_native_d / id_part_branch_m (ω F B) in M satisfies id_part_branch_native_sat_l :=
  ⟪(∀ x3 ∈ B,  ∃ x4 x5, x4 ∈ ω ∧ KPair_d(x3, x4, x5)) ∧ (∀ x6 ∈ ω,  ∃ x7, rd_entry0_sat_l(x6, x7, B)) ∧
    (∀ x8 x9 x10, rd_entry0_sat_l(x8, x9, B) ∧ rd_entry0_sat_l(x8, x10, B) →
    Formula.satisfies_extensionalEq_iff_eq(x9, x10)) ∧ (∀ x11 ∈ ω,  ∀ x12 x13, rd_entry0_sat_l(x11, x12, F) ∧
    rd_entry0_sat_l(x11, x13, B) → x13 ∈ x12) ∧ (∀ x14 ∈ ω,  ∀ x15, Formula.satisfies_isSuccessor_iff(x15, x14) →
    ∀ x16 x17, rd_entry0_sat_l(x14, x16, B) ∧ rd_entry0_sat_l(x15, x17, B) → x17 ⊆ x16) ∧ ∃ x18,  ∀ x19 ∈ ω, 
    ∀ x20, rd_entry0_sat_l(x19, x20, B) → x18 ∈ x20⟫

theorem id_part_branch_sat_l (hE : Extensional M) {d} (ρ : Env M d) (ω F B : Term d) :
    Formula.satisfies ρ (id_part_branch_m ω F B) ↔
      Id_part_branch_d (ω.eval ρ) (F.eval ρ) (B.eval ρ) := by
  simp only [id_part_branch_m, Id_part_branch_d, Formula.satisfies_conj_iff,
    Formula.satisfies_forallMem_iff, Formula.satisfies_exists_iff, Formula.satisfies_mem_iff,
    kpair_sat_l M hE, rd_entry0_sat_l hE, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_extensionalEq_iff_eq hE, Formula.satisfies_isSuccessor_iff,
    Formula.satisfies_subset_iff, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
  · exact ⟨fun h n A₁ A₂ h₁ h₂ => h n A₁ A₂ ⟨h₁, h₂⟩, fun h n A₁ A₂ ⟨h₁, h₂⟩ => h n A₁ A₂ h₁ h₂⟩
  · exact ⟨fun h n W A hn hW hB => h n hn W A ⟨hW, hB⟩,
      fun h n hn W A ⟨hW, hB⟩ => h n W A hn hW hB⟩
  · exact ⟨fun h n m An Am hn hm hAn hAm => h n hn m hm An Am ⟨hAn, hAm⟩,
      fun h n hn m hm An Am ⟨hAn, hAm⟩ => h n m An Am hn hm hAn hAm⟩
  · exact exists_congr fun x => ⟨fun h n A hn hA => h n hn A hA, fun h n hn A hA => h n A hn hA⟩

/-- Jech–Prikry 意义下的 precipitous 理想：任一可数递减分割列均有非空交分支。 -/
set_predicate Id_precipitous_d / id_precipitous_m (ω D J) in M :=
  ⟪∀ S F, id_part_seq_sat_l(ω, D, J, S, F) → ∃ B, id_part_branch_sat_l(ω, F, B)⟫

/-- 纯 ZF 中，κ-完备超滤的对偶理想满足 `Id_precipitous_d`。 -/
theorem nm_dual_precipitous_l (hZF : M.Models ZF) {ω κ D U J : M.Domain}
    (hωκ : M.mem ω κ) (hu : FilterZF.Maximal_d (ℳ := M) D U)
    (hc : Ed_complete_d κ D U) (hDual : Id_dual_d D U J) :
    Id_precipitous_d ω D J := by
  have hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  have hpos := id_dual_maximal_pos_l hZF hDual hu
  intro S F hSeq
  let ρ : Env M 2 := ((⟨Fin.elim0, fun _ => F⟩ : Env M 0).push F).push U
  let φ : BinarySchema 2 := {
    code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 4))
      (.conj (.mem (.bound 1) .newest) (.mem (.bound 1) (.bound 3)))) }
  have hφ n A : φ.denote ρ n A ↔ ∃ W, Rd_entry_d n W F ∧ M.mem A W ∧ M.mem A U := by
    simp only [schema_eval, φ, ρ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      rd_entry0_sat_l hZF.1, Formula.satisfies_mem_iff, Definitional.Term.eval_newest,
      Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push,
      Term.eval_bound_four_push]
    rfl
  obtain ⟨B, hB, readB⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ
    (source := ω) (target := U)
    (fun n hn => by
      obtain ⟨W, hWn⟩ := hSeq.2.2.1 n hn
      have hW := hSeq.2.2.2.2.1 n W hn hWn
      obtain ⟨A, C, hAW, hCpos, hCA, _⟩ := hW.2.2.2 S hW.1 (fun _ h => h)
      have hAU : M.mem A U :=
        hu.1.2.2.1 C A ((hpos C).mpr hCpos) hCA (hW.2.1 A hAW).1.1
      exact ⟨A, (hφ n A).mpr ⟨W, hWn, hAW, hAU⟩⟩)
    (fun n hn A₁ A₂ h₁ h₂ => by
      obtain ⟨W₁, hW₁, hA₁W, hA₁U⟩ := (hφ n A₁).mp h₁
      obtain ⟨W₂, hW₂, hA₂W, hA₂U⟩ := (hφ n A₂).mp h₂
      have hWeq : W₁ = W₂ := hSeq.2.2.2.1 n W₁ W₂ hW₁ hW₂
      subst W₂
      have hPart := hSeq.2.2.2.2.1 n W₁ hn hW₁
      obtain ⟨C, hCU, hCA₁, hCA₂⟩ := hu.1.2.2.2 A₁ A₂ hA₁U hA₂U
      exact hPart.unique_parent_l ((hpos C).mp hCU) hA₁W hA₂W hCA₁ hCA₂)
    (fun n A _ h => by obtain ⟨_, _, _, hAU⟩ := (hφ n A).mp h; exact hAU)
  have hB0 : Fn0_d ω U B := fn0_of_function_l hKP hB
  obtain ⟨x, _, hxB⟩ := ed_countable_l hωκ hu.2.1 hc B hB0
  refine ⟨B, fun p hp => ?_, fun n hn => hB0.2.1 n hn |>.imp fun A h => h.2,
    fun n A₁ A₂ h₁ h₂ => hB0.2.2 n (hB0.bound_l h₁).1 A₁ (hB0.bound_l h₁).2 A₂ (hB0.bound_l h₂).2 h₁ h₂,
    fun n W A hn hWn hnA => ?_, fun n m An Am hn hm hnAn hmAm => ?_,
    ⟨x, fun n A hn hnA => hxB n A hn hnA⟩⟩
  · obtain ⟨n, hn, A, _, hkp⟩ := hB0.1 p hp
    exact ⟨n, A, hn, hkp⟩
  · obtain ⟨W', hW', hAW', _⟩ := (hφ n A).mp ((readB n A).mp hnA).2
    have heq : W' = W := hSeq.2.2.2.1 n W' W hW' hWn
    exact heq ▸ hAW'
  · obtain ⟨Wn, hWn, hAnWn, _⟩ := (hφ n An).mp ((readB n An).mp hnAn).2
    obtain ⟨Wm, hWm, hAmWm, hAmU⟩ := (hφ m Am).mp ((readB m Am).mp hmAm).2
    obtain ⟨A', hA'Wn, hAmA'⟩ := hSeq.2.2.2.2.2 n m Wn Wm Am hn hm hWn hWm hAmWm
    have hPart := hSeq.2.2.2.2.1 n Wn hn hWn
    have hA'U : M.mem A' U :=
      hu.1.2.2.1 Am A' hAmU hAmA' (hPart.2.1 A' hA'Wn).1.1
    obtain ⟨C, hCU, hCAn, hCA'⟩ := hu.1.2.2.2 An A'
      ((hpos An).mpr (hPart.2.1 An hAnWn).1) hA'U
    have heq : An = A' := hPart.unique_parent_l ((hpos C).mp hCU) hAnWn hA'Wn hCAn hCA'
    exact heq ▸ hAmA'

/-- ZFDC 中，任何可测基数 κ 上都存在非主、κ-完备、正规且 precipitous 的理想。 -/
theorem measurable_dual_precipitous_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (hZFDC : M.Models ZFDC) {κ : M.Domain} (hm : Measurable_d I κ) :
    ∃ ω U J, M.IsOmega ω ∧ M.mem ω κ ∧ Id_dual_d κ U J ∧ Id_ideal_d κ J ∧
      Id_nonprincipal_d κ J ∧ Id_complete_d κ κ J ∧ Id_normal_d κ J ∧ Id_precipitous_d ω κ J := by
  have hZF := ZFDC.models_zf_l hZFDC
  have ⟨_, ω, _, hω, hωκ, _, _, _⟩ := hm
  obtain ⟨U, hu, hn, hc, hnorm⟩ := measurable_normal_l I hZFDC hm
  obtain ⟨J, hDual⟩ := id_dual_of_filter_exists_l hZF κ U
  have hId := (id_dual_ideal_iff_filter_l hZF hDual hu.1.1).mp ⟨hu.1, hu.2.1⟩
  have hNonp := id_dual_nonprincipal_l hZF hDual hu hn
  have hComp := id_dual_complete_l hZF hDual hc
  have hNorm := id_dual_normal_l hZF hDual hu hnorm
  have hPrec := nm_dual_precipitous_l hZF hωκ hu hc hDual
  exact ⟨ω, U, J, hω, hωκ, hDual, hId, hNonp, hComp, hNorm, hPrec⟩

private set_predicate wf_desc_ω_native_d / wf_desc_ω_m (ω R f) in M satisfies wf_desc_ω_native_sat_l :=
  ⟪∀ x3 ∈ ω,  ∀ x4 ∈ ω, Formula.satisfies_isSuccessor_iff(x4, x3) → ∀ x5 x6, rd_entry0_sat_l(x3, x5, f) ∧
    rd_entry0_sat_l(x4, x6, f) → rd_entry0_sat_l(x6, x5, R)⟫

private theorem wf_desc_ω_sat_l (hE : Extensional M) {d} (ρ : Env M d) (ω R f : Term d) :
    Formula.satisfies ρ (wf_desc_ω_m ω R f) ↔
      ∀ i, M.mem i (ω.eval ρ) → ∀ j, M.mem j (ω.eval ρ) → M.SuccessorOf j i →
        ∀ u v, Rd_entry_d i u (f.eval ρ) → Rd_entry_d j v (f.eval ρ) → Rd_entry_d v u (R.eval ρ) := by
  simp only [wf_desc_ω_m, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_isSuccessor_iff, Formula.satisfies_forall_iff, Formula.satisfies_conj_iff,
    rd_entry0_sat_l hE, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  exact ⟨fun h i hi j hj hm u v hu hv => h i hi j hj hm u v ⟨hu, hv⟩,
    fun h i hi j hj hm u v ⟨hu, hv⟩ => h i hi j hj hm u v hu hv⟩

private set_predicate g_val_cond_native_d / g_val_cond_m (rk α D n A x y) in M satisfies g_val_cond_native_sat_l :=
  ⟪x ∈ D ∧ ((x ∈ A ∧ (∃ p t, KPair_d(p, n, A) ∧ KPair_d(t, x, p) ∧ rd_entry0_sat_l(t, y, rk))) ∨
    (¬ x ∈ A ∧ Formula.satisfies_extensionalEq_iff_eq(y, α)))⟫

private theorem g_val_cond_sat_l (hE : Extensional M) {d} (ρ : Env M d)
    (rk α D n A x y : Term d) :
    Formula.satisfies ρ (g_val_cond_m rk α D n A x y) ↔
      M.mem (x.eval ρ) (D.eval ρ) ∧
        ((M.mem (x.eval ρ) (A.eval ρ) ∧ ∃ p t, KPair_d M p (n.eval ρ) (A.eval ρ) ∧
            KPair_d M t (x.eval ρ) p ∧ Rd_entry_d t (y.eval ρ) (rk.eval ρ)) ∨
          (¬ M.mem (x.eval ρ) (A.eval ρ) ∧ y.eval ρ = α.eval ρ)) := by
  simp only [g_val_cond_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_disj_iff, Formula.satisfies_exists_iff, kpair_sat_l M hE,
    rd_entry0_sat_l hE, Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hE,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]

/-- ZFDC 中，无分支分割树 `(S, F)` 的尝试关系内部良基，从而按秩给出每步严格点态下降的函数族。 -/
theorem id_no_branch_rank_l (hZFDC : M.Models ZFDC) {ω D J S F : M.Domain}
    (hω : M.IsOmega ω) (hSeq : Id_part_seq_d ω D J S F)
    (hNo : ¬ ∃ B, Id_part_branch_d ω F B) :
    ∃ θ F_Dθ Dom_G G,
      M.IsOrdinal θ ∧
      (∀ g, M.mem g F_Dθ ↔ Fn0_d D θ g) ∧
      Fn0_d Dom_G F_Dθ G ∧
      (∀ p, M.mem p Dom_G ↔ ∃ n A Wn,
        M.mem n ω ∧ Rd_entry_d n Wn F ∧ M.mem A Wn ∧ KPair_d M p n A) ∧
      (∀ n m Wn Wm A B p q g₁ g₂,
        M.mem n ω → M.SuccessorOf m n → Rd_entry_d n Wn F → Rd_entry_d m Wm F →
        M.mem A Wn → M.mem B Wm → M.MemberSubset B A →
        KPair_d M p n A → KPair_d M q m B →
        Rd_entry_d p g₁ G → Rd_entry_d q g₂ G →
        ∀ x, M.mem x B → ∀ y₁ y₂, Rd_entry_d x y₁ g₁ → Rd_entry_d x y₂ g₂ → M.mem y₂ y₁) := by
  have hZF := ZFDC.models_zf_l hZFDC
  have hKP := ZF.modelsKP hZF
  have hDC := ZFDC.dc_l hZFDC hω
  let I := kp_pair_l hKP
  obtain ⟨P_D, hP_D⟩ := ZF.exists_powerSet hZF D
  obtain ⟨PP_D, hPP_D⟩ := ZF.exists_powerSet hZF P_D
  have hF : Fn0_d ω PP_D F := by
    refine ⟨fun p hp => ?_, fun n hn => hSeq.2.2.1 n hn |>.imp fun W h => ⟨(hPP_D W).mpr ?_, h⟩,
      fun n _ W₁ _ W₂ _ h₁ h₂ => hSeq.2.2.2.1 n W₁ W₂ h₁ h₂⟩
    · obtain ⟨n, W, hn, hkp⟩ := hSeq.2.1 p hp
      refine ⟨n, hn, W, (hPP_D W).mpr fun A hA => ?_, hkp⟩
      exact (hP_D A).mpr ((hSeq.2.2.2.2.1 n W hn ⟨p, hkp, hp⟩).2.1 A hA).1.1
    · intro A hA
      exact (hP_D A).mpr ((hSeq.2.2.2.2.1 n W hn h).2.1 A hA).1.1
  have hF_fn := fn0_function_l hKP hF
  obtain ⟨ranF, hranF⟩ := ZF.exists_range_of_setFunction hZF I hF_fn.1 hF_fn.2.1
  obtain ⟨U_W, hUW⟩ := KP.exists_union hKP ranF
  obtain ⟨Prod_ωU, hProd_ωU⟩ := ZF.exists_cartesianProduct hZF I ω U_W
  obtain ⟨Prod_T, hProd_T⟩ := ZF.exists_cartesianProduct hZF I D Prod_ωU
  let φDom : UnarySchema 1 := {
    code := closedₛ .existsE (.existsE (.existsE (.conj (kpair_m (.bound 3) (.bound 2) (.bound 1))
      (.conj (rd_entry0_m (.bound 2) .newest (.bound 4)) (.mem (.bound 1) .newest))))) }
  let ρDom : Env M 1 := (⟨Fin.elim0, fun _ => F⟩ : Env M 0).push F
  obtain ⟨Dom_G, hDom_G⟩ := ZF.separation_exists_d hZF φDom ρDom Prod_ωU
  have specDom p : M.mem p Dom_G ↔ ∃ n A Wn,
      M.mem n ω ∧ Rd_entry_d n Wn F ∧ M.mem A Wn ∧ KPair_d M p n A := by
    refine (hDom_G p).trans ?_
    simp only [schema_read, φDom, ρDom, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      kpair_sat_l M hZF.1, rd_entry0_sat_l hZF.1, Formula.satisfies_mem_iff,
      Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_two_push,
      Term.eval_bound_three_push, Term.eval_bound_four_push]
    constructor
    · rintro ⟨hp, n, A, Wn, hkp, hnWn, hAWn⟩
      obtain ⟨n', hn', A', _, hkp'⟩ := (hProd_ωU p).mp hp
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hkp hkp'
      exact ⟨n, A, Wn, hn', hnWn, hAWn, hkp⟩
    · rintro ⟨n, A, Wn, hn, hnWn, hAWn, hkp⟩
      have hWnran : M.mem Wn ranF := (hranF Wn).mpr ⟨n, let ⟨q, hq, hqF⟩ := hnWn; ⟨q, hq, hqF⟩⟩
      have hAUW : M.mem A U_W := (hUW A).mpr ⟨Wn, hWnran, hAWn⟩
      exact ⟨(hProd_ωU p).mpr ⟨n, hn, A, hAUW, hkp⟩, n, A, Wn, hkp, hnWn, hAWn⟩
  let φT : UnarySchema 1 := {
    code := closedₛ .existsE (.existsE (.existsE (.existsE (.conj (.mem (.bound 2) (.bound 5))
      (.conj (kpair_m (.bound 4) (.bound 3) (.bound 2))
        (.conj (kpair_m (.bound 2) (.bound 1) .newest) (.mem (.bound 3) .newest))))))) }
  let ρT : Env M 1 := (⟨Fin.elim0, fun _ => Dom_G⟩ : Env M 0).push Dom_G
  obtain ⟨T, hT⟩ := ZF.separation_exists_d hZF φT ρT Prod_T
  have specT t : M.mem t T ↔ ∃ x p n A Wn,
      M.mem x D ∧ M.mem n ω ∧ Rd_entry_d n Wn F ∧ M.mem A Wn ∧
        M.mem x A ∧ KPair_d M p n A ∧ KPair_d M t x p := by
    refine (hT t).trans ?_
    simp only [schema_read, φT, ρT, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, kpair_sat_l M hZF.1, Definitional.Term.eval_newest,
      Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push,
      Term.eval_bound_four_push, Term.eval_bound_five_push]
    constructor
    · rintro ⟨ht, x, p, n, A, hpD, hkp_t, hkp_p, hxA⟩
      obtain ⟨x', hx'D, p', _, hkp_t'⟩ := (hProd_T t).mp ht
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hkp_t hkp_t'
      obtain ⟨n', A', Wn, hn', hnWn, hAWn, hkp_p'⟩ := (specDom p).mp hpD
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hkp_p hkp_p'
      exact ⟨x, p, n, A, Wn, hx'D, hn', hnWn, hAWn, hxA, hkp_p, hkp_t⟩
    · rintro ⟨x, p, n, A, Wn, hxD, hn, hnWn, hAWn, hxA, hkp_p, hkp_t⟩
      have hWnran : M.mem Wn ranF := (hranF Wn).mpr ⟨n, let ⟨q, hq, hqF⟩ := hnWn; ⟨q, hq, hqF⟩⟩
      have hAUW : M.mem A U_W := (hUW A).mpr ⟨Wn, hWnran, hAWn⟩
      have hpProd : M.mem p Prod_ωU := (hProd_ωU p).mpr ⟨n, hn, A, hAUW, hkp_p⟩
      exact ⟨(hProd_T t).mpr ⟨x, hxD, p, hpProd, hkp_t⟩, x, p, n, A,
        (specDom p).mpr ⟨n, A, Wn, hn, hnWn, hAWn, hkp_p⟩, hkp_t, hkp_p, hxA⟩
  let φRT : BinarySchema 0 := {
    code := closedₛ .existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE
      (.conj (kpair_m (.bound 8) (.bound 6) (.bound 5))
        (.conj (kpair_m (.bound 7) (.bound 6) (.bound 4))
          (.conj (kpair_m (.bound 5) (.bound 3) (.bound 1))
            (.conj (kpair_m (.bound 4) (.bound 2) .newest)
              (.conj (Formula.isSuccessor (.bound 3) (.bound 2))
                (Formula.subset (.bound 1) .newest)))))))))))) }
  let ρRT : Env M 0 := ⟨Fin.elim0, fun _ => T⟩
  have hφRT u v : φRT.denote ρRT u v ↔ ∃ x p₁ p₂ m n B A,
      KPair_d M u x p₁ ∧ KPair_d M v x p₂ ∧ KPair_d M p₁ m B ∧ KPair_d M p₂ n A ∧
        M.SuccessorOf m n ∧ M.MemberSubset B A := by
    simp only [schema_eval, φRT, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      kpair_sat_l M hZF.1, Formula.satisfies_isSuccessor_iff, Formula.satisfies_subset_iff,
      Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_two_push,
      Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push,
      Term.eval_bound_six_push, Term.eval_bound_seven_push, eval_bound_eight_push]
    rfl
  obtain ⟨R_T, _, hR_T⟩ := ZF.exists_setRelationOn_of_denote hZF I φRT ρRT T
  have specRT u v : Rd_entry_d u v R_T ↔ M.mem u T ∧ M.mem v T ∧
      ∃ x p₁ p₂ m n B A, KPair_d M u x p₁ ∧ KPair_d M v x p₂ ∧
        KPair_d M p₁ m B ∧ KPair_d M p₂ n A ∧ M.SuccessorOf m n ∧ M.MemberSubset B A :=
    (hR_T u v).trans (and_congr_right fun _ => and_congr_right fun _ => hφRT u v)
  have hwT : Wf_rel_d T R_T := by
    apply wf_of_no_desc_l hZF hDC
    intro d hd_fn hd_desc
    obtain ⟨o, ho, hoω⟩ := hω.1.1
    obtain ⟨F_ωT, hF_ωT⟩ := ZF.exists_functionSpace hZF I ω T
    have hFωT_fn f : M.mem f F_ωT ↔ Fn0_d ω T f :=
      (hF_ωT f).trans ⟨fn0_of_function_l hKP, fn0_function_l hKP⟩
    let φSω : UnarySchema 4 := {
      code := closedₛ .existsE (.conj (.mem .newest (.bound 4)) (.conj (wf_desc_ω_m (.bound 5) (.bound 3) .newest)
        (.existsE (.existsE (.existsE (.existsE (.conj (rd_entry0_m (.bound 6) (.bound 3) (.bound 4))
          (.conj (kpair_m .newest (.bound 5) (.bound 1))
            (kpair_m (.bound 3) (.bound 2) .newest))))))))) }
    let ρSω : Env M 4 :=
      (((⟨Fin.elim0, fun _ => ω⟩ : Env M 0).push ω).push F_ωT).push R_T |>.push o
    obtain ⟨S_ω, hS_ω⟩ := ZF.separation_exists_d hZF φSω ρSω ω
    have specSω n : M.mem n S_ω ↔ M.mem n ω ∧ ∃ d', Fn0_d ω T d' ∧ Wf_desc_d R_T d' ∧
        ∃ u x A p, Rd_entry_d o u d' ∧ KPair_d M p n A ∧ KPair_d M u x p := by
      refine (hS_ω n).trans (and_congr_right fun _ => ?_)
      simp only [schema_read, φSω, ρSω, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_mem_iff, wf_desc_ω_sat_l hZF.1, rd_entry0_sat_l hZF.1,
        kpair_sat_l M hZF.1, Definitional.Term.eval_newest, Term.eval_bound_one_push,
        Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push,
        Term.eval_bound_five_push, Term.eval_bound_six_push]
      constructor
      · rintro ⟨d', hd'F, hdesc, u, x, A, p, ho_u, hkp_p, hkp_u⟩
        have hd'0 := (hFωT_fn d').mp hd'F
        refine ⟨d', hd'0, fun i j x' y' hm hx' hy' => ?_, u, x, A, p, ho_u, hkp_p, hkp_u⟩
        have hiω := (hd'0.bound_l hx').1
        have hjω := (hd'0.bound_l hy').1
        exact hdesc i hiω j hjω hm x' y' hx' hy'
      · rintro ⟨d', hd'0, hdesc, u, x, A, p, ho_u, hkp_p, hkp_u⟩
        exact ⟨d', (hFωT_fn d').mpr hd'0, fun i _ j _ hm x' y' hx' hy' => hdesc i j x' y' hm hx' hy',
          u, x, A, p, ho_u, hkp_p, hkp_u⟩
    have hSω_ne : ∃ n, M.mem n S_ω := by
      obtain ⟨u₀, hu₀T, ho_u₀⟩ := hd_fn.2.1 o hoω
      obtain ⟨x₀, p₀, n₀, A₀, _, _, hn₀, _, _, _, hkp_p₀, hkp_u₀⟩ := (specT u₀).mp hu₀T
      exact ⟨n₀, (specSω n₀).mpr ⟨hn₀, d, hd_fn, hd_desc, u₀, x₀, A₀, p₀, ho_u₀, hkp_p₀, hkp_u₀⟩⟩
    obtain ⟨n₀, hn₀S, hn₀_min⟩ := (hω.isOrdinal hKP).wellOrder.least S_ω
      (fun n hn => ((specSω n).mp hn).1) hSω_ne
    obtain ⟨hn₀ω, d', hd', hdesc', u₀, x₀, A₀, p₀, ho_u₀, hkp_p₀, hkp_u₀⟩ := (specSω n₀).mp hn₀S
    have hu₀T : M.mem u₀ T := (hd'.bound_l ho_u₀).2
    rcases omega_zero_or_succ_l hZF hω n₀ hn₀ω with hn₀_empty | ⟨m, hmω, hn₀m⟩
    · have hn₀o : n₀ = o := hZF.1.eq_of_same_members n₀ o fun z => iff_of_false (hn₀_empty z) (ho z)
      subst n₀
      let φInd : UnarySchema 2 := {
        code := closedₛ .existsE (.existsE (.existsE (.conj (rd_entry0_m (.bound 3) (.bound 2) (.bound 5))
          (.conj (kpair_m .newest (.bound 3) (.bound 1))
            (kpair_m (.bound 2) (.bound 4) .newest))))) }
      let ρInd : Env M 2 := ((⟨Fin.elim0, fun _ => d'⟩ : Env M 0).push d').push x₀
      have hφInd k : φInd.denote ρInd k ↔
          ∃ u A p, Rd_entry_d k u d' ∧ KPair_d M p k A ∧ KPair_d M u x₀ p := by
        simp only [schema_eval, φInd, ρInd, Formula.satisfies_exists_iff,
          Formula.satisfies_conj_iff, rd_entry0_sat_l hZF.1, kpair_sat_l M hZF.1,
          Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_two_push,
          Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push]
        rfl
      have hAllK_raw : ∀ k, M.mem k ω → φInd.denote ρInd k := by
        apply hω.induction (fun k => φInd.denote ρInd k) (ZF.separation_exists_d hZF φInd ρInd ω)
        · intro z hz
          have hzo : z = o := hZF.1.eq_of_same_members z o fun x => iff_of_false (hz x) (ho x)
          exact hzo ▸ (hφInd o).mpr ⟨u₀, A₀, p₀, ho_u₀, hkp_p₀, hkp_u₀⟩
        · intro k hk ih k' hkk'
          obtain ⟨u, A, p, hku, hkp_p, hkp_u⟩ := (hφInd k).mp ih
          obtain ⟨s, hsk, hsω⟩ := hω.1.2 k hk
          have hk's : k' = s := hZF.1.eq_of_same_members k' s fun z => (hkk' z).trans (hsk z).symm
          have hk'ω : M.mem k' ω := hk's ▸ hsω
          obtain ⟨u', hu'T, hk'u'⟩ := hd'.2.1 k' hk'ω
          have hRT := hdesc' k k' u u' hkk' hku hk'u'
          obtain ⟨_, _, x', p₁, p₂, m, n, B, A', hkp_u', hkp_u'', hkp_p₁, hkp_p₂, hmn, _⟩ :=
            (specRT u' u).mp hRT
          obtain ⟨rfl, rfl⟩ := kpair_injective_l M hkp_u'' hkp_u
          obtain ⟨rfl, rfl⟩ := kpair_injective_l M hkp_p₂ hkp_p
          have hmk' : m = k' := hZF.1.eq_of_same_members m k' fun z => (hmn z).trans (hkk' z).symm
          subst m
          exact (hφInd k').mpr ⟨u', B, p₁, hk'u', hkp_p₁, hkp_u'⟩
      let φB : BinarySchema 2 := {
        code := closedₛ .existsE (.existsE (.conj (rd_entry0_m (.bound 3) (.bound 1) (.bound 5))
          (.conj (kpair_m .newest (.bound 3) (.bound 2))
            (kpair_m (.bound 1) (.bound 4) .newest)))) }
      have hφB k A : φB.denote ρInd k A ↔
          ∃ u p, Rd_entry_d k u d' ∧ KPair_d M p k A ∧ KPair_d M u x₀ p := by
        simp only [schema_eval, φB, ρInd, Formula.satisfies_exists_iff,
          Formula.satisfies_conj_iff, rd_entry0_sat_l hZF.1, kpair_sat_l M hZF.1,
          Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_two_push,
          Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push]
        rfl
      obtain ⟨B_seq, hB_seq, readB⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φB ρInd
        (source := ω) (target := U_W)
        (fun k hk => by
          obtain ⟨u, A, p, hku, hkp_p, hkp_u⟩ := (hφInd k).mp (hAllK_raw k hk)
          exact ⟨A, (hφB k A).mpr ⟨u, p, hku, hkp_p, hkp_u⟩⟩)
        (fun k hk A₁ A₂ h₁ h₂ => by
          obtain ⟨u₁, p₁, hku₁, hkp_p₁, hkp_u₁⟩ := (hφB k A₁).mp h₁
          obtain ⟨u₂, p₂, hku₂, hkp_p₂, hkp_u₂⟩ := (hφB k A₂).mp h₂
          have hu12 : u₁ = u₂ :=
            hd'.2.2 k hk u₁ (hd'.bound_l hku₁).2 u₂ (hd'.bound_l hku₂).2 hku₁ hku₂
          subst u₂
          obtain ⟨_, rfl⟩ := kpair_injective_l M hkp_u₁ hkp_u₂
          exact (kpair_injective_l M hkp_p₁ hkp_p₂).2)
        (fun k A hk h => by
          obtain ⟨u, p, hku, hkp_p, hkp_u⟩ := (hφB k A).mp h
          obtain ⟨_, _, n', A', Wn', _, _, hn'Wn, hA'Wn, _, hkp_p', hkp_u'⟩ :=
            (specT u).mp (hd'.bound_l hku).2
          obtain ⟨_, rfl⟩ := kpair_injective_l M hkp_u hkp_u'
          obtain ⟨rfl, rfl⟩ := kpair_injective_l M hkp_p hkp_p'
          exact (hUW A).mpr ⟨Wn', (hranF Wn').mpr ⟨k, let ⟨q, hq, hqF⟩ := hn'Wn; ⟨q, hq, hqF⟩⟩, hA'Wn⟩)
      have hB0 : Fn0_d ω U_W B_seq := fn0_of_function_l hKP hB_seq
      refine False.elim (hNo ⟨B_seq, fun p hp => ?_, fun k hk => hB0.2.1 k hk |>.imp fun A h => h.2,
        fun k A₁ A₂ h₁ h₂ => hB0.2.2 k (hB0.bound_l h₁).1 A₁ (hB0.bound_l h₁).2 A₂ (hB0.bound_l h₂).2 h₁ h₂,
        fun k W A hk hkW hkA => ?_, fun k m Ak Am hk hmk hkAk hmAm => ?_, ⟨x₀, fun k A hk hkA => ?_⟩⟩)
      · obtain ⟨k, hk, A, _, hkp⟩ := hB0.1 p hp
        exact ⟨k, A, hk, hkp⟩
      · obtain ⟨u, p, hku, hkp_p, hkp_u⟩ := (hφB k A).mp ((readB k A).mp hkA).2
        obtain ⟨_, _, k', A', W', _, _, hk'W', hA'W', _, hkp_p', hkp_u'⟩ :=
          (specT u).mp (hd'.bound_l hku).2
        obtain ⟨_, rfl⟩ := kpair_injective_l M hkp_u hkp_u'
        obtain ⟨rfl, rfl⟩ := kpair_injective_l M hkp_p hkp_p'
        exact hSeq.2.2.2.1 k W' W hk'W' hkW ▸ hA'W'
      · obtain ⟨u_k, p_k, hku, hkp_pk, hkp_uk⟩ := (hφB k Ak).mp ((readB k Ak).mp hkAk).2
        obtain ⟨u_m, p_m, hmu, hkp_pm, hkp_um⟩ := (hφB m Am).mp ((readB m Am).mp hmAm).2
        obtain ⟨_, _, x₁, p₁, p₂, m', k', B', A', hkp_um', hkp_uk', hkp_p₁, hkp_p₂, _, hBA'⟩ :=
          (specRT u_m u_k).mp (hdesc' k m u_k u_m hmk hku hmu)
        obtain ⟨_, rfl⟩ := kpair_injective_l M hkp_um hkp_um'
        obtain ⟨_, rfl⟩ := kpair_injective_l M hkp_uk hkp_uk'
        obtain ⟨_, rfl⟩ := kpair_injective_l M hkp_pm hkp_p₁
        obtain ⟨_, rfl⟩ := kpair_injective_l M hkp_pk hkp_p₂
        exact hBA'
      · obtain ⟨u, p, hku, hkp_p, hkp_u⟩ := (hφB k A).mp ((readB k A).mp hkA).2
        obtain ⟨x', _, k', A', _, _, _, _, _, hx'A', hkp_p', hkp_u'⟩ :=
          (specT u).mp (hd'.bound_l hku).2
        obtain ⟨hx_eq, rfl⟩ := kpair_injective_l M hkp_u hkp_u'
        obtain ⟨_, hA_eq⟩ := kpair_injective_l M hkp_p hkp_p'
        exact hx_eq.symm ▸ hA_eq.symm ▸ hx'A'
    · obtain ⟨_, p₀', n₀', A₀', Wn₀, hx₀D, _, hn₀Wn₀, hA₀Wn₀, hx₀A₀, hkp_p₀', hkp_u₀'⟩ :=
        (specT u₀).mp hu₀T
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hkp_u₀ hkp_u₀'
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hkp_p₀ hkp_p₀'
      obtain ⟨Wm, hmWm⟩ := hSeq.2.2.1 m hmω
      obtain ⟨A_prev, hAprevWm, hA₀Aprev⟩ :=
        hSeq.2.2.2.2.2 m n₀ Wm Wn₀ A₀ hmω hn₀m hmWm hn₀Wn₀ hA₀Wn₀
      obtain ⟨p_prev, hkp_pprev⟩ := kp_pair_l hKP |>.total m A_prev
      obtain ⟨u_prev, hkp_uprev⟩ := kp_pair_l hKP |>.total x₀ p_prev
      have hu_prevT : M.mem u_prev T := (specT u_prev).mpr
        ⟨x₀, p_prev, m, A_prev, Wm, hx₀D, hmω, hmWm, hAprevWm, hA₀Aprev x₀ hx₀A₀,
          hkp_pprev, hkp_uprev⟩
      have hRT_step : Rd_entry_d u₀ u_prev R_T := (specRT u₀ u_prev).mpr
        ⟨hu₀T, hu_prevT, x₀, p₀, p_prev, n₀, m, A₀, A_prev,
          hkp_u₀, hkp_uprev, hkp_p₀, hkp_pprev, hn₀m, hA₀Aprev⟩
      let ρShift : Env M 3 := (((⟨Fin.elim0, fun _ => ω⟩ : Env M 0).push ω).push u_prev).push d'
      let φShift : BinarySchema 3 := {
        code := closedₛ .disj (.conj (.forallE (.neg (.mem .newest (.bound 2))))
            (Formula.extensionalEq .newest (.bound 3)))
          (.existsE (.conj (.mem .newest (.bound 5))
            (.conj (Formula.isSuccessor (.bound 2) .newest)
              (rd_entry0_m .newest (.bound 1) (.bound 3))))) }
      have hφShift k u : φShift.denote ρShift k u ↔
          ((∀ z, ¬ M.mem z k) ∧ u = u_prev) ∨
            (∃ j, M.mem j ω ∧ M.SuccessorOf k j ∧ Rd_entry_d j u d') := by
        simp only [schema_eval, φShift, ρShift, Formula.satisfies_disj_iff,
          Formula.satisfies_conj_iff, Formula.satisfies_forall_iff, Formula.satisfies_neg_iff,
          Formula.satisfies_mem_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
          Formula.satisfies_exists_iff, Formula.satisfies_isSuccessor_iff, rd_entry0_sat_l hZF.1,
          Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
          Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_five_push]
        rfl
      obtain ⟨d'', hd'', read_d''⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φShift ρShift
        (source := ω) (target := T)
        (fun k hk => by
          rcases omega_zero_or_succ_l hZF hω k hk with hk0 | ⟨j, hjω, hkj⟩
          · exact ⟨u_prev, (hφShift k u_prev).mpr (Or.inl ⟨hk0, rfl⟩)⟩
          · obtain ⟨u, _, hju⟩ := hd'.2.1 j hjω
            exact ⟨u, (hφShift k u).mpr (Or.inr ⟨j, hjω, hkj, hju⟩)⟩)
        (fun k _ u₁ u₂ h₁ h₂ => by
          rcases (hφShift k u₁).mp h₁ with h₁ | ⟨j₁, hj₁ω, hkj₁, hju₁⟩ <;>
            rcases (hφShift k u₂).mp h₂ with h₂ | ⟨j₂, hj₂ω, hkj₂, hju₂⟩
          · exact h₁.2.trans h₂.2.symm
          · exact False.elim (h₁.1 j₂ (hkj₂.predecessor_mem))
          · exact False.elim (h₂.1 j₁ (hkj₁.predecessor_mem))
          · have heq := successor_inj_l hZF.1 (hω.isOrdinal hKP) hj₁ω hj₂ω hkj₁ hkj₂
            subst j₂
            exact hd'.2.2 j₁ hj₁ω u₁ (hd'.bound_l hju₁).2 u₂ (hd'.bound_l hju₂).2 hju₁ hju₂)
        (fun k u _ h => by
          rcases (hφShift k u).mp h with h | ⟨j, _, _, hju⟩
          · exact h.2 ▸ hu_prevT
          · exact (hd'.bound_l hju).2)
      have hd''0 : Fn0_d ω T d'' := fn0_of_function_l hKP hd''
      have hdesc'' : Wf_desc_d R_T d'' := by
        intro i k u v hki hiu hkv
        have hiω := (hd''0.bound_l hiu).1
        have hkω := (hd''0.bound_l hkv).1
        have hiu_s := (hφShift i u).mp ((read_d'' i u).mp hiu).2
        have hkv_s := (hφShift k v).mp ((read_d'' k v).mp hkv).2
        rcases hkv_s with hk0 | ⟨j, hjω, hkj, hjv⟩
        · exact False.elim (hk0.1 i hki.predecessor_mem)
        · have hij : i = j := successor_inj_l hZF.1 (hω.isOrdinal hKP) hiω hjω hki hkj
          subst j
          rcases hiu_s with ⟨hi0, rfl⟩ | ⟨j', hj'ω, hij', hj'u⟩
          · have hio : i = o := hZF.1.eq_of_same_members i o fun z => iff_of_false (hi0 z) (ho z)
            subst i
            have heq := hd'.2.2 o hoω v (hd'.bound_l hjv).2 u₀ hu₀T hjv ho_u₀
            exact heq ▸ hRT_step
          · exact hdesc' j' i u v hij' hj'u hjv
      have hmo_d'' : Rd_entry_d o u_prev d'' :=
        (read_d'' o u_prev).mpr ⟨hoω, (hφShift o u_prev).mpr (Or.inl ⟨ho, rfl⟩)⟩
      have hmSω : M.mem m S_ω :=
        (specSω m).mpr ⟨hmω, d'', hd''0, hdesc'', u_prev, x₀, A_prev, p_prev,
          hmo_d'', hkp_pprev, hkp_uprev⟩
      rcases hn₀_min m hmSω with hsame | hn₀m_lt
      · have heq := hZF.1.eq_of_same_members n₀ m hsame
        subst heq
        exact (hω.isOrdinal hKP).wellOrder.linear.irrefl n₀ hn₀ω hn₀m.predecessor_mem
      · exact (hω.isOrdinal hKP |>.mem hn₀ω).wellOrder.linear.irrefl m hn₀m.predecessor_mem
          ((hω.isOrdinal hKP |>.mem hmω).transitive n₀ hn₀m_lt m hn₀m.predecessor_mem)
  obtain ⟨α, rk, hαOrd, hrk_fn, _, hrk_wr⟩ := wr_exists_l I hZF hwT
  obtain ⟨θ, hθs⟩ := KP.exists_successor hKP α
  have hθOrd : M.IsOrdinal θ := KP.successor_isOrdinal hKP hαOrd hθs
  have hαθ : M.mem α θ := hθs.predecessor_mem
  have hsub_αθ : M.MemberSubset α θ := fun y hy => (hθs y).mpr (Or.inl hy)
  obtain ⟨F_Dθ, hF_Dθ⟩ := ZF.exists_functionSpace hZF I D θ
  have specFDθ g : M.mem g F_Dθ ↔ Fn0_d D θ g :=
    (hF_Dθ g).trans ⟨fn0_of_function_l hKP, fn0_function_l hKP⟩
  let ρG : Env M 4 :=
    (((⟨Fin.elim0, fun _ => rk⟩ : Env M 0).push rk).push α).push D |>.push F_Dθ
  let φG : BinarySchema 4 := {
    code := closedₛ .conj (.mem .newest (.bound 2)) (.existsE (.existsE (.conj
      (kpair_m (.bound 3) (.bound 1) .newest)
      (.forallE (.forallE (.iff (rd_entry0_m (.bound 1) .newest (.bound 4))
        (g_val_cond_m (.bound 9) (.bound 8) (.bound 7) (.bound 3) (.bound 2)
          (.bound 1) .newest))))))) }
  have hφG q g : φG.denote ρG q g ↔ M.mem g F_Dθ ∧ ∃ n A, KPair_d M q n A ∧
      ∀ x y, Rd_entry_d x y g ↔ M.mem x D ∧
        ((M.mem x A ∧ ∃ p t, KPair_d M p n A ∧ KPair_d M t x p ∧ Rd_entry_d t y rk) ∨
          (¬ M.mem x A ∧ y = α)) := by
    simp only [schema_eval, φG, ρG, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_exists_iff, kpair_sat_l M hZF.1, Formula.satisfies_forall_iff,
      Formula.satisfies_iff_iff, rd_entry0_sat_l hZF.1, g_val_cond_sat_l hZF.1,
      Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_two_push,
      Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_seven_push,
      eval_bound_eight_push, eval_bound_nine_push]
    rfl
  obtain ⟨G, hG, readG⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φG ρG
    (source := Dom_G) (target := F_Dθ)
    (fun q hq => by
      obtain ⟨n, A, Wn, hnω, hnWn, hAWn, hkp_q⟩ := (specDom q).mp hq
      let φg : BinarySchema 5 := {
        code := closedₛ g_val_cond_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2)
          (.bound 1) .newest }
      let ρg : Env M 5 :=
        ((((⟨Fin.elim0, fun _ => rk⟩ : Env M 0).push rk).push α).push D).push n |>.push A
      have hφg x y : φg.denote ρg x y ↔ M.mem x D ∧
          ((M.mem x A ∧ ∃ p t, KPair_d M p n A ∧ KPair_d M t x p ∧ Rd_entry_d t y rk) ∨
            (¬ M.mem x A ∧ y = α)) := by
        simp only [schema_eval, φg, ρg, g_val_cond_sat_l hZF.1,
          Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_two_push,
          Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push,
          Term.eval_bound_six_push]
        rfl
      obtain ⟨g, hg, readg⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φg ρg
        (source := D) (target := θ)
        (fun x hxD => by
          by_cases hxA : M.mem x A
          · obtain ⟨t, hkp_t⟩ := I.total x q
            have htT : M.mem t T := (specT t).mpr
              ⟨x, q, n, A, Wn, hxD, hnω, hnWn, hAWn, hxA, hkp_q, hkp_t⟩
            obtain ⟨y, _, hty⟩ := hrk_fn.2.2 t htT
            have hty' : Rd_entry_d t y rk := by obtain ⟨r, hr, hrk⟩ := hty; exact ⟨r, hr, hrk⟩
            exact ⟨y, (hφg x y).mpr ⟨hxD, Or.inl ⟨hxA, q, t, hkp_q, hkp_t, hty'⟩⟩⟩
          · exact ⟨α, (hφg x α).mpr ⟨hxD, Or.inr ⟨hxA, rfl⟩⟩⟩)
        (fun x _ y₁ y₂ h₁ h₂ => by
          obtain ⟨_, h₁⟩ := (hφg x y₁).mp h₁
          obtain ⟨_, h₂⟩ := (hφg x y₂).mp h₂
          rcases h₁ with ⟨_, p₁, t₁, hkp_p₁, hkp_t₁, hty₁⟩ | ⟨hnxA, rfl⟩
          · rcases h₂ with ⟨_, p₂, t₂, hkp_p₂, hkp_t₂, hty₂⟩ | ⟨hnxA, _⟩
            · have hp12 := kpair_unique_l M hZF.1 hkp_p₁ hkp_p₂
              subst p₂
              have ht12 := kpair_unique_l M hZF.1 hkp_t₁ hkp_t₂
              subst t₂
              exact hrk_fn.1.2 t₁ y₁ y₂ (let ⟨r, hr, hrf⟩ := hty₁; ⟨r, hr, hrf⟩)
                (let ⟨r, hr, hrf⟩ := hty₂; ⟨r, hr, hrf⟩)
            · exact False.elim (hnxA ‹_›)
          · rcases h₂ with ⟨hxA, _⟩ | ⟨_, rfl⟩
            · exact False.elim (hnxA hxA)
            · rfl)
        (fun x y _ h => by
          obtain ⟨_, h⟩ := (hφg x y).mp h
          rcases h with ⟨hxA, p, t, hkp_p, hkp_t, hty⟩ | ⟨_, rfl⟩
          · have htT : M.mem t T := (specT t).mpr
              ⟨x, p, n, A, Wn, ‹_›, hnω, hnWn, hAWn, hxA, hkp_p, hkp_t⟩
            have hyα := hrk_fn.output_mem_of_pairMember (let ⟨r, hr, hrf⟩ := hty; ⟨r, hr, hrf⟩)
            exact hsub_αθ y hyα
          · exact hαθ)
      have hg0 : Fn0_d D θ g := fn0_of_function_l hKP hg
      exact ⟨g, (hφG q g).mpr ⟨(specFDθ g).mpr hg0, n, A, hkp_q, fun x y =>
        (readg x y).trans ⟨fun h => (hφg x y).mp h.2, fun h => ⟨h.1, (hφg x y).mpr h⟩⟩⟩⟩)
    (fun q _ g₁ g₂ h₁ h₂ => by
      obtain ⟨hg₁F, n₁, A₁, hkp₁, specg₁⟩ := (hφG q g₁).mp h₁
      obtain ⟨hg₂F, n₂, A₂, hkp₂, specg₂⟩ := (hφG q g₂).mp h₂
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hkp₁ hkp₂
      have hg₁0 := (specFDθ g₁).mp hg₁F
      have hg₂0 := (specFDθ g₂).mp hg₂F
      exact hZF.1.eq_of_same_members g₁ g₂ fun c => ⟨fun hc => by
        obtain ⟨x, _, y, _, hcx⟩ := hg₁0.1 c hc
        obtain ⟨p, hp, hpg₂⟩ := (specg₂ x y).mpr ((specg₁ x y).mp ⟨c, hcx, hc⟩)
        exact kpair_unique_l M hZF.1 hcx hp ▸ hpg₂, fun hc => by
        obtain ⟨x, _, y, _, hcx⟩ := hg₂0.1 c hc
        obtain ⟨p, hp, hpg₁⟩ := (specg₁ x y).mpr ((specg₂ x y).mp ⟨c, hcx, hc⟩)
        exact kpair_unique_l M hZF.1 hcx hp ▸ hpg₁⟩)
    (fun _ _ _ h => ((hφG _ _).mp h).1)
  refine ⟨θ, F_Dθ, Dom_G, G, hθOrd, specFDθ, fn0_of_function_l hKP hG, specDom, ?_⟩
  intro n m Wn Wm A B p q g₁ g₂ hnω hmn hnWn hmWm hAWn hBWm hBA hkp_p hkp_q hpg₁ hqg₂ x hxB y₁ y₂ hxy₁ hxy₂
  obtain ⟨_, n₁, A₁, hkp_p₁, specg₁⟩ := (hφG p g₁).mp ((readG p g₁).mp hpg₁).2
  obtain ⟨_, n₂, A₂, hkp_p₂, specg₂⟩ := (hφG q g₂).mp ((readG q g₂).mp hqg₂).2
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M hkp_p hkp_p₁
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M hkp_q hkp_p₂
  have hxA := hBA x hxB
  obtain ⟨hxD, h₁⟩ := (specg₁ x y₁).mp hxy₁
  obtain ⟨_, h₂⟩ := (specg₂ x y₂).mp hxy₂
  rcases h₁ with ⟨_, p', v, hkp_p', hkp_v, hvrk⟩ | ⟨hnxA, _⟩
  · rcases h₂ with ⟨_, q', u, hkp_q', hkp_u, hurk⟩ | ⟨hnxB, _⟩
    · have hp' := kpair_unique_l M hZF.1 hkp_p hkp_p'
      subst p'
      have hq' := kpair_unique_l M hZF.1 hkp_q hkp_q'
      subst q'
      obtain ⟨s, hms, hs⟩ := hω.1.2 n hnω
      have hmω : M.mem m ω := hZF.1.eq_of_same_members m s (fun z => (hmn z).trans (hms z).symm) ▸ hs
      have huT : M.mem u T := (specT u).mpr ⟨x, q, m, B, Wm, hxD, hmω, hmWm, hBWm, hxB, hkp_q, hkp_u⟩
      have huvRT : Rd_entry_d u v R_T := (specRT u v).mpr
        ⟨huT, (specT v).mpr ⟨x, p, n, A, Wn, hxD, hnω, hnWn, hAWn, hxA, hkp_p, hkp_v⟩,
          x, q, p, m, n, B, A, hkp_u, hkp_v, hkp_q, hkp_p, hmn, hBA⟩
      have hvrk' : M.PairMember I v y₁ rk := let ⟨r, hr, hrf⟩ := hvrk; ⟨r, hr, hrf⟩
      have hurk' : M.PairMember I u y₂ rk := let ⟨r, hr, hrf⟩ := hurk; ⟨r, hr, hrf⟩
      exact ((hrk_wr.2.2 v y₁ hvrk').2 y₂).mpr ⟨u, y₂, huT, huvRT, hurk', Or.inl rfl⟩
    · exact False.elim (hnxB hxB)
  · exact False.elim (hnxA hxA)

end YesMetaZFC.SetTheory.Ideal

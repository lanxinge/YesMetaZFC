import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Fusion

/-! # 可分离的决定矩阵与正则不可数长度的排除 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset

/-- 条件 p 以下的函数名读数。矩阵 C 是一个内部集合；各行互斥、稠密全定义，
正则性把稠密成立的单个坐标值送回原条件。 -/
set_predicate Lv_rows_d[M] / lv_rows_m (B κ X C p) in M :=
  ⟪p ∈ B ∧
    (∀ P ∈ B, ∀ Q ∈ B, Q ⊆ P → ∀ i x, Lc_val_d(C, P, i, x) → Lc_val_d(C, Q, i, x)) ∧
    ∀ T ∈ B, T ⊆ p →
      (∀ i x, Lc_val_d(C, T, i, x) → i ∈ κ ∧ x ∈ X) ∧
      (∀ i x y, Lc_val_d(C, T, i, x) → Lc_val_d(C, T, i, y) → Formula.satisfies_extensionalEq_iff_eq(x, y)) ∧
      (∀ i ∈ κ, ∃ Q ∈ B, Q ⊆ T ∧ ∃ x, Lc_val_d(C, Q, i, x)) ∧
      ∀ i ∈ κ, ∀ x ∈ X,
        (∀ P ∈ B, P ⊆ T → ∃ Q ∈ B, Q ⊆ P ∧ Lc_val_d(C, Q, i, x)) → Lc_val_d(C, T, i, x)⟫

set_predicate Lv_old_d[M] / lv_old_m (B C p a) in M :=
  ⟪∀ P ∈ B, P ⊆ p → ∃ Q ∈ B, Q ⊆ P ∧ Lc_dec_d(C, Q, a)⟫

set_predicate Lv_new_d[M] / lv_new_m (B C p a) in M :=
  ⟪∀ P ∈ B, P ⊆ p → ¬ Lc_dec_d(C, P, a)⟫

/-- 整个定义域 κ 上是新的，但族 D 中的每个测试限制都是旧的。 -/
set_predicate Lv_gap_d[M] / lv_gap_m (B κ D X C p) in M :=
  ⟪Lv_rows_d(B, κ, X, C, p) ∧ (∀ a ∈ D, Lv_old_d(B, C, p, a)) ∧ Lv_new_d(B, C, p, κ)⟫

set_predicate Lv_fresh_d[M] / lv_fresh_m (B κ X C p) in M :=
  ⟪Lv_gap_d(B, κ, κ, X, C, p)⟫

set_predicate Lv_spectrum_d[M] / lv_spectrum_m (B κ) in M :=
  ⟪∃ X C p, Formula.satisfies_isOrdinal_iff(X) ∧ Lv_fresh_d(B, κ, X, C, p)⟫

variable {I : kpair_convention_l.Interpretation M} {ω J F B κ C X p : M.Domain}

theorem Lv_rows_d.mono {q} (a : Lv_rows_d M B κ X C p) (m : M.mem q B) (e : q ⊑ p) :
    Lv_rows_d M B κ X C q :=
  ⟨m, a.2.1, fun T t g => a.2.2 T t (sub_trans_l g e)⟩

theorem Lv_rows_d.down {P Q i x} (a : Lv_rows_d M B κ X C p) (m : M.mem P B)
    (n : M.mem Q B) (e : Q ⊑ P) (h : Lc_val_d M C P i x) : Lc_val_d M C Q i x :=
  a.2.1 P m Q n e i x h

/-- 若某坐标尚未决定，正则性和稠密全定义产生两个有冲突的延长。 -/
theoremₛ Lv_rows_d.split_l {D} (a : Lv_rows_d M B κ X C p)
    (cover : ∀ i, M.mem i κ → ∃ b, M.mem b D ∧ M.mem i b)
    (n : Lv_new_d M B C p κ) (T : M.Domain) (m : M.mem T B) (d : T ⊑ p) :
    ∃ b, M.mem b D ∧ ∃ P Q, M.mem P B ∧ P ⊑ T ∧ M.mem Q B ∧ Q ⊑ T ∧ Lc_diff_d M C P Q b := by
  apply Classical.byContradiction
  intro bad
  apply n T m d
  intro i h
  obtain ⟨b, hb, e⟩ := cover i h
  obtain ⟨P, y, l, x, g⟩ := (a.2.2 T m d).2.2.1 i h
  have hx := ((a.2.2 P y (sub_trans_l l d)).1 i x g).2
  refine ⟨x, (a.2.2 T m d).2.2.2 i h x hx ?_⟩
  intro S s u
  obtain ⟨Q, v, w, z, f⟩ := (a.2.2 S s (sub_trans_l u d)).2.2.1 i h
  have eq : x = z := Classical.byContradiction fun ne =>
    bad ⟨b, hb, P, Q, y, l, v, sub_trans_l w u, i, e, x, z, g, f, ne⟩
  exact ⟨Q, v, w, eq.symm ▸ f⟩

namespace Site
variable (L : Site I ω J F B)
include L

theoremₛ obstruction_l {D} (batch : Lc_batches_d I ω D)
    (cover : ∀ i, M.mem i κ → ∃ b, M.mem b D ∧ M.mem i b)
    (row : Lv_rows_d M B κ X C p) (n : Lv_new_d M B C p κ) :
    ∃ q, M.mem q B ∧ q ⊑ p ∧ ∃ a, M.mem a D ∧ Lv_new_d M B C q a := by
  have problem : SplitCase I ω J F B D C p :=
    ⟨L, batch, row.1, fun m n g h => row.down m n g h,
      fun m e => (row.2.2 _ m e).2.1 _ _ _, row.split_l cover n⟩
  exact problem.fusion_l row.1 (sub_refl_l _)

theoremₛ no_gap_l {D} (batch : Lc_batches_d I ω D)
    (cover : ∀ i, M.mem i κ → ∃ b, M.mem b D ∧ M.mem i b) :
    ¬ Lv_gap_d M B κ D X C p := by
  rintro ⟨row, seg, n⟩
  obtain ⟨q, m, d, a, h, g⟩ := L.obstruction_l batch cover row n
  obtain ⟨t, b, l, v⟩ := seg a h q m d
  exact g t b l v

theoremₛ no_fresh_l (reg : M.IsRegularCardinal I κ) (lt : M.mem ω κ) :
    ¬Lv_spectrum_d M B κ := by
  rintro ⟨X, C, p, _, gap⟩
  exact L.no_gap_l (regular_batches_l L.zf reg lt) reg.isLimitOrdinal.2.2 gap

theoremₛ omega_or_lt_l (reg : M.IsRegularCardinal I κ) : κ = ω ∨ M.mem ω κ := by
  have sub := L.nat.subset_limitOrdinal L.kp reg.isLimitOrdinal
  rcases KP.ordinal_trichotomy_l L.kp reg.isLimitOrdinal.1 L.ord with e | e | e
  · exact Or.inl e
  · exact (KP.mem_irrefl_d L.kp κ (sub _ e)).elim
  · exact Or.inr e

end Site

end YesMetaZFC.Model.Forcing.Internal.Laver

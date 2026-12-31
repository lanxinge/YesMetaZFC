import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Graft

/-! # 地面条件的坐标标签、同干决定和分歧 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset

/-- C 是地面三元关系表，写作“P 在 i 处决定值 x”。 -/
set_predicate Lc_val_d[M] / lc_val_m (C P i x) in M :=
  ⟪∃ u, kpair_sat_l(u, i, x) ∧ entry_sat_l(P, u, C)⟫

set_predicate Lc_dec_d[M] / lc_dec_m (C P a) in M :=
  ⟪∀ i ∈ a, ∃ x, Lc_val_d(C, P, i, x)⟫

set_predicate Lc_diff_d[M] / lc_diff_m (C P Q a) in M :=
  ⟪∃ i ∈ a, ∃ x y, Lc_val_d(C, P, i, x) ∧ Lc_val_d(C, Q, i, y) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x, y)⟫

set_predicate Lc_block_d[M] / lc_block_m (B C T s a) in M :=
  ⟪∀ R ∈ B, R ⊆ T → Lt_at_d(R, s) → ¬ Lc_dec_d(C, R, a)⟫

set_predicate Lc_rich_d[M] / lc_rich_m (B 𝒟 C T s) in M :=
  ⟪∀ Q ∈ B, Q ⊆ T → Lt_at_d(Q, s) → ∀ a ∈ 𝒟,
    ∃ R ∈ B, R ⊆ Q ∧ Lt_at_d(R, s) ∧ Lc_dec_d(C, R, a)⟫

/-- 在 p 下始终有两种分歧读数。𝒟 是地面测试族。
Matrix 中用矩阵的正则性从新函数反设推出 split，再经融合消去该分支。 -/
structure SplitCase (I : kpair_convention_l.Interpretation M) (ω J F B 𝒟 C p : M.Domain)
    : Prop extends Site I ω J F B where
  batches : Lc_batches_d I ω 𝒟
  base : M.mem p B
  lower : ∀ {P Q i x}, M.mem P B → M.mem Q B → Q ⊑ P → Lc_val_d M C P i x → Lc_val_d M C Q i x
  unique : ∀ {P i x y}, M.mem P B → P ⊑ p → Lc_val_d M C P i x → Lc_val_d M C P i y → x = y
  split : ∀ T, M.mem T B → T ⊑ p →
    ∃ a, M.mem a 𝒟 ∧ ∃ P Q, M.mem P B ∧ P ⊑ T ∧ M.mem Q B ∧ Q ⊑ T ∧ Lc_diff_d M C P Q a

variable {I : kpair_convention_l.Interpretation M} {ω J F B 𝒟 C p : M.Domain}

theoremₛ dec_restrict_l {T a b} (d : Lc_dec_d M C T b) (h : a ⊑ b) :
    Lc_dec_d M C T a := fun i m => d i (h i m)

theoremₛ diff_up_l {T Q a b} (d : Lc_diff_d M C T Q a) (h : a ⊑ b) :
    Lc_diff_d M C T Q b := by
  obtain ⟨i, m, v⟩ := d
  exact ⟨i, h i m, v⟩

theoremₛ diff_symm_l {T Q a} (d : Lc_diff_d M C T Q a) :
    Lc_diff_d M C Q T a := by
  obtain ⟨i, m, x, y, v, w, e⟩ := d
  exact ⟨i, m, y, x, w, v, Ne.symm e⟩

theoremₛ decide_pair_l {T Q R a} (d : Lc_diff_d M C T Q a) (r : Lc_dec_d M C R a) :
    Lc_diff_d M C T R a ∨ Lc_diff_d M C Q R a := by
  obtain ⟨i, m, x, y, v, w, e⟩ := d
  obtain ⟨z, h⟩ := r i m
  by_cases eq : x = z
  · subst z
    exact Or.inr ⟨i, m, y, x, w, h, Ne.symm e⟩
  · exact Or.inl ⟨i, m, x, z, v, h, eq⟩

theoremₛ block_up_l {T s a b} (d : Lc_block_d M B C T s a) (e : a ⊑ b) :
    Lc_block_d M B C T s b := fun R r u t h => d R r u t (dec_restrict_l h e)

namespace SplitCase
variable (H : SplitCase I ω J F B 𝒟 C p)
include H
theoremₛ dec_down_l {T Q a} (t : M.mem T B) (q : M.mem Q B) (s : Q ⊑ T)
    (d : Lc_dec_d M C T a) : Lc_dec_d M C Q a := by
  intro i m
  obtain ⟨x, z⟩ := d i m
  exact ⟨x, H.lower t q s z⟩

theoremₛ diff_down_l {T Q R a} (t : M.mem T B) (r : M.mem R B) (s : R ⊑ T)
    (d : Lc_diff_d M C T Q a) : Lc_diff_d M C R Q a := by
  obtain ⟨i, m, x, y, v, w, e⟩ := d
  exact ⟨i, m, x, y, H.lower t r s v, w, e⟩

theoremₛ diff_back_l {T Q R a} (t : M.mem T B) (u : T ⊑ p) (r : M.mem R B) (s : R ⊑ T)
    (d : Lc_dec_d M C T a) (v : Lc_diff_d M C R Q a) : Lc_diff_d M C T Q a := by
  obtain ⟨i, m, x, y, g, w, e⟩ := v
  obtain ⟨z, h⟩ := d i m
  obtain rfl := H.unique r (sub_trans_l s u) g (H.lower t r s h)
  exact ⟨i, m, x, y, h, w, e⟩

end SplitCase

end YesMetaZFC.Model.Forcing.Internal.Laver

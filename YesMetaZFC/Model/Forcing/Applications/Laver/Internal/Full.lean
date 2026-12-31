import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Graft
import YesMetaZFC.SetTheory.Descriptive.Tree.TreeTail

/-! # 常见的完整前缀树与锥之间的内部转换 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset

open Descriptive
variable (I : kpair_convention_l.Interpretation M)

/-- 论文中的完整前缀树。树干以下只有单枝，树干起处处正分裂。 -/
set_predicate Lp_tree_d / lp_tree_m (ω J F P s) in M using I :=
  ⟪Tree_d(F, P) ∧ s ∈ P ∧ (∀ t ∈ P, t ⊆ s ∨ s ⊆ t) ∧
    ∀ t ∈ P, s ⊆ t → ∀ A ∈ J, ∃ k ∈ ω, k ∉ A ∧ ∃ u ∈ P, fseq_end_sat_l(ω, u, t, k)⟫

set_predicate Lp_family_d / lp_family_m (ω J F D) in M using I :=
  ⟪∀ P, P ∈ D ↔ ∃ s, Lp_tree_d(ω, J, F, P, s)⟫

set_predicate Lp_close_d[M] / lp_close_m (F T P) in M :=
  ⟪∃ s, Lt_at_d(T, s) ∧ ∀ v, v ∈ P ↔ v ∈ T ∨ (v ∈ F ∧ v ⊆ s)⟫

variable {I} {ω J F B D P Q T V s t : M.Domain}
namespace Site
variable (L : Site I ω J F B)
include L

theoremₛ complete_l (b : M.mem T B) (r : Lt_at_d M T s) :
    ∃ P, Lp_tree_d I ω J F P s ∧ Lp_close_d M F T P := by
  have z := L.zf
  letₛ P := ⟪t ∈ F | t ∈ T ∨ t ⊆ s⟫
  have inc : T ⊑ P := fun v m => (hP v).mpr ⟨L.node_l b m, Or.inl m⟩
  have h := L.data_l b r
  refine ⟨P, ⟨⟨fun t m => ((hP t).mp m).1, ?_⟩, inc _ r.1, ?_, ?_⟩, s, r, ?_⟩
  · intro t m u n d
    apply (hP u).mpr
    refine ⟨n, ?_⟩
    rcases ((hP t).mp m).2 with a | a
    · rcases L.compare_l n (L.node_l b r.1) (L.node_l b a) d (r.2 t a) with g | g
      · exact Or.inr g
      · exact Or.inl (h.2.2.2.1 t a u n g d)
    · exact Or.inr (sub_trans_l d a)
  · intro t m
    exact ((hP t).mp m).2.elim (fun u => Or.inr (r.2 _ u)) Or.inl
  · intro t m e A a
    have y : M.mem t T := ((hP t).mp m).2.elim id (fun g => sub_eq_l L.ext e g ▸ r.1)
    obtain ⟨k, w, n, v, hv, c⟩ := L.split_l b y a
    exact ⟨k, w, n, v, inc _ hv, c⟩
  · intro v
    rw [hP]
    exact ⟨fun ⟨x, u⟩ => u.imp_right fun g => ⟨x, g⟩,
      fun h => h.elim (fun y => ⟨L.node_l b y, Or.inl y⟩) (fun ⟨x, u⟩ => ⟨x, Or.inr u⟩)⟩

theoremₛ cone_l (h : Lp_tree_d I ω J F P s) :
    ∃ T, M.mem T B ∧ Lt_at_d M T s ∧ Lp_close_d M F T P := by
  have z := L.zf
  letₛ T := ⟪t ∈ P | s ⊆ t⟫
  have r : Lt_at_d M T s :=
    ⟨(hT s).mpr ⟨h.2.1, sub_refl_l _⟩, fun t m => ((hT t).mp m).2⟩
  refine ⟨T, (L.trees T).mpr ⟨s, r.1, fun t m => h.1.1 _ ((hT t).mp m).1, r.2, ?_, ?_⟩, r, s, r, ?_⟩
  · intro t m v n d g
    exact (hT v).mpr ⟨h.1.2 t ((hT t).mp m).1 v n g, d⟩
  · intro t m A a
    obtain ⟨w, u⟩ := (hT t).mp m
    obtain ⟨k, b, x, v, y, c⟩ := h.2.2.2 t w u A a
    exact ⟨k, b, x, v, (hT v).mpr ⟨y, sub_trans_l u (c.subset_l I)⟩, c⟩
  · intro v
    constructor
    · intro m
      rcases h.2.2.1 v m with e | e
      · exact Or.inr ⟨h.1.1 _ m, e⟩
      · exact Or.inl ((hT v).mpr ⟨m, e⟩)
    · rintro (x | ⟨y, g⟩)
      · exact ((hT v).mp x).1
      · exact h.1.2 s h.2.1 v y g

/-- 包含关系反射的关键。在别的树干尚未结束的单枝上不可能提前分裂。 -/
private theorem stem_le_l (b : M.mem T B) (v : M.mem V B) (a : Lt_at_d M T s)
    (c : Lt_at_d M V t) (e : ∀ x, M.mem x T → M.mem x V ∨ (M.mem x F ∧ x ⊑ t)) :
    t ⊑ s := by
  rcases e s a.1 with m | ⟨_, g⟩
  · exact c.2 s m
  rcases L.first_or_eq_l (L.node_l b a.1) (L.node_l v c.1) g with eq | ⟨k, w, u, _, y, d⟩
  · subst t; exact sub_refl_l _
  obtain ⟨A, h, pair⟩ := L.free k w
  obtain ⟨l, _, n, x, hx, f⟩ := L.split_l b a.1 h
  apply False.elim
  apply n
  apply (pair l).mpr
  rcases e x hx with m | ⟨_, xt⟩
  · exact L.eq_digit_l f y (L.node_l b hx) (sub_refl_l _) (sub_trans_l d (c.2 _ m))
  · exact L.eq_digit_l f y (L.node_l v c.1) xt d

theoremₛ close_iff_l (b : M.mem T B) (v : M.mem V B)
    (a : Lp_close_d M F T P) (c : Lp_close_d M F V Q) : T ⊑ V ↔ P ⊑ Q := by
  obtain ⟨s, r, g⟩ := a
  obtain ⟨t, u, h⟩ := c
  constructor
  · intro sub i m
    apply (h i).mpr
    rcases (g i).mp m with y | ⟨n, is'⟩
    · exact Or.inl (sub i y)
    have sv := sub s r.1
    rcases L.compare_l n (L.node_l v u.1) (L.node_l b r.1) is' (u.2 _ sv) with it | ti
    · exact Or.inr ⟨n, it⟩
    · exact Or.inl ((L.data_l v u).2.2.2.1 s sv i n ti is')
  · intro inc
    have e (x) (m : M.mem x T) := (h x).mp (inc x ((g x).mpr (Or.inl m)))
    have ts := L.stem_le_l b v r u e
    intro x m
    rcases e x m with y | ⟨_, z⟩
    · exact y
    · exact sub_eq_l L.ext (sub_trans_l ts (r.2 _ m)) z ▸ u.1

end Site

theoremₛ full_family_l (z : M.Models ZF) (I : kpair_convention_l.Interpretation M)
    (ω J F : M.Domain) : ∃ D, Lp_family_d I ω J F D := by
  letₛ D := ⟪P ∈ 𝒫(F) | ∃ s, Lp_tree_d(ω, J, F, P, s)⟫ using I
  exact ⟨D, fun P => (hD P).trans ⟨And.right, fun ⟨s, h⟩ => ⟨h.1.1, s, h⟩⟩⟩

end YesMetaZFC.Model.Forcing.Internal.Laver

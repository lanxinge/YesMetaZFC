import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Labels

/-! # 内部分离表上的同干二分 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset

/-- 对任一同干加强，可再加强至与原树某个同干加强在 a 以内分歧。 -/
set_predicate Lc_hit_d[M] / lc_hit_m (B C T s Q t a) in M :=
  ⟪∀ R ∈ B, R ⊆ Q → Lt_at_d(R, t) →
    ∃ P ∈ B, P ⊆ R ∧ ∃ V ∈ B, V ⊆ T ∧ Lt_at_d(V, s) ∧ Lc_diff_d(C, P, V, a)⟫

set_predicate Lc_good_d[M] / lc_good_m (B C T s t a) in M :=
  ⟪∃ Q ∈ B, Q ⊆ T ∧ Lt_at_d(Q, t) ∧ Lc_hit_d(B, C, T, s, Q, t, a)⟫

namespace SplitCase
variable {I : kpair_convention_l.Interpretation M} {ω J F B 𝒟 C p : M.Domain}
variable (H : SplitCase I ω J F B 𝒟 C p)
include H

private theorem raise_l {T s G} (b : M.mem T B)
    (g : ∀ t, M.mem t G ↔ M.mem t T ∧ ∃ a, M.mem a 𝒟 ∧ Lc_good_d M B C T s t a) :
    ∃ a, M.mem a 𝒟 ∧ ∀ t, M.mem t G → Lc_good_d M B C T s t a := by
  have z := H.zf
  letₛ R := ⟪t, a ∈ (G ∪ 𝒟 as D) | Lc_good_d(B, C, T, s, t, a)⟫ using I with hR, hr
  have count := count_subset_l z (A := G)
    (fun t m => H.node_l b ((g t).mp m).1) H.count_l
  refine bound_l H.zfc H.batches count hD hr (fun t m => ((g t).mp m).2) ?_
  rintro t _ a a' _ _ sub ⟨Q, q, u, v, h⟩
  refine ⟨Q, q, u, v, ?_⟩
  intro R r e f
  obtain ⟨P, y, x, V, w, d, i, j⟩ := h R r e f
  exact ⟨P, y, x, V, w, d, i, diff_up_l j sub⟩

private theorem propagate_l {T s G a t} (b : M.mem T B) (m : M.mem t T)
    (all : ∀ u, M.mem u G → Lc_good_d M B C T s u a)
    (step : ∀ A, M.mem A J → ∃ k, M.mem k ω ∧ ¬M.mem k A ∧
      ∃ u, M.mem u T ∧ Fseq_end_d I ω u t k ∧ M.mem u G) :
    Lc_good_d M B C T s t a := by
  have z := H.zf
  letₛ D := ⟪k ∈ ω | ∃ u ∈ G, fseq_end_sat_l(ω, u, t, k)⟫ using I
  have wide : Wide_l M J D := by
    intro A e
    obtain ⟨k, f, n, u, _, c, g⟩ := step A e
    exact ⟨k, (hD k).mpr ⟨f, u, g, c⟩, n⟩
  letₛ R := ⟪k, Q ∈ (D ∪ B as W) | Q ⊆ T ∧ ∃ u, fseq_end_sat_l(ω, u, t, k) ∧
    Lt_at_d(Q, u) ∧ Lc_hit_d(B, C, T, s, Q, u, a)⟫ using I with hR, hr
  obtain ⟨f, fn, y⟩ := pick_l H.zfc hW hr (by
    intro k h
    obtain ⟨_, u, g, c⟩ := (hD k).mp h
    obtain ⟨Q, q, l, i, j⟩ := all u g
    exact ⟨Q, q, l, u, c, i, j⟩)
  obtain ⟨Q, q, l, r, back⟩ := H.paste_l b m wide fn (by
    intro k S e
    obtain ⟨u, v, w, d, _⟩ := y k S e
    exact ⟨u, v, w, d⟩)
  refine ⟨Q, q, l, r, ?_⟩
  intro S h g u
  obtain ⟨A, _, d⟩ := H.ideal.1.2.1
  obtain ⟨k, _, _, v, hv, c⟩ := H.split_l h u.1 d
  obtain ⟨Y, e, _, j⟩ := back k v (g v hv) c
  obtain ⟨_, v', c', _, hit⟩ := y k Y e
  obtain rfl := fseq_end_rebuild_l I H.ext c c'
  obtain ⟨Z, bZ, aZ, hZ⟩ := H.cut_l h hv
  have le : Z ⊑ Y := by
    intro i w
    obtain ⟨n, o⟩ := (hZ i).mp w
    exact j i (g i n) o
  obtain ⟨P, dP, eP, diff⟩ := hit Z bZ le aZ
  exact ⟨P, dP, fun i w => ((hZ i).mp (eP i w)).1, diff⟩

/-- 不给外部族加任何可定义性假设。好节点的集合在 M 内分离，
以内部可数性和测试族的上界性质一次处理所有好节点。 -/
theoremₛ fork_l {T s} (b : M.mem T B) (l : T ⊑ p) (r : Lt_at_d M T s)
    (rich : Lc_rich_d M B 𝒟 C T s) :
    ∃ a, M.mem a 𝒟 ∧ ∃ P, M.mem P B ∧ P ⊑ T ∧ Lt_at_d M P s ∧
      ∃ Q, M.mem Q B ∧ Q ⊑ T ∧ Lt_at_d M Q s ∧ Lc_diff_d M C P Q a := by
  have z := H.zf
  letₛ G := ⟪t ∈ T | ∃ a ∈ 𝒟, Lc_good_d(B, C, T, s, t, a)⟫
  obtain ⟨a, ma, all⟩ := H.raise_l b hG
  have root : M.mem s G := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨S, h, e, none⟩ := H.prune_l b r
      (fun t m g => (hG t).mpr ⟨m, a, ma, H.propagate_l b m all g⟩) bad
    obtain ⟨d, md, P, Q, hP, sP, hQ, sQ, c⟩ := H.split S h (sub_trans_l e l)
    obtain ⟨V, v, w, u, y⟩ := rich T b (sub_refl_l _) r d md
    have absurd (R) (m : M.mem R B) (k : R ⊑ S) (n : Lc_diff_d M C R V d) : False := by
      obtain ⟨t, j⟩ := H.at_l m
      apply none t (k _ j.1)
      refine (hG t).mpr ⟨e t (k t j.1), d, md, R, m, sub_trans_l k e, j, ?_⟩
      intro Y my o _
      exact ⟨Y, my, sub_refl_l _, V, v, w, u, H.diff_down_l m my o n⟩
    exact (decide_pair_l c y).elim (absurd P hP sP) (absurd Q hQ sQ)
  obtain ⟨Y, y, g, v, f⟩ := all s root
  obtain ⟨P, dP, k, hP, d⟩ := rich Y y g v a ma
  obtain ⟨R, hR, u, Q, q, w, hQ, c⟩ := f P dP k hP
  have sub := sub_trans_l k g
  exact ⟨a, ma, P, dP, sub, hP, Q, q, w, hQ, H.diff_back_l dP (sub_trans_l sub l) hR u d c⟩

end SplitCase

end YesMetaZFC.Model.Forcing.Internal.Laver

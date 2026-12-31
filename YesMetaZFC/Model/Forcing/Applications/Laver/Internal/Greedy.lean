import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Avoid
import YesMetaZFC.SetTheory.Descriptive.Tree.TreeTail

/-! # 统一后继界与内部依赖选择 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset

variable (I : kpair_convention_l.Interpretation M)

set_predicate Lc_ready_d / lc_ready_m (ω B 𝒟 C T s k a) in M using I :=
  ⟪∀ u ∈ T, fseq_end_sat_l(ω, u, s, k) →
    (∃ R ∈ B, R ⊆ T ∧ Lt_at_d(R, u) ∧ Lc_block_d(B, C, R, u, a)) ∨
    (∃ Q ∈ B, Q ⊆ T ∧ Lt_at_d(Q, u) ∧ Lc_rich_d(B, 𝒟, C, Q, u) ∧ Lc_offer_d(B, C, Q, u, k, a))⟫

set_predicate Lc_choose_d / lc_choose_m (ω B C T s a k W R) in M using I :=
  ⟪∀ u ∈ T, fseq_end_sat_l(ω, u, s, k) → R ⊆ T ∧ Lt_at_d(R, u) ∧
    (Lc_block_d(B, C, R, u, a) ∨ (Lc_dec_d(C, R, a) ∧ Lc_avoid_d(C, a, k, W, R)))⟫

variable {I} {ω J F B 𝒟 C p : M.Domain}
namespace SplitCase
variable (H : SplitCase I ω J F B 𝒟 C p)
include H

private theorem prepare_l {T s} (b : M.mem T B) (l : T ⊑ p) (k) (h : M.mem k ω) :
    ∃ a, M.mem a 𝒟 ∧ Lc_ready_d I ω B 𝒟 C T s k a := by
  by_cases has : ∃ u, M.mem u T ∧ Fseq_end_d I ω u s k
  · obtain ⟨u, m, c⟩ := has
    obtain ⟨Q, q, r, d⟩ := H.cut_l b m
    have sub : Q ⊑ T := fun t y => ((d t).mp y).1
    by_cases rich : Lc_rich_d M B 𝒟 C Q u
    · obtain ⟨a, ha, o⟩ := H.stage_l k h Q q (sub_trans_l sub l) u r rich
      refine ⟨a, ha, ?_⟩
      intro v _ e
      obtain rfl := fseq_end_rebuild_l I H.ext c e
      exact Or.inr ⟨Q, q, sub, r, rich, o⟩
    · apply Classical.byContradiction
      intro no
      apply rich
      intro V hv e f a ha
      apply Classical.byContradiction
      intro miss
      apply no
      refine ⟨a, ha, ?_⟩
      intro v _ g
      obtain rfl := fseq_end_rebuild_l I H.ext c g
      exact Or.inl ⟨V, hv, sub_trans_l e sub, f, fun R hR w i y => miss ⟨R, hR, w, i, y⟩⟩
  · obtain ⟨a, v⟩ := H.batches.some_l H.zf H.nat
    exact ⟨a, v, fun u m c => (has ⟨u, m, c⟩).elim⟩

private theorem uniform_l {T s} (b : M.mem T B) (l : T ⊑ p) :
    ∃ a, M.mem a 𝒟 ∧ ∀ k, M.mem k ω → Lc_ready_d I ω B 𝒟 C T s k a := by
  have z := H.zf
  letₛ R := ⟪k, a ∈ (ω ∪ 𝒟 as W) | Lc_ready_d(ω, B, 𝒟, C, T, s, k, a)⟫ using I with hR, hr
  refine bound_l H.zfc H.batches H.count_nat_l hW hr (H.prepare_l b l) ?_
  intro k _ a d _ _ e g u m c
  rcases g u m c with ⟨Q, q, v, w, n⟩ | ⟨Q, q, v, w, y, o⟩
  · exact Or.inl ⟨Q, q, v, w, block_up_l n e⟩
  · exact Or.inr ⟨Q, q, v, w, y, offer_up_l e o⟩

private theorem next_l {T s a k W} (ma : M.mem a 𝒟) (r : Lc_ready_d I ω B 𝒟 C T s k a)
    (w : M.IsSetFunction I W) :
    ∃ R, M.mem R B ∧ Lc_choose_d I ω B C T s a k W R := by
  by_cases has : ∃ u, M.mem u T ∧ Fseq_end_d I ω u s k
  · obtain ⟨u, m, c⟩ := has
    rcases r u m c with ⟨P, b, l, t, h⟩ | ⟨Q, q, l, t, rich, o⟩
    · refine ⟨P, b, ?_⟩
      intro v _ e
      obtain rfl := fseq_end_rebuild_l I H.ext c e
      exact ⟨l, t, Or.inl h⟩
    · obtain ⟨V, d, e, g, y⟩ := o W w
      obtain ⟨R, hR, n, v, dec⟩ := rich V d e g a ma
      refine ⟨R, hR, ?_⟩
      intro j _ f
      obtain rfl := fseq_end_rebuild_l I H.ext c f
      exact ⟨sub_trans_l n (sub_trans_l e l), v, Or.inr ⟨dec,
        fun i hi Y j' h => H.diff_down_l d hR n (y i hi Y j' h)⟩⟩
  · exact ⟨p, H.base, fun u m c => (has ⟨u, m, c⟩).elim⟩

/-- 每个内部长度 k 的旧表可延长一项。DC 及有限列并给出同一份内部总表。 -/
theoremₛ greedy_l {T s} (b : M.mem T B) (l : T ⊑ p) :
    ∃ a, M.mem a 𝒟 ∧ ∃ G, M.IsSetFunctionFromTo I G ω B ∧
      ∀ k R, M.PairMember I k R G → Lc_choose_d I ω B C T s a k G R := by
  have z := H.zf
  obtain ⟨a, ma, ready⟩ := H.uniform_l (s := s) b l
  obtain ⟨S, seq⟩ := ZF.fseq_space_exists_l I z H.nat B
  obtain ⟨e, empty, ew⟩ := H.nat.1.1
  have init : M.mem e S := (seq e).mpr ⟨e, ew, Descriptive.ds_empty_fun_l I empty⟩
  letₛ A := ⟪W, V ∈ S | ∃ k R, Formula.satisfies_isDomain_iff(k, W) ∧
    Lc_choose_d(ω, B, C, T, s, a, k, W, R) ∧ fseq_end_sat_l(ω, V, W, R)⟫ using I with hA, rel
  have step (W) (m : M.mem W S) : ∃ V, M.mem V S ∧ M.PairMember I W V A := by
    obtain ⟨k, hk, f⟩ := (seq W).mp m
    obtain ⟨R, r, c⟩ := H.next_l ma (ready k hk) f.1
    obtain ⟨j, V, v, g, y⟩ := ZF.fseq_end_exists_l I z H.nat hk f r
    have hV := (seq V).mpr ⟨j, v, g⟩
    exact ⟨V, hV, (rel W V).mpr ⟨m, hV, k, R, f.2.1, c, y⟩⟩
  obtain ⟨D, fn, zero, nxt⟩ := ZFC.dependent_choice_l I H.zfc H.nat init step
  obtain ⟨G, g, rows⟩ := Descriptive.ds_path_run_l I z H.nat
    (fun t h => (seq t).mp h) fn empty zero (by
      intro i j x y v h k
      obtain ⟨_, _, _, R, _, _, end'⟩ := (rel x y).mp (nxt i j x y v h k)
      exact ⟨R, end'⟩)
  refine ⟨a, ma, G, g, ?_⟩
  intro k R m
  have hw := g.input_mem_of_pairMember m
  obtain ⟨j, hj, jw⟩ := H.nat.1.2 k hw
  obtain ⟨W, _, x⟩ := fn.2.2 k hw
  obtain ⟨V, _, y⟩ := fn.2.2 j jw
  obtain ⟨_, _, k', R', dm, c, v⟩ := (rel W V).mp (nxt k j W V hj x y)
  obtain ⟨w, sub⟩ := rows _ _ x
  have ek := dm.eq H.ext w.2.1
  subst k'
  obtain rfl := g.1.2 k R R' m (lift_entry_l (rows _ _ y).2 (H.end_digit_l w.2.1 v))
  intro u h d
  obtain ⟨q, z', o⟩ := c u h d
  refine ⟨q, z', o.imp_right ?_⟩
  rintro ⟨det, avoid⟩
  refine ⟨det, ?_⟩
  intro i hi Y prev
  obtain ⟨y', _, e'⟩ := w.2.2 i hi
  obtain rfl := g.1.2 i Y y' prev (lift_entry_l sub e')
  exact avoid i hi Y e'

end SplitCase

end YesMetaZFC.Model.Forcing.Internal.Laver

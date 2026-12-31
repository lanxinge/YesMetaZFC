import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Fork

/-! # 有限避让，在地模型自己的 ω 上归纳 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset

variable (I : kpair_convention_l.Interpretation M)

set_predicate Lc_avoid_d / lc_avoid_m (C a k W P) in M using I :=
  ⟪∀ i ∈ k, ∀ Y, Formula.satisfies_orderedPairMem_iff(i, Y, W) → Lc_dec_d(C, Y, a) → Lc_diff_d(C, P, Y, a)⟫

set_predicate Lc_offer_d / lc_offer_m (B C Q s n a) in M using I :=
  ⟪∀ W, Formula.satisfies_isFunction_iff(W) →
    ∃ P ∈ B, P ⊆ Q ∧ Lt_at_d(P, s) ∧ Lc_avoid_d(C, a, n, W, P)⟫

set_predicate Lc_stage_d / lc_stage_m (B 𝒟 C p n) in M using I :=
  ⟪∀ Q ∈ B, Q ⊆ p → ∀ s, Lt_at_d(Q, s) → Lc_rich_d(B, 𝒟, C, Q, s) →
    ∃ a ∈ 𝒟, Lc_offer_d(B, C, Q, s, n, a)⟫

variable {I} {ω J F B 𝒟 C p : M.Domain}

theoremₛ offer_up_l {Q s k a b} (e : a ⊑ b)
    (o : Lc_offer_d I B C Q s k a) : Lc_offer_d I B C Q s k b := by
  intro W f
  obtain ⟨P, m, h, g, v⟩ := o W f
  exact ⟨P, m, h, g, fun i t Y y d => diff_up_l (v i t Y y (dec_restrict_l d e)) e⟩

theoremₛ rich_down_l {Q R s} (h : Lc_rich_d M B 𝒟 C Q s) (e : R ⊑ Q) :
    Lc_rich_d M B 𝒟 C R s := fun T m g => h T m (sub_trans_l g e)

namespace SplitCase
variable (H : SplitCase I ω J F B 𝒟 C p)
include H

private theorem avoid_next_l {Q s n j a P R} (step : M.SuccessorOf j n)
    (m : M.mem P B) (u : P ⊑ Q) (o : Lc_offer_d I B C P s n a)
    (g : M.mem R B) (v : R ⊑ Q) (l : Lc_offer_d I B C R s n a)
    (c : Lc_diff_d M C P R a) : Lc_offer_d I B C Q s j a := by
  intro W f
  have useSide {T} (t : M.mem T B) (e : T ⊑ Q) (w : Lc_offer_d I B C T s n a)
      (ok : ∀ Y, M.PairMember I n Y W → Lc_dec_d M C Y a → Lc_diff_d M C T Y a) :
      ∃ V, M.mem V B ∧ V ⊑ Q ∧ Lt_at_d M V s ∧ Lc_avoid_d I C a j W V := by
    obtain ⟨V, b, d, r, i⟩ := w W f
    refine ⟨V, b, sub_trans_l d e, r, ?_⟩
    intro k h Y y z
    rcases (step k).mp h with x | x
    · exact i k x Y y z
    · obtain rfl := H.ext.eq_of_same_members k n x
      exact H.diff_down_l t b d (ok Y y z)
  by_cases last : ∃ Y, M.PairMember I n Y W ∧ Lc_dec_d M C Y a
  · obtain ⟨Y, y, d⟩ := last
    rcases decide_pair_l c d with e | e
    · exact useSide m u o (fun A h _ => f.2 n Y A y h ▸ e)
    · exact useSide g v l (fun A h _ => f.2 n Y A y h ▸ e)
  · exact useSide m u o (fun A h d => (last ⟨A, h, d⟩).elim)

/-- 先统一坐标界 a，再任给地面函数表 W。归纳不依赖外部自然数枚举。 -/
theoremₛ stage_l (n : M.Domain) (hn : M.mem n ω) : Lc_stage_d I B 𝒟 C p n := by
  have z := H.zf
  apply H.nat.induction (Lc_stage_d I B 𝒟 C p) _ _ _ n hn
  · letₛ D := ⟪i ∈ ω | Lc_stage_d(B, 𝒟, C, p, i)⟫ using I
    exact ⟨D, hD⟩
  · intro e h Q m _ s r _
    obtain ⟨a, v⟩ := H.batches.some_l H.zf H.nat
    exact ⟨a, v, fun _ _ => ⟨Q, m, sub_refl_l _, r, fun i a => (h i a).elim⟩⟩
  · intro i _ ih j step Q q d s t rich
    obtain ⟨a, ha, P, m, u, w, R, g, v, r, c⟩ := H.fork_l q d t rich
    obtain ⟨x, hx, o⟩ := ih P m (sub_trans_l u d) s w (rich_down_l rich u)
    obtain ⟨y, hy, l⟩ := ih R g (sub_trans_l v d) s r (rich_down_l rich v)
    obtain ⟨b, hb, xb, yb⟩ := H.batches.two_l H.zf H.nat hx hy
    obtain ⟨d', hd, bd, ad⟩ := H.batches.two_l H.zf H.nat hb ha
    exact ⟨d', hd, H.avoid_next_l step m u (offer_up_l (sub_trans_l xb bd) o)
      g v (offer_up_l (sub_trans_l yb bd) l) (diff_up_l c ad)⟩

end SplitCase

end YesMetaZFC.Model.Forcing.Internal.Laver

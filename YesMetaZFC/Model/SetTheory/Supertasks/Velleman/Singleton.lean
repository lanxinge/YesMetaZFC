import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Synchronous

/-! # Velleman 问题的单点值域反例，有限区间判据版本 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

open Arrival

theoremₛ Vanish_l.cauchy_l {Y : Path} (h : Vanish_l Y) : Cauchy_l Y := by
  intro e p
  obtain ⟨b,v⟩ := h (e/2) (by grind)
  refine ⟨b,fun i j l r => ?_⟩
  have a := v i l
  have c := v j (Nat.le_trans l r)
  unfold Near_l at *
  grind

/-- 一条固定的有理数项级数，原次序不柯西。
有一个相邻跳变数一致有界的排列修复它到零。
每个相邻跳变数一致有界的排列只要给出柯西部分和就必趋零。
相邻跳变数在原下标轴上计算，等价于已取集的区间分量数有界。 -/
theoremₛ singleton_l :
    ∃ a : Nat → Rat,
      ¬ Cauchy_l (total_l a) ∧
      (∃ f, Hotel.Full_l f ∧ Bounded_l f ∧ Vanish_l (total_l (a ∘ f))) ∧
      ∀ f, Hotel.Full_l f → Bounded_l f →
        Cauchy_l (total_l (a ∘ f)) → Vanish_l (total_l (a ∘ f)) := by
  obtain ⟨U,g,start,large,small,rough⟩ := rough_path_l
  obtain ⟨p,q,layout⟩ := layout_l start
  obtain ⟨a,copy⟩ := layout.pair_l.copy_l U
  exact ⟨a,diverges_l layout large copy,
    ⟨sync_l p q,layout.pair_l.full_l,layout.bounded_l,cancels_l copy small⟩,
    fun _ full bound => only_zero_l rough layout.pair_l copy full bound⟩

end YesMetaZFC.SetTheory.Supertasks.Velleman

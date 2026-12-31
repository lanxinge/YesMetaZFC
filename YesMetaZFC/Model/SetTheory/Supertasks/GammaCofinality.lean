import YesMetaZFC.Model.SetTheory.Supertasks.GammaCountable

/-! # 两个端点基数的共尾数不能为可数

以指标类型上的分解和合并表示，不使用额外的基数算术公理。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Gamma
open Masks Urn Classical
universe u

/-- 𝔡(≠*,h) 以下的可数并仍在其下。
第 m 个指标族只使用 2^m(2j+1) 这些位置。 -/
theoremₛ hit_sigma_l {I : Nat → Type u}
    (q : ∀ m, I m → I m × I m) (pair : ∀ m, Function.Surjective (q m))
    (h : ∀ m, Hit_l (I m) alphabet_l) :
    Hit_l (Sigma I) alphabet_l := by
  intro Y fit
  have row m : ∃ X : Plan, ∀ i : I m, Often_l (fun j => X j = Y ⟨m,i⟩ (row_l m j)) := by
    let a (i : I m) (_ j : Nat) := Y ⟨m,i⟩ (row_l m j)
    have limit i t j (p : 0 < j) : a i t j < alphabet_l (2^(m+2)*j) := by
      apply Nat.lt_of_lt_of_le (fit _ _)
      apply alphabet_le_l
      rw [row_l,Nat.pow_add 2 m 2,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    obtain ⟨X,v⟩ := (h m).rows_l (q m) (pair m) a (fun _ => m+2) limit
    exact ⟨X 0,v 0⟩
  obtain ⟨F,u⟩ := Classical.axiomOfChoice row
  have val n : ∃ x, ∀ m j, n = row_l m j → x = F m j := by
    by_cases ok : ∃ m j, n = row_l m j
    · obtain ⟨m,j,e⟩ := ok
      refine ⟨F m j,fun s k v => ?_⟩
      obtain ⟨rfl,rfl⟩ := row_unique_l (e.symm.trans v)
      rfl
    · exact ⟨0,fun m j v => (ok ⟨m,j,v⟩).elim⟩
  obtain ⟨X,x⟩ := Classical.axiomOfChoice val
  refine ⟨X,?_⟩
  rintro ⟨m,i⟩ b
  obtain ⟨j,l,e⟩ := u m i b
  exact ⟨_,Nat.le_trans l (Nat.le_of_lt (row_large_l m j)),(x _ m j rfl).trans e⟩

/-- 若可数并能覆盖每张清单，其中某个子族已经能逐个覆盖所有目标。 -/
theoremₛ lists_sigma_l {I : Nat → Type u} {X : Sigma I → Bits} (h : CoversLists_l X) :
    ∃ m, CoversZero_l (fun i : I m => X ⟨m,i⟩) := by
  apply Classical.byContradiction
  intro no
  have fail m : ∃ Y, ∀ i : I m, ¬ Zero_l (X ⟨m,i⟩) Y := by
    apply Classical.byContradiction
    intro all
    refine no ⟨m,fun Y => Classical.byContradiction fun v => all ⟨Y,?_⟩⟩
    exact fun i e => v ⟨i,e⟩
  obtain ⟨Y,u⟩ := Classical.axiomOfChoice fail
  obtain ⟨⟨m,i⟩,good⟩ := h Y
  exact u m i (good m)

end YesMetaZFC.SetTheory.Supertasks.Gamma

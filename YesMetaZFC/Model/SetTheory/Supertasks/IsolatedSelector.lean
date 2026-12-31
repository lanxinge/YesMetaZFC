import YesMetaZFC.Model.SetTheory.Supertasks.PartialSelector

/-! # 让命中位置彼此不相邻

先对偶位置选择，再在各目标已命中的无限定义域上对奇位置选择。
两次求出的值合并后，每条目标都无穷多次得到一对「指定有限码，空位」。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Selectors
open Masks Classical
universe u
variable {I : Type u}

theoremₛ Predict_l.next_l (predict : Predict_l I) (P : I → Bits) (v : I → Plan) (b : Plan)
    (inf : ∀ i, Often_l (P i)) (bd : ∀ i k, P i k → v i k ≤ b k)
    (a : Plan) (locality : ∀ k, a k = k ∨ a k = k+1) :
    ∃ f : Plan, ∀ i, Often_l (fun k => P i k ∧ f (a k) = v i k) := by
  let R i n := ∃ k, P i k ∧ a k = n
  have wide i : Often_l (R i) := by
    intro m
    obtain ⟨k,l,p⟩ := inf i m
    exact ⟨a k,by have := locality k; omega,k,p,rfl⟩
  have get i n : ∃ k, R i n → P i k ∧ a k = n := by
    by_cases y : R i n
    · exact y.imp fun _ p _ => p
    · exact ⟨0,fun p => (y p).elim⟩
  obtain ⟨t,rule⟩ := Classical.axiomOfChoice fun i => Classical.axiomOfChoice (get i)
  let V i n := v i (t i n)
  let B n := b n + b (n-1)
  have bound (i : I) n (p : R i n) : V i n ≤ B n := by
    obtain ⟨q,e⟩ := rule i n p
    apply Nat.le_trans (bd _ _ q)
    rcases locality (t i n) with l | l
    · rw [← l, e]
      exact Nat.le_add_right _ _
    · rw [show t i n = n-1 by omega]
      exact Nat.le_add_left _ _
  obtain ⟨f,hit⟩ := predict R V B wide bound
  refine ⟨f,fun i m => ?_⟩
  obtain ⟨n,l,p,h⟩ := hit i (m+1)
  obtain ⟨r,e⟩ := rule i _ p
  exact ⟨t i n,by have := locality (t i n); omega,r,(congrArg f e).trans h⟩

defₛ Active_l (f : Plan) (k : Nat) := f k ≠ 0 ∧ f (k+1) = 0

theoremₛ Active_l.next_blank_l {f k} (p : Active_l f k) : ¬ Active_l f (k+1) :=
  fun q => q.1 p.2

theoremₛ Predict_l.isolate_l (p : Predict_l I) (P : I → Bits) (v : I → Plan) (b : Plan)
    (inf : ∀ i, Often_l (P i)) (bd : ∀ i k, P i k → v i k ≤ b k) :
    ∃ f : Plan, ∀ i, Often_l (fun k => P i k ∧ Active_l f k ∧ f k = v i k+1) := by
  let a k := if k%2 = 0 then k else k+1
  let c k := if k%2 = 0 then k+1 else k
  let s i k := if k%2 = 0 then v i k+1 else 0
  let t i k := if k%2 = 0 then 0 else v i k+1
  obtain ⟨e,he⟩ := p.next_l P s (fun k => b k+1) inf
    (fun i k v => by have h := bd i k v; dsimp [s]; split <;> omega) a
    (fun k => by dsimp [a]; split <;> simp)
  obtain ⟨o,ho⟩ := p.next_l _ t (fun k => b k+1) he
    (fun i k v => by have h := bd i k v.1; dsimp [t]; split <;> omega) c
    (fun k => by dsimp [c]; split <;> simp)
  let f k := if k%2 = 0 then e k else o k
  refine ⟨f,fun i => (ho i).mono_l ?_⟩
  rintro k ⟨⟨pk,left⟩,right⟩
  refine ⟨pk,?_⟩
  by_cases h : k%2 = 0
  · have no : (k+1)%2 ≠ 0 := by omega
    simp only [a,c,s,t,h,ite_true] at left right
    simp [Active_l,f,h,no,left,right]
  · have yes : (k+1)%2 = 0 := by omega
    simp only [a,c,s,t,h,ite_false] at left right
    simp [Active_l,f,h,yes,left,right]

end YesMetaZFC.SetTheory.Supertasks.Selectors

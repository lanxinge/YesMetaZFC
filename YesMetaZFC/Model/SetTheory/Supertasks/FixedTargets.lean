import YesMetaZFC.Model.SetTheory.Supertasks.ImitationCost

/-! # 即使每个目标都是一条固定的清空日程，阈值也不下降

每一列自己指定严格递增的观察轮数。可以额外要求相邻观察轮之间
超过任意预给的增长速度。 -/
namespace YesMetaZFC.SetTheory.Supertasks.Urn
open Selectors Classical
universe u

defₛ Rapid_l (step L : Plan) : Prop :=
  (∀ k, k ≤ L k) ∧ ∀ k, L k < L (k+1) ∧ step (L k) < L (k+1)

defₛ FixedTargets_l (I : Type u) (step : Plan) : Prop :=
  ∀ (L : I → Plan) (G : I → Plan), (∀ i, Rapid_l step (L i)) →
    (∀ i, Realizes_l 10 (fun _ => False) (G i)) →
    ∃ y, Realizes_l 10 (fun _ => False) y ∧ ∀ i, Imitates_l y (L i) (fun _ => G i)

variable {I : Type u} {K : Nat} {S : Nat → Prop} {r : Plan}

theoremₛ Imitates_l.thin_l {G : Nat → Plan} {L : Plan} (fit : Imitates_l r L G) (step : Plan) :
    ∃ n : Plan, Rapid_l step (L ∘ n) ∧ ∀ j, j ≤ n j ∧
      j * mismatches_l r (G (n j)) (L (n j)) ≤ L (n j) := by
  obtain ⟨f,v⟩ := Classical.axiomOfChoice fun j => Classical.axiomOfChoice (fit j)
  let b : Plan := Nat.rec 0 fun j t => j+1+L (f j t)+step (L (f j t))
  let n k := f k (b k)
  have high j : j ≤ b j := by
    cases j with
    | zero => exact Nat.zero_le _
    | succ j => exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  refine ⟨n,⟨fun j => Nat.le_trans (high j) (v j _).2.1,?_⟩,fun j =>
    ⟨Nat.le_trans (high j) (v j _).1,(v j _).2.2⟩⟩
  intro k
  have a : k+1+L (n k)+step (L (n k)) ≤ L (n (k+1)) := (v (k+1) (b (k+1))).2.1
  simp only [Function.comp_apply]
  omega

theoremₛ freeze_l (start : Realizes_l K S r) (step : Plan)
    (L : Plan) (G : Nat → Plan) (big : Long_l L) (ok : ∀ n, Realizes_l K S (G n)) :
    ∃ g H, Realizes_l K S g ∧ Rapid_l step H ∧
      ∀ y, Imitates_l y H (fun _ => g) → Imitates_l y L G := by
  obtain ⟨g,h,_,fit⟩ := universal_l start 0 (fun _ => L) (fun _ => big) (fun _ => G) (fun _ => ok)
  obtain ⟨n,t,p⟩ := (fit 0).thin_l step
  refine ⟨g,_,h,t,?_⟩
  intro y test a b
  obtain ⟨j,s,z,d⟩ := test (2*a) (2*a+b)
  change 2*a*mismatches_l y g (L (n j)) ≤ L (n j) at d
  obtain ⟨w,c⟩ := p j
  have e := Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 2*a ≤ j)) c
  refine ⟨n j,by omega,Nat.le_trans (by omega : b ≤ 2*a+b) z,?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_left _ (triangle_l y g (G (n j)) (L (n j))))
  rw [Nat.mul_add]
  rw [Nat.mul_assoc] at e d
  omega

theoremₛ fixed_iff_predict_l (step : Plan) :
    FixedTargets_l I step ↔ Predict_l I := by
  have base : Realizes_l 10 (fun _ => False) (rotate_l 1 0) := rotate_works_l (by decide)
  constructor
  · intro fixed
    apply predict_of_empty_l
    intro L G big ok
    obtain ⟨g,rule⟩ := Classical.axiomOfChoice fun i =>
      freeze_l base step (L i) (G i) (big i) (ok i)
    obtain ⟨H,h⟩ := Classical.axiomOfChoice rule
    obtain ⟨y,_,fit⟩ := fixed H g (fun i => (h i).2.1) (fun i => (h i).1)
    exact ⟨y,fun i => (h i).2.2 _ (fit i)⟩
  · intro pred L G long law
    exact imitate_of_predict_l pred _ _ _ base L (fun i _ => G i)
      (fun i b => ⟨b,Nat.le_refl _,(long i).1 b⟩) (fun i _ => law i)

theoremₛ fixed_iff_small_l (step : Plan) (q : I → List I × Nat) (onto : Function.Surjective q) :
    FixedTargets_l I step ↔ Small_l I :=
  (fixed_iff_predict_l step).trans (selector_iff_l q onto).symm

theoremₛ fixed_iff_varying_l (step : Plan) :
    FixedTargets_l I step ↔ CanImitate_l I :=
  (fixed_iff_predict_l step).trans (imitate_iff_predict_l I).symm

end YesMetaZFC.SetTheory.Supertasks.Urn

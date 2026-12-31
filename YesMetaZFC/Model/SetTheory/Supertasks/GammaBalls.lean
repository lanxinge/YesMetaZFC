import YesMetaZFC.Model.SetTheory.Supertasks.GammaRates

/-! # 低一致率关系的候选数界

对每个固定 t，存在常数 c，使长度 c·a 足以容纳 2^a 个带编号的词，
且任何对照词的低一致率候选不超过 c+1 个。所有计数都在普通有限词上完成。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Gamma
open Urn Masks Classical Cube

noncomputable def agree_l (X Y : Bits) := tally_l (fun j => X j ↔ Y j)
defₛ Bad_l (t n : Nat) (X Y : Bits) : Prop := (2*(t+1))*agree_l X Y n ≤ t*n

theoremₛ agree_cong_l {X X' Y Y' : Bits} {n}
    (a : ∀ i, i < n → (X i ↔ X' i)) (b : ∀ i, i < n → (Y i ↔ Y' i)) :
    agree_l X Y n = agree_l X' Y' n :=
  Nat.le_antisymm
    (tally_mono_l (fun i l e => (a i l).symm.trans (e.trans (b i l))))
    (tally_mono_l (fun i l e => (a i l).trans (e.trans (b i l).symm)))

theoremₛ local_l (t n : Nat) : Local_l (Bad_l t n) n := by
  intro X Y a V
  unfold Bad_l
  rw [agree_cong_l a (Y := V) (Y' := V) (fun _ _ => Iff.rfl)]

noncomputable def score_l (t n : Nat) (X Y : Bits) :=
  (t+1)^(agree_l X Y n) * (t+3)^(n-agree_l X Y n)

private theorem next_l (t n : Nat) (X Y : Bits) (b : Prop) :
    score_l t (n+1) X (change_l Y n b) =
      (if (X n ↔ b) then t+1 else t+3) * score_l t n X Y := by
  have h : agree_l X (change_l Y n b) n = agree_l X Y n :=
    agree_cong_l (fun _ _ => Iff.rfl) (fun i l => by simp [change_l,Nat.ne_of_lt l])
  have e : agree_l X (change_l Y n b) (n+1) =
      agree_l X Y n + if X n ↔ b then 1 else 0 := by
    unfold agree_l at *
    rw [tally_l,h,show change_l Y n b n = b by simp [change_l]]
    split <;> rfl
  have a : agree_l X Y n ≤ n := by
    have := tally_compl_l (fun i => X i ↔ Y i) n
    unfold agree_l; omega
  unfold score_l
  rw [e]
  split
  · rw [Nat.pow_succ,show n+1-(agree_l X Y n+1) = n-agree_l X Y n by omega]
    grind
  · rw [Nat.add_zero (agree_l X Y n),show n+1-agree_l X Y n = (n-agree_l X Y n)+1 by omega,
      Nat.pow_succ (t+3)]
    grind

theoremₛ total_l (t n : Nat) (X : Bits) :
    cube_l n (score_l t n X) = 2^n*(t+2)^n := by
  induction n with
  | zero => simp [cube_l,score_l,agree_l,tally_l]
  | succ n ih =>
    rw [cube_l]
    have step Y : score_l t (n+1) X (change_l Y n True) +
        score_l t (n+1) X (change_l Y n False) = 2*(t+2)*score_l t n X Y := by
      rw [next_l,next_l]
      by_cases p : X n <;> simp [p] <;> grind
    rw [cong_l step,scale_l,ih,Nat.pow_succ,Nat.pow_succ]
    grind

theoremₛ floor_l (t a : Nat) (X Y : Bits)
    (low : Bad_l t (2*(t+1)*a) X Y) :
    ((t+1)^t * (t+3)^(t+2))^a ≤ score_l t (2*(t+1)*a) X Y := by
  have pos : 0 < 2*(t+1) := by omega
  unfold Bad_l at low
  rw [← Nat.mul_assoc t,Nat.mul_comm t (2*(t+1)),Nat.mul_assoc (2*(t+1)) t] at low
  have s := Nat.le_of_mul_le_mul_left low pos
  let d := t*a - agree_l X Y (2*(t+1)*a)
  have diff : 2*(t+1)*a - agree_l X Y (2*(t+1)*a) = d + (t+2)*a := by
    unfold d
    have w : 2*(t+1)*a=t*a+(t+2)*a := by grind
    omega
  rw [score_l,diff,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.pow_add (t+3)]
  conv => lhs; rw [show t*a = agree_l X Y (2*(t+1)*a) + d by unfold d; omega,
    Nat.pow_add (t+1)]
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) d))

private theorem rare_l {t k a : Nat} (p : 0 < a)
    (amp : 8*((t+2)^(2*(t+1)))^k ≤ ((t+1)^t*(t+3)^(t+2))^k) :
    Rare_l (Bad_l t (2*(t+1)*k*a)) (2*(t+1)*k*a) (2^a) := by
  rw [Nat.mul_assoc (2*(t+1)) k a]
  let n := 2*(t+1)*(k*a)
  let b := 2*2^a*2^a
  have lb : b ≤ 8^a := by
    have e := Nat.pow_le_pow_right (n := 2) (by decide) p
    rw [Nat.pow_one] at e
    rw [show 8=2*2*2 by decide,Nat.mul_pow,Nat.mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ e)
  have up : b*(t+2)^n ≤ ((t+1)^t*(t+3)^(t+2))^(k*a) := by
    have h := Nat.pow_le_pow_left amp a
    rw [Nat.mul_pow 8,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul] at h
    exact Nat.le_trans (Nat.mul_le_mul_right _ lb) h
  intro X
  let F Y := ind_l (Bad_l t n X Y)
  have le Y : ((t+2)^n*b) * F Y ≤ score_l t n X Y := by
    by_cases r : Bad_l t n X Y
    · rw [show F Y = 1 by simp [F,ind_l,r],Nat.mul_one,Nat.mul_comm _ b]
      exact Nat.le_trans up (floor_l t (k*a) X Y r)
    · simp [F,ind_l,r]
  have sum := mono_l le n
  rw [scale_l,total_l,Nat.mul_assoc,Nat.mul_comm (2^n)] at sum
  exact Nat.le_of_mul_le_mul_left sum (Nat.pow_pos (by omega))

/-- 一张表同时控制所有输入词的候选数，词长对消息位数是线性的。 -/
theoremₛ tables_l (t : Nat) :
    ∃ c : Nat, 0 < c ∧ ∀ a, 0 < a → ∃ C : Mask, ∀ X,
      tally_l (fun j => Bad_l t (c*a) X (C j)) (2^a) < c+2 := by
  obtain ⟨k,l,v⟩ := Rates.ratio_l (Nat.pow_pos (by omega)) (Rates.gain_l t)
  let c := 2*(t+1)*k
  refine ⟨c,Nat.mul_pos (by omega) l,fun a p => ?_⟩
  apply (rare_l p v).table_l (local_l _ _) (Nat.two_pow_pos _)
  rw [Nat.mul_comm 2 (2^(c*a)),← Nat.pow_succ,← Nat.pow_mul]
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  rw [Nat.mul_add,Nat.mul_comm a c]
  omega

end YesMetaZFC.SetTheory.Supertasks.Gamma

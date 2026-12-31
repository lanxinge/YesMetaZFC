import YesMetaZFC.Model.SetTheory.Supertasks.MaskBalance
import YesMetaZFC.Logic.Arithmetic.NatPairing

/-! # 允许根据之前的全部渐近回答选择下一个掩码

回答是一整张前缀计数表模去次线性误差，不要求比例本身有极限。
用每次都返回半数的假想应答生成一条记录，再证明有连续统多条
真实灯号同时实现这份记录。 -/
namespace YesMetaZFC.SetTheory.Supertasks.Masks
open Urn YesMetaZFC.Logic.Arithmetic.NatPairing

abbrev Counts := Nat → Nat → Nat

defₛ Equivalent_l (A B : Counts) : Prop :=
  ∀ p : Nat, ∃ b, ∀ k, b ≤ k → ∀ n, n ≤ size_l k →
    Near_l p (size_l k) (A k n) (B k n)

theoremₛ equivalent_refl_l (A : Counts) : Equivalent_l A A := by
  exact fun _ => ⟨0,fun _ _ _ _ => ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩⟩

theoremₛ Equivalent_l.symm_l {A B} (p : Equivalent_l A B) : Equivalent_l B A := by
  intro j
  obtain ⟨b,h⟩ := p j
  exact ⟨b,fun k l n t => ⟨(h k l n t).2,(h k l n t).1⟩⟩

theoremₛ Equivalent_l.trans_l {A B C} (p : Equivalent_l A B) (q : Equivalent_l B C) :
    Equivalent_l A C := by
  intro j
  obtain ⟨b,h⟩ := p (2*j)
  obtain ⟨c,g⟩ := q (2*j)
  refine ⟨b+c,fun k l n t => ?_⟩
  have a := h k (by omega) n t
  have e := g k (by omega) n t
  unfold Near_l at *
  simp only [Nat.mul_assoc] at a e
  omega

def record_l : Setoid Counts where
  r := Equivalent_l
  iseqv := ⟨equivalent_refl_l,fun h => h.symm_l,fun h p => h.trans_l p⟩

abbrev Answer := Quotient record_l

/-- 为避免奇数项的舍入问题，计数统一乘 2。 -/
noncomputable def answer_l (T X : Mask) : Answer :=
  Quotient.mk record_l (fun k n => 2*kept_l T X k n)

noncomputable def half_answer_l (T : Mask) : Answer :=
  Quotient.mk record_l (fun k n => tally_l (T k) n)

theoremₛ answer_eq_l {T X Y : Mask} :
    answer_l T X = answer_l T Y ↔ Same_l T X Y := by
  constructor
  · intro e p
    have t : Equivalent_l (fun k n => 2*kept_l T X k n) (fun k n => 2*kept_l T Y k n) :=
      Quotient.exact e
    obtain ⟨b,u⟩ := t p
    refine ⟨b,fun k l n v => ?_⟩
    have h := u k l n v
    unfold Near_l at *
    rw [Nat.mul_left_comm p 2,Nat.mul_left_comm p 2] at h
    omega
  · intro h
    apply Quotient.sound
    intro p
    obtain ⟨b,q⟩ := h (p*2)
    refine ⟨b,fun k l n t => ?_⟩
    have v := q k l n t
    unfold Near_l at *
    simp only [Nat.mul_assoc] at v
    exact v

abbrev Strategy := List Answer → Mask

noncomputable def history_l (Q : Strategy) (X : Mask) : Nat → List Answer
  | 0 => []
  | n+1 => let h := history_l Q X n; answer_l (Q h) X :: h

noncomputable def neutral_l (Q : Strategy) : Nat → List Answer
  | 0 => []
  | n+1 => let h := neutral_l Q n; half_answer_l (Q h) :: h

theoremₛ adaptive_l (Q : Strategy) :
    ∃ (X : Bits → Mask) (D : Mask),
      (∀ r n, history_l Q (X r) n = neutral_l Q n) ∧
        ∀ r s, answer_l D (X r) = answer_l D (X s) ↔ Eventual_l r s := by
  let T n := Q (neutral_l Q n)
  obtain ⟨X,D,half,_,detect⟩ := hidden_l T
  refine ⟨X,D,?_,fun r s => answer_eq_l.trans (detect r s)⟩
  intro r n
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq : answer_l (T n) (X r) = half_answer_l (T n) := Quotient.sound (half n r)
    rw [history_l,neutral_l,ih]
    exact congrArg (fun a => a :: neutral_l Q n) eq

noncomputable def repeat_l (r : Bits) (i : Nat) : Prop := r (unpair_l i).1

theoremₛ repeat_iff_l (r s : Bits) :
    Eventual_l (repeat_l r) (repeat_l s) ↔ r = s := by
  constructor
  · rintro ⟨b,t⟩
    funext i
    apply propext
    simpa only [repeat_l,unpair_pair_l] using t (pair_l i b) (pair_le i b).2
  · rintro rfl
    exact ⟨0,fun _ _ => Iff.rfl⟩

/-- 任意确定性自适应策略都存在一族完整记录相同的灯号。策略给定后，
可用额外一个针对该族的掩码把每个外部实数逐一分开。 -/
theoremₛ adaptive_exact_l (Q : Strategy) :
    ∃ (X : Bits → Mask) (D : Mask), Function.Injective X ∧
      (∀ r n, history_l Q (X r) n = neutral_l Q n) ∧
      ∀ r s, answer_l D (X r) = answer_l D (X s) ↔ r = s := by
  obtain ⟨X,D,run,read⟩ := adaptive_l Q
  have e r s := (read (repeat_l r) (repeat_l s)).trans (repeat_iff_l r s)
  exact ⟨fun r => X (repeat_l r),D,fun r s h => (e r s).mp (congrArg (answer_l D) h),
    fun r => run _,e⟩

end YesMetaZFC.SetTheory.Supertasks.Masks

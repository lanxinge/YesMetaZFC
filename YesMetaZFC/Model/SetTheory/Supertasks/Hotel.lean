import YesMetaZFC.Model.SetTheory.Supertasks.Urn
import YesMetaZFC.Model.SetTheory.Supertasks.WitnessBound

/-! # 希尔伯特旅馆与罐子共用同一个逆像障碍

一列只搬动有限多位住客的满房排列，逐客房号都能最终稳定。
如果某个房间在极限中空出，其原住客编号必逃出每个固定有限集合。
保留任意单调入住界的情形也成立。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Hotel

defₛ Full_l (p : Plan) : Prop := Function.Injective p ∧ Function.Surjective p

defₛ FiniteMove_l (p : Plan) : Prop := ∃ b, ∀ x, b ≤ x → p x = x

defₛ Converges_l (p : Nat → Plan) (f : Plan) : Prop :=
  ∀ i, ∃ b, ∀ n, b ≤ n → p n i = f i

defₛ Escape_l (p : Nat → Plan) (x : Nat) : Prop :=
  ∀ k, ∃ m, ∀ n, m ≤ n → ∀ i, i < k → p n i ≠ x

def exchange_l (a b i : Nat) : Nat :=
  if i = a then b else if i = b then a else i

theoremₛ exchange_square_l (a b i : Nat) : exchange_l a b (exchange_l a b i) = i := by
  by_cases e : i = a
  · subst i
    by_cases q : a = b <;> simp [exchange_l,q,Ne.symm]
  · by_cases q : i = b
    · subst i
      simp [exchange_l,e]
    · simp [exchange_l,e,q]

variable {f g b : Plan} {p : Nat → Plan}

theoremₛ Full_l.exchange_l (s : Full_l f) (i j : Nat) :
    Full_l (fun k => f (Hotel.exchange_l i j k)) := by
  constructor
  · intro x y eq
    exact (exchange_square_l i j x).symm.trans ((congrArg (Hotel.exchange_l i j) (s.1 eq)).trans
      (exchange_square_l i j y))
  · intro y
    obtain ⟨k,rfl⟩ := s.2 y
    exact ⟨_,congrArg f (exchange_square_l i j k)⟩

theoremₛ FiniteMove_l.exchange_l (s : FiniteMove_l f) (i j : Nat) :
    FiniteMove_l (fun k => f (Hotel.exchange_l i j k)) := by
  obtain ⟨m,h⟩ := s
  refine ⟨m+i+j+1,fun k l => ?_⟩
  simp only [Hotel.exchange_l,show k ≠ i by omega,show k ≠ j by omega,ite_false]
  exact h _ (by omega)

/-- 任何逐客注入分房的有限前缀，都能补成只动有限住客的满房排列。
逐客房号上界若单调，也可在补全时原样保留。 -/
theoremₛ repair_l (inj : Function.Injective f) (fits : ∀ i, f i < b i)
    (base : ∀ i, i < b i) (mono : ∀ i j, i ≤ j → b i ≤ b j) (n : Nat) :
    ∃ p, Full_l p ∧ FiniteMove_l p ∧ (∀ i, p i < b i) ∧ Agree_l n p f := by
  induction n with
  | zero => exact ⟨id,⟨fun _ _ h => h,fun y => ⟨y,rfl⟩⟩,⟨0,fun _ _ => rfl⟩,base,
      fun _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ n ih =>
    obtain ⟨t,full,finite,small,eq⟩ := ih
    obtain ⟨j,e⟩ := full.2 (f n)
    have nj : n ≤ j := Nat.le_of_not_lt fun l => Nat.ne_of_lt l (inj ((eq _ l).symm.trans e))
    refine ⟨_,full.exchange_l n j,finite.exchange_l n j,?_,?_⟩
    · intro i
      by_cases atN : i = n
      · subst i
        simpa only [exchange_l,ite_true,e] using (show t j < b n from e ▸ fits n)
      · by_cases atJ : i = j
        · subst i
          simpa only [exchange_l,atN,ite_false,ite_true] using Nat.lt_of_lt_of_le (small n) (mono n j nj)
        · simpa only [exchange_l,atN,atJ,ite_false] using small i
    · intro i l
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | s
      · simpa only [exchange_l,ite_true] using e
      · simpa only [exchange_l,show i ≠ n by omega,show i ≠ j by omega,ite_false] using eq i s

theoremₛ Converges_l.uniform_l (lim : Converges_l p f) (k : Nat) :
    ∃ m, ∀ n, m ≤ n → Agree_l k (p n) f := by
  induction k with
  | zero => exact ⟨0,fun _ _ _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ k ih =>
    obtain ⟨m,h⟩ := ih
    obtain ⟨b,t⟩ := lim k
    refine ⟨m+b,fun n l i s => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ s) with rfl | a
    · exact t _ (by omega)
    · exact h n (by omega) i a

theoremₛ Converges_l.injective_l (lim : Converges_l p f)
    (inj : ∀ n, Function.Injective (p n)) : Function.Injective f := by
  intro i j eq
  obtain ⟨k,a⟩ := lim i
  obtain ⟨l,b⟩ := lim j
  exact inj (k+l) ((a _ (by omega)).trans (eq.trans (b _ (by omega)).symm))

theoremₛ Converges_l.escape_iff_l (lim : Converges_l p f) (x : Nat) :
    (¬ ∃ i, f i = x) ↔ Escape_l p x := by
  constructor
  · intro no k
    obtain ⟨b,h⟩ := lim.uniform_l k
    exact ⟨b,fun n l i s eq => no ⟨i,(h n l i s).symm.trans eq⟩⟩
  · rintro esc ⟨i,rfl⟩
    obtain ⟨m,h⟩ := esc (i+1)
    obtain ⟨b,t⟩ := lim i
    exact h (m+b) (by omega) i (Nat.lt_succ_self i) (t _ (by omega))

theoremₛ Converges_l.surjective_iff_l (lim : Converges_l p f) :
    Function.Surjective f ↔ ∀ x, ∃ b, Often_l (fun n => ∃ i, i < b ∧ p n i = x) := by
  constructor
  · intro s x
    obtain ⟨i,rfl⟩ := s x
    obtain ⟨t,h⟩ := lim i
    exact ⟨i+1,fun n => ⟨n+t,by omega,i,Nat.lt_succ_self _,h _ (by omega)⟩⟩
  · intro each x
    obtain ⟨b,v⟩ := each x
    obtain ⟨t,h⟩ := lim.uniform_l b
    obtain ⟨n,l,i,a,e⟩ := v t
    exact ⟨i,(h n l i a).symm.trans e⟩

/-- 准入界下，满房有限搬迁在逐坐标收敛下的闭包恰好由所有注入组成。 -/
theoremₛ closure_l (base : ∀ i, i < b i) (mono : ∀ i j, i ≤ j → b i ≤ b j) (f : Plan) :
    (Function.Injective f ∧ ∀ i, f i < b i) ↔
      ∃ p, Converges_l p f ∧ ∀ n, Full_l (p n) ∧ FiniteMove_l (p n) ∧ ∀ i, p n i < b i := by
  constructor
  · rintro ⟨inj,bd⟩
    obtain ⟨g,h⟩ := Classical.axiomOfChoice (repair_l inj bd base mono)
    exact ⟨g,fun i => ⟨i+1,fun n l => (h n).2.2.2 i l⟩,
      fun n => ⟨(h n).1,(h n).2.1,(h n).2.2.1⟩⟩
  · rintro ⟨g,lim,h⟩
    refine ⟨lim.injective_l (fun n => (h n).1.1),fun i => ?_⟩
    obtain ⟨m,v⟩ := lim i
    exact v m (Nat.le_refl _) ▸ (h m).2.2 i

/-- 任何房间的空缺集合都能作为极限出现，只要求可用房间满足逐轮容量。
对应到罐子，每个有限搬迁都清空全部标准球。 -/
theoremₛ vacancies_l (S : Nat → Prop) :
    Urn.Capacity_l 10 S ↔
      ∃ (p : Nat → Plan) (f : Plan), Converges_l p f ∧
        (∀ n, Full_l (p n) ∧ FiniteMove_l (p n) ∧ Urn.Legal_l 10 (p n)) ∧
        ∀ x, S x ↔ Escape_l p x := by
  have cap := closure_l (b := fun i => 10*(i+1)) (fun _ => by omega) (fun _ _ _ => by omega)
  have eq {p f} (h : Converges_l p f) (x : Nat) : Urn.Left_l f x ↔ Escape_l p x := by
    exact Iff.trans ⟨fun v ⟨i,c⟩ => v i c,fun no i c => no ⟨i,c⟩⟩ (h.escape_iff_l x)
  rw [Urn.capacity_iff_l]
  constructor
  · rintro ⟨f,legal,rfl⟩
    obtain ⟨q,v,w⟩ := (cap f).mp legal
    exact ⟨q,f,v,fun n => ⟨(w n).1,(w n).2.1,(w n).1.1,(w n).2.2⟩,eq v⟩
  · rintro ⟨q,f,v,w,ans⟩
    exact ⟨f,(cap f).mpr ⟨q,v,fun n => ⟨(w n).1,(w n).2.1,(w n).2.2.2⟩⟩,
      funext fun x => propext ((eq v x).trans (ans x).symm)⟩

/-- 即便每位固定住客在极限中只向前搬一格，也可能在极限中空出 0 号房。 -/
theoremₛ shift_l :
    ∃ p : Nat → Plan, (∀ n, Full_l (p n) ∧ FiniteMove_l (p n) ∧ ∀ i, p n i ≤ i+1) ∧
      Converges_l p Nat.succ ∧ ∀ x, Escape_l p x ↔ x = 0 := by
  obtain ⟨q,v,h⟩ := (closure_l (b := fun i => i+2) (fun _ => by omega)
    (fun _ _ _ => by omega) Nat.succ).mp ⟨fun i j a => Nat.succ.inj a,fun _ => by omega⟩
  refine ⟨q,fun n => ⟨(h n).1,(h n).2.1,fun i => Nat.le_of_lt_succ ((h n).2.2 i)⟩,v,?_⟩
  intro x
  rw [← v.escape_iff_l x]
  cases x with
  | zero => exact iff_of_true (fun ⟨_,e⟩ => Nat.succ_ne_zero _ e) rfl
  | succ x => exact iff_of_false (fun no => no ⟨x,rfl⟩) (Nat.succ_ne_zero x)

end YesMetaZFC.SetTheory.Supertasks.Hotel

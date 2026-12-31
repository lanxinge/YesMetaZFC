import YesMetaZFC.Model.SetTheory.Supertasks.ArrivalCondensation
import YesMetaZFC.Model.SetTheory.Supertasks.PorousReorder

/-! # 配对词的读取时间和部分和

第 i 对的贡献分别为 U(i+1)-U(i) 及其相反数。
u(i) 和 v(i) 是两项在重排中的零起读出序号，时刻 t 指读完前 t 项。
全部量都在有理数上计算。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

abbrev Path := Nat → Rat

structure Clock where
  u : Plan
  v : Plan
  distinct : ∀ i j, (u i = u j ∨ u i = v j ∨ v i = u j ∨ v i = v j) → i = j

def step_l (U : Path) (i : Nat) := U (i+1) - U i

defₛ Near_l (e x : Rat) : Prop := x ≤ e ∧ -x ≤ e

defₛ Osc_l (Y : Path) (s t : Nat) (e : Rat) :=
  ∀ i j, s ≤ i → i ≤ j → j ≤ t → Near_l e (Y j - Y i)

defₛ Cauchy_l (Y : Path) :=
  ∀ e : Rat, 0 < e → ∃ s, ∀ i j, s ≤ i → i ≤ j → Near_l e (Y j-Y i)

defₛ Vanish_l (Y : Path) := ∀ e : Rat, 0 < e → ∃ s, ∀ i, s ≤ i → Near_l e (Y i)

def part_l (C : Clock) (U : Path) (t i : Nat) :=
  (if C.u i < t then step_l U i else 0) - (if C.v i < t then step_l U i else 0)

def value_l (C : Clock) (U : Path) (t n : Nat) := Arrival.total_l (part_l C U t) n
def segment_l (C : Clock) (U : Path) (a b : Nat) : Path :=
  fun t => value_l C U t b - value_l C U t a

defₛ Event_l (C : Clock) (t i : Nat) := C.u i = t ∨ C.v i = t
defₛ In_l (t s u : Nat) := s ≤ t ∧ t < u

defₛ Still_l (C : Clock) (a b s t : Nat) :=
  ∀ n, s ≤ n → n < t → ∀ i, a ≤ i → i < b → ¬ Event_l C n i

variable {e x y d : Rat} {C : Clock} {U : Path} {a b m s t i j : Nat}

theoremₛ Near_l.neg_l (h : Near_l e x) : Near_l e (-x) := by unfold Near_l at *; grind
theoremₛ Near_l.weaken_l (h : Near_l e x) (l : e ≤ d) : Near_l d x := by unfold Near_l at *; grind
theoremₛ Near_l.add_l (h : Near_l e x) (v : Near_l d y) : Near_l (e+d) (x+y) := by
  unfold Near_l at *
  grind
theoremₛ Near_l.sub_l (h : Near_l e x) (v : Near_l d y) : Near_l (e+d) (x-y) := by
  unfold Near_l at *
  grind
theoremₛ near_zero_l (h : 0 ≤ e) : Near_l e 0 := by unfold Near_l; grind

theoremₛ Osc_l.restrict_l (h : Osc_l U s t e) (l : s ≤ i) (v : j ≤ t) : Osc_l U i j e :=
  fun _ _ a b c => h _ _ (Nat.le_trans l a) b (Nat.le_trans c v)

theoremₛ Osc_l.weaken_l (h : Osc_l U s t e) (l : e ≤ d) : Osc_l U s t d :=
  fun _ _ a b c => (h _ _ a b c).weaken_l l

theoremₛ Event_l.unique_l (p : Event_l C t i) (q : Event_l C t j) : i = j := by
  apply C.distinct
  unfold Event_l at *
  omega

theoremₛ value_next_l (C : Clock) (U : Path) (t n : Nat) :
    value_l C U t (n+1) = value_l C U t n + part_l C U t n := rfl

theoremₛ plus_l (C : Clock) (U : Path) (a b m t : Nat) :
    segment_l C U a b t = segment_l C U a m t + segment_l C U m b t := by
  unfold segment_l
  grind

theoremₛ telescopes_l (l : a ≤ b) (f g : Path)
    (h : ∀ i, a ≤ i → i < b → step_l f i = step_l g i) :
    f b - f a = g b - g a := by
  induction l with
  | refl => grind
  | @step i u ih =>
    have v := ih (fun j p q => h j p (Nat.lt_succ_of_lt q))
    have d := h _ u (Nat.lt_succ_self _)
    unfold step_l at d
    grind

theoremₛ across_l (l : a ≤ b)
    (p : ∀ k, a ≤ k → k < b → part_l C U t k = part_l C U s k) :
    segment_l C U a b t = segment_l C U a b s := by
  apply telescopes_l l
  intro k u v
  rw [step_l,step_l,value_next_l,value_next_l,p k u v]
  grind

theoremₛ Still_l.constant_l (h : Still_l C a b s t) (l : a ≤ b) (p : s ≤ t) (U : Path) :
    segment_l C U a b t = segment_l C U a b s := by
  apply across_l l
  intro k r v
  have u : ¬ In_l (C.u k) s t := fun q => h _ q.1 q.2 _ r v (Or.inl rfl)
  have w : ¬ In_l (C.v k) s t := fun q => h _ q.1 q.2 _ r v (Or.inr rfl)
  unfold In_l at *
  simp only [part_l,show (C.u k < t) = (C.u k < s) by exact propext (by omega),
    show (C.v k < t) = (C.v k < s) by exact propext (by omega)]

end YesMetaZFC.SetTheory.Supertasks.Velleman

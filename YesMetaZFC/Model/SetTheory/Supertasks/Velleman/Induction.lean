import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Restriction

/-! # 对可用边界数归纳的有限主引理 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

/-- N 个有序不交的子段在 U 中的位移都超过 d。 -/
structure Many_l (U : Path) (d : Rat) (x y N : Nat) (L R : Plan) : Prop where
  fit : ∀ i, i < N → x ≤ L i ∧ L i < R i ∧ R i ≤ y
  apart : ∀ i j, i < j → j < N → R i ≤ L j
  jump : ∀ i, i < N → ¬ Near_l d (U (R i)-U (L i))

/-- 在尾部，只要原曲线跨越固定幅度，里面就能找到很多较小的跨越。
较小幅度统一选择，所需子段数随起点增大。 -/
defₛ Rough_l (U : Path) :=
  ∀ K, ∀ e : Rat, 0 < e → ∃ d : Rat, 0 < d ∧ ∃ N, ∀ x y, N ≤ x → x < y →
    ¬ Near_l e (U y-U x) → ∃ L R, Many_l U d x y (many_l x K) L R

/-- 当内部边界数至多为 k 时，整段总和振幅的一个充分小上界，
会限制同一时窗中每个前段的振幅。 -/
defₛ Controls_l (U : Path) (k : Nat) :=
  ∀ e : Rat, 0 < e → ∃ d : Rat, 0 < d ∧ ∃ N,
    ∀ (C : Clock) a b s t, N ≤ a → a ≤ b →
      Budget_l C a b s t k → Osc_l (segment_l C U a b) s t d →
        ∀ m, a ≤ m → m ≤ b → Osc_l (segment_l C U a m) s t e

variable {C : Clock} {U : Path} {a b s t i j x y m K : Nat} {d e : Rat}

theoremₛ Many_l.windows_l {L R : Plan} (h : Many_l U d x y (many_l x K) L R)
    (solo : Alone_l C x y s t) (left : m ≤ x) (right : y ≤ b) :
    Windows_l C m b s t K L R := by
  have count : many_l m K ≤ many_l x K := Nat.succ_le_succ
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ left))
  constructor
  · intro i v
    obtain ⟨l,p,u⟩ := h.fit i (Nat.lt_of_lt_of_le v count)
    exact ⟨Nat.le_trans left l,p,Nat.le_trans u right,solo.restrict_l l u⟩
  exact fun i j v z => h.apart i j v (Nat.lt_of_lt_of_le z count)

theoremₛ Still_l.restrict_l (h : Still_l C a b s t) (v : s ≤ i) (w : j ≤ t) :
    Still_l C a b i j :=
  fun _ u q => h _ (Nat.le_trans v u) (Nat.lt_of_lt_of_le q w)

theoremₛ Still_l.transfer_l (h : Still_l C a m i j) (l : a ≤ m)
    (v : Osc_l (segment_l C U a b) s t e) (u : s ≤ i) (w : j ≤ t) :
    Osc_l (segment_l C U m b) i j e := by
  intro x y p q r
  have c := v x y (by omega) q (by omega)
  have same := (h.restrict_l p r).constant_l l q U
  rw [plus_l _ _ a b m y,plus_l _ _ a b m x,same] at c
  unfold Near_l at *
  grind

theoremₛ control_zero_l (U : Path) : Controls_l U 0 := by
  intro e pe
  refine ⟨e/24,by grind,0,fun C a b s t _ _ lim h m l v => ?_⟩
  have z := restrict_l h (by grind) l v (by
    intro i j u q d busy
    have r := busy i (Nat.le_refl _) q
    have w := Nat.le_trans (width_mono_l C i (Nat.le_refl _) v) (lim i u (by omega))
    omega)
  exact z.weaken_l (by grind)

theoremₛ controls_step_l (rough : Rough_l U) (ih : Controls_l U K) :
    Controls_l U (K+1) := by
  intro e pe
  let h := e/24
  have ph : 0 < h := by unfold h; grind
  let f := scale_l h (K+K)
  obtain ⟨r,pr,N,abundant⟩ := rough K f (scale_pos_l ph _)
  obtain ⟨δ,pd,M,smaller⟩ := ih (r/2) (by grind)
  let d := if δ ≤ h then δ else h
  have pos : 0 < d := by unfold d; split <;> grind
  have small : d ≤ h := by unfold d; split <;> grind
  have less : d ≤ δ := by unfold d; split <;> grind
  refine ⟨d,pos,N+M,fun C a b s t late _ budget osc m l v => ?_⟩
  have tail i j (u : s ≤ i) (ord : i ≤ j) (w : j ≤ t)
      (busy : ∀ n, i ≤ n → n ≤ j → 0 < width_l C n a m) :
      Near_l h (segment_l C U m b j - segment_l C U m b i) := by
    have save := budget.save_l l v u w busy
    apply Classical.byContradiction
    intro bad
    have cap := Nat.add_le_add (save i (Nat.le_refl _) ord) (save j ord (Nat.le_refl _))
    obtain ⟨x,y,lo,mid,hi,solo,large⟩ := extract_l v ord ph bad cap
    obtain ⟨L,R,blocks⟩ := abundant x y (by omega) mid large
    have windows := blocks.windows_l solo lo hi
    obtain ⟨k,p,q,kb,p1,p2,p3,one,quiet⟩ := windows.free_l save a
    have sub := save.restrict_l (Nat.le_refl m) (Nat.le_refl b) p1 p3
    have narrow := quiet.transfer_l l (osc.weaken_l less) (by omega) (by omega)
    have all := smaller C m b p q (by omega) v sub narrow
    have cnt : k < many_l x K := Nat.lt_of_lt_of_le kb (Nat.succ_le_succ
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lo)))
    obtain ⟨c,d',g⟩ := blocks.fit k cnt
    have slow := no_sweep_l all (Nat.le_trans lo c) (Nat.le_trans g hi)
      (Nat.le_of_lt d') (Nat.le_of_lt p2) one
    exact blocks.jump k cnt (slow.weaken_l (by grind))
  have done := restrict_l (osc.weaken_l small) ph l v tail
  exact done.weaken_l (by unfold h; grind)

/-- 主引理，无穷尾段的选择只依赖于目标精度、原始曲线和边界上界。
对任意读取时钟和任意有限时窗同时有效。 -/
theoremₛ Rough_l.controls_l (h : Rough_l U) (K : Nat) : Controls_l U K := by
  induction K with
  | zero => exact control_zero_l U
  | succ k ih => exact controls_step_l h ih

end YesMetaZFC.SetTheory.Supertasks.Velleman

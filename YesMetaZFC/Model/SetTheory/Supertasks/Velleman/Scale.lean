import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Induction

/-! # 二分高度与每一步所在的振荡区间 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

def height_l := scale_l 1
defₛ Jump_l (d : Nat) (x y : Rat) := x+height_l d = y ∨ y+height_l d = x

theoremₛ pos_l (d : Nat) : 0 < height_l d := scale_pos_l (by decide) _
theoremₛ half_l (d : Nat) : height_l (d+1) = height_l d/2 := rfl

theoremₛ height_bound_l (d : Nat) : (↑(d+1) : Rat)*height_l d ≤ 1 := by
  induction d with
  | zero => change (1 : Rat)*1 ≤ 1; grind
  | succ d ih =>
    have h : height_l d ≤ 1 := scale_le_l (by decide) d
    rw [half_l,Rat.natCast_add]
    grind

theoremₛ small_height_l {ε : Rat} (p : 0 < ε) :
    ∃ d, height_l d < ε := by
  have pos : (0 : Int) < ε.num := by
    rw [Rat.lt_iff] at p
    simpa using p
  have e : ε*↑ε.den = ↑ε.num := by
    have h := Rat.num_divInt_den ε
    rw [Rat.divInt_eq_div] at h
    have z : ((ε.den : Int) : Rat) = ↑ε.den := Rat.intCast_natCast ε.den
    rw [z] at h
    exact (congrArg (fun x : Rat => x * (ε.den : Rat)) h.symm).trans (Rat.div_mul_cancel
      (by have z1 : (0 : Rat) < ε.den := Rat.natCast_pos.mpr ε.den_pos; grind))
  have g : (1 : Rat) ≤ ↑ε.num :=
    (Rat.intCast_le_intCast (a := 1) (b := ε.num)).mpr pos
  have hi := height_bound_l ε.den
  refine ⟨ε.den,?_⟩
  rw [Rat.natCast_add] at hi
  apply Classical.byContradiction
  intro h
  have l : ε ≤ height_l ε.den := by grind
  have q := Rat.mul_le_mul_of_nonneg_right l
    (Rat.le_of_lt (Rat.natCast_pos.mpr ε.den_pos))
  grind

theoremₛ Jump_l.large_l {d : Nat} {x y : Rat} (h : Jump_l d x y) :
    ¬ Near_l (height_l (d+1)) (y-x) := by
  have v := pos_l d
  rw [half_l]
  unfold Near_l Jump_l at *
  grind

theoremₛ Jump_l.middle_l {d : Nat} {x y : Rat} (h : Jump_l d x y) :
    Jump_l (d+1) x ((x+y)/2) ∧ Jump_l (d+1) ((x+y)/2) y := by
  unfold Jump_l at *
  rw [half_l]
  grind

theoremₛ many_mono_l {m n j k : Nat} (a : m ≤ n) (b : j ≤ k) :
    many_l m j ≤ many_l n k :=
  Nat.succ_le_succ (Nat.mul_le_mul (Nat.mul_le_mul_left _ a) (Nat.succ_le_succ b))

defₛ Tile_l (U : Path) (d i t : Nat) :=
  ∃ a b, a ≤ i ∧ i < b ∧ b ≤ t ∧
    (∀ x y, a ≤ x → x ≤ b → a ≤ y → y ≤ b → Near_l (height_l d) (U x-U y)) ∧
    ∃ L R, Many_l U (height_l (d+2)) a b (many_l a a) L R

defₛ Fine_l (U : Path) :=
  ∀ d, ∃ b, ∀ i, b ≤ i → ∃ t, Tile_l U d i t

variable {U : Path} {d i t x y N : Nat} {ε : Rat}

theoremₛ Tile_l.short_l (h : Tile_l U d i t) : Near_l (height_l d) (step_l U i) := by
  obtain ⟨a,b,l,r,_,span,_⟩ := h
  exact span (i+1) i (by omega) r l (Nat.le_of_lt r)

theoremₛ Fine_l.vanish_l (h : Fine_l U) : Vanish_l (step_l U) := by
  intro e pos
  obtain ⟨d,l⟩ := small_height_l pos
  obtain ⟨b,g⟩ := h d
  refine ⟨b,fun i p => ?_⟩
  obtain ⟨t,r⟩ := g i p
  exact r.short_l.weaken_l (Rat.le_of_lt l)

private theorem middle_l (h : ∀ i, N ≤ i → ∃ t, Tile_l U d i t)
    (l : N ≤ x) (v : x < y) (big : ¬ Near_l ε (U y-U x))
    (small : height_l d < ε/4) :
    ∃ i, x < i ∧ i < y ∧ ¬ Near_l (height_l d) (U i-U x) ∧
      ¬ Near_l (height_l d) (U y-U i) := by
  let P i := x ≤ i ∧ ¬ Near_l (height_l d) (U i-U x)
  have z := pos_l d
  have last : P y := ⟨Nat.le_of_lt v,fun u => big (u.weaken_l (by grind))⟩
  obtain ⟨i,g,⟨u,far⟩,first⟩ := Arrival.first_l last
  have high : x < i := Nat.lt_of_le_of_ne u (by
    rintro rfl
    unfold Near_l at far
    grind)
  have close : Near_l (height_l d) (U (i-1)-U x) :=
    Classical.byContradiction fun no => first (i-1) (by omega) ⟨by omega,no⟩
  obtain ⟨t,tile⟩ := h (i-1) (by omega)
  have one := tile.short_l
  rw [step_l,Nat.sub_add_cancel (by omega : 1 ≤ i)] at one
  have right : ¬ Near_l (height_l d) (U y-U i) := by
    unfold Near_l at *
    grind
  exact ⟨i,high,Nat.lt_of_le_of_ne g (fun e => right (by rw [e]; unfold Near_l; grind)),far,right⟩

theoremₛ Fine_l.rough_l (h : Fine_l U) : Rough_l U := by
  intro K e pos
  obtain ⟨d,small⟩ := small_height_l (show 0 < e/4 by grind)
  obtain ⟨b,u⟩ := h d
  refine ⟨height_l (d+2),pos_l _,b+K,fun x y late xy high => ?_⟩
  obtain ⟨i,xi,iy,farL,farR⟩ := middle_l u (by omega) xy high small
  obtain ⟨_,a,c,l,r,_,span,L,R,v⟩ := u i (by omega)
  have left : x ≤ a := Nat.le_of_not_gt fun lo =>
    farL (span i x l (by omega) (by omega) (by omega))
  have right : c ≤ y := Nat.le_of_not_gt fun hi =>
    farR (span y i (by omega) (by omega) l (by omega))
  have cnt : many_l x K ≤ many_l a a := many_mono_l left (by omega)
  refine ⟨L,R,?_,fun _ _ t q => v.apart _ _ t (Nat.lt_of_lt_of_le q cnt),
    fun _ l => v.jump _ (Nat.lt_of_lt_of_le l cnt)⟩
  intro j q
  obtain ⟨m,g,o⟩ := v.fit j (Nat.lt_of_lt_of_le q cnt)
  exact ⟨Nat.le_trans left m,g,Nat.le_trans o right⟩

end YesMetaZFC.SetTheory.Supertasks.Velleman

import YesMetaZFC.Model.SetTheory.Supertasks.PorousMatching

/-! # 把第 i 行的任务均匀铺在重排的自然数轴上

第 i 行使用 2·2^i·(2j+1) 的位置，每个任务占 w 个相邻的行内位置。
行距只依赖 i 与 w，和行号不断增大并不冲突。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Porosity
open Urn Masks Classical

def stride_l (i w : Nat) := 2*(2^i)*(2*w)
def seat_l (i w m h : Nat) := 2*Gamma.row_l i (w*(m+1)+h)

theoremₛ stride_pos_l (i : Nat) {w : Nat} (p : 0 < w) : 0 < stride_l i w :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos i)) (Nat.mul_pos (by decide) p)

theoremₛ seat_bounds_l (i m : Nat) {w h : Nat} (l : h < w) :
    stride_l i w*(m+1) ≤ seat_l i w m h ∧ seat_l i w m h < stride_l i w*(m+2) := by
  unfold stride_l seat_l Gamma.row_l
  rw [← Nat.mul_assoc 2 (2^i) (2*(w*(m+1)+h)+1),Nat.mul_assoc _ (2*w) (m+1),
    Nat.mul_assoc _ (2*w) (m+2)]
  constructor
  · apply Nat.mul_le_mul_left
    rw [Nat.mul_assoc]
    omega
  · apply Nat.mul_lt_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
    rw [Nat.mul_assoc,Nat.mul_succ w (m+1)]
    omega

theoremₛ seat_unique_l {i j m n h g : Nat} {w : Plan} (a : h < w i) (b : g < w j)
    (e : seat_l i (w i) m h = seat_l j (w j) n g) : i = j ∧ m = n ∧ h = g := by
  obtain ⟨rfl,d⟩ := Gamma.row_unique_l (Nat.mul_left_cancel (by decide : 0 < 2) e)
  have eq : m = n := by
    have u := seat_bounds_l i m a
    have v := seat_bounds_l i n b
    rcases Nat.lt_trichotomy m n with q|q|q
    · have k := Nat.mul_le_mul_left (stride_l i (w i)) (show m+2 ≤ n+1 by omega)
      exact (Nat.not_lt_of_ge (Nat.le_trans k (Nat.le_trans v.1 (Nat.le_of_eq e.symm))) u.2).elim
    · exact q
    · have k := Nat.mul_le_mul_left (stride_l i (w i)) (show n+2 ≤ m+1 by omega)
      exact (Nat.not_lt_of_ge (Nat.le_trans k (Nat.le_trans u.1 (Nat.le_of_eq e))) v.2).elim
  subst n
  exact ⟨rfl,rfl,Nat.add_left_cancel d⟩

defₛ Assignment_l (D : Nat → Mask) (w : Plan) : Mask :=
  fun z x => ∃ i m, D i m x ∧ z = seat_l i (w i) m (tally_l (D i m) x)

variable {R : Nat → Mask} {w : Plan} {v : Nat → Plan}

theoremₛ ThinRows_l.permute_l (sub : ThinRows_l R v)
    (cap : ∀ i n, Size_l (R i n) (w i)) :
    ∃ f, Hotel.Full_l f ∧ ∀ i m x, R i (v i m) x →
      f (seat_l i (w i) m (tally_l (R i (v i m)) x)) = x := by
  let D i m := R i (v i m)
  have small i m x (h : D i m x) : tally_l (D i m) x < w i :=
    Nat.lt_of_lt_of_le (tally_lt_l h (Nat.lt_succ_self _)) (cap _ _ _)
  let T := Assignment_l D w
  have fn : ∀ z x y, T z x → T z y → x = y := by
    rintro _ x y ⟨i,m,a,rfl⟩ ⟨j,n,b,e⟩
    obtain ⟨rfl,rfl,u⟩ := seat_unique_l (small _ _ _ a) (small _ _ _ b) e
    exact same_rank_l a b u
  have inj : ∀ x y z, T x z → T y z → x = y := by
    rintro _ _ z ⟨i,m,a,rfl⟩ ⟨j,n,b,rfl⟩
    obtain ⟨rfl,rfl⟩ := sub.disjoint i m j n z a b
    rfl
  have free : Often_l (FreeLeft_l T) := by
    intro b
    refine ⟨2*b+1,by omega,?_⟩
    rintro _ ⟨_,_,_,eq⟩
    unfold seat_l at eq
    omega
  have right : Often_l (FreeRight_l T) := by
    refine sub.room.mono_l ?_
    rintro z h _ ⟨i,m,a,_⟩
    exact h i m a
  obtain ⟨f,p,t⟩ := matching_l T fn inj free right
  exact ⟨f,p,fun i m x h => t _ _ ⟨i,m,h,rfl⟩⟩

defₛ NotThick_l (X : Bits) := ∃ d, ∀ a, ∃ n, a ≤ n ∧ n < a+d ∧ ¬ X n
defₛ Reorder_l (H : Family) :=
  ∃ f, Hotel.Full_l f ∧ ∀ X, H X → NotThick_l (X ∘ f)

theoremₛ Obstruction_l.reorder_l {H : Family} (h : Obstruction_l H) : Reorder_l H := by
  obtain ⟨A,g,no⟩ := h
  obtain ⟨w,cap⟩ := Classical.axiomOfChoice g
  obtain ⟨v,sub⟩ := thin_rows_l g
  obtain ⟨f,full,map⟩ := sub.permute_l (w := fun i => w i+1) (fun i n k =>
    Nat.le_succ_of_le ((cap i n).1 k))
  refine ⟨f,full,fun X p => ?_⟩
  obtain ⟨i,b,ban⟩ := no X p
  let d := stride_l i (w i+1)
  have pos : 0 < d := stride_pos_l _ (Nat.zero_lt_succ _)
  refine ⟨d*(b+2),fun a => ?_⟩
  let m := a/d+b
  have far : b ≤ v i m := Nat.le_trans (Nat.le_add_left _ _) (sub.late _ _)
  have miss : ∃ x, A i (v i m) x ∧ ¬ X x := Classical.byContradiction fun bad =>
    ban _ far (fun x u => Classical.byContradiction fun yes => bad ⟨x,u,yes⟩)
  obtain ⟨x,t,absent⟩ := miss
  have fit := Nat.lt_succ_of_le ((cap i (v i m)).1 x)
  obtain ⟨l,r⟩ := seat_bounds_l i m fit
  refine ⟨_,Nat.le_trans ?_ l,Nat.lt_of_lt_of_le r ?_,?_⟩
  · exact Nat.le_trans (Nat.le_of_lt (Nat.lt_mul_div_succ a pos))
      (Nat.mul_le_mul_left d (by unfold m; omega))
  · change d*(m+2) ≤ a+d*(b+2)
    rw [show m+2 = a/d+(b+2) by unfold m; omega,Nat.mul_add d (a/d)]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  · simpa only [Function.comp_apply,map i m x t] using absent

end YesMetaZFC.SetTheory.Supertasks.Porosity

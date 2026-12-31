import YesMetaZFC.Model.SetTheory.Supertasks.GammaPressure

/-! # 位置权限的可检验条件

允许集 E 在任意长的乘法区间上都能保持固定的正前缀密度，
恰好等价于某档正密度的二进块编号分段有界隙。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Gamma.Trace
open Urn Masks Classical

defₛ Sustained_l (E : Bits) :=
  ∃ p : Nat, ∀ L b : Nat, ∃ a, b < a ∧ ∀ n, a ≤ n → n ≤ L*a → ThickAt_l E p n

defₛ GoodBlock_l (E : Bits) (p j : Nat) :=
  2^j ≤ p*(tally_l E (2^(j+1)) - tally_l E (2^j))

defₛ PiecewiseSyndetic_l (A : Bits) :=
  ∃ d : Nat, ∀ L b : Nat, ∃ a, b ≤ a ∧ ∀ i, a ≤ i → i ≤ a+L →
    ∃ j, i ≤ j ∧ j < i+d ∧ A j

variable {E : Bits}

theoremₛ Rich_l.sustained_l (h : Rich_l E) : Sustained_l E := by
  obtain ⟨p,hi⟩ := h
  refine ⟨2*p,fun L b => ?_⟩
  obtain ⟨n,l,v⟩ := hi (4*(L+1)) ((b+4)*(L+1))
  let a := n/(L+1)
  let F i := ¬ ThickAt_l E p i
  have wide : b+4 ≤ a := (Nat.le_div_iff_mul_le (Nat.zero_lt_succ _)).mpr l
  have fit : L*a ≤ n := Nat.le_trans (Nat.mul_le_mul_right a (Nat.le_succ L))
    (Nat.mul_div_le _ _)
  have small : 4*tally_l F n ≤ a := by
    apply (Nat.le_div_iff_mul_le (Nat.zero_lt_succ _)).mpr
    rw [Nat.mul_right_comm]
    exact v
  refine ⟨a,by omega,fun m left right => ?_⟩
  have cut := thick_count_l E p m
  have low := tally_bound_l F (Nat.le_trans right fit)
  have sum : tally_l (ThickAt_l E p) m + tally_l F m = m := tally_compl_l _ _
  unfold ThickAt_l
  rw [Nat.mul_assoc]
  omega

theoremₛ Sustained_l.rich_l (h : Sustained_l E) : Rich_l E := by
  obtain ⟨p,v⟩ := h
  refine ⟨p,fun r b => ?_⟩
  obtain ⟨a,l,e⟩ := v (r+1) b
  have h0 := Nat.le_mul_of_pos_left a (Nat.zero_lt_succ r)
  have small : tally_l (fun i => ¬ ThickAt_l E p i) ((r+1)*a) ≤ a :=
    short_l (fun i u z no => no (e i u (Nat.le_of_lt z)))
  exact ⟨_,Nat.le_trans (Nat.le_of_lt l) h0,Nat.le_trans
    (Nat.mul_le_mul_left r small) (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩

theoremₛ sustained_iff_l (E : Bits) : Sustained_l E ↔ Changes_l E :=
  ⟨fun h => (changes_iff_l _).mpr h.rich_l,fun h => h.rich_l.sustained_l⟩

private theorem sum_blocks_l (E : Bits) {p i k : Nat} (l : i ≤ k)
    (empty : ∀ j, i ≤ j → j < k → ¬ GoodBlock_l E p j) :
    p*tally_l E (2^k) + 2^i ≤ p*tally_l E (2^i) + 2^k := by
  induction l with
  | refl => exact Nat.le_refl _
  | @step j u ih =>
    have prev := ih (fun a b t => empty a b (Nat.lt_succ_of_lt t))
    have nxt := empty j u (Nat.lt_succ_self _)
    unfold GoodBlock_l at nxt
    rw [Nat.mul_sub] at nxt
    rw [Nat.pow_succ]
    rw [Nat.pow_succ] at nxt
    omega

private theorem block_l {p d : Nat} (scale : 2*p ≤ 2^d) (i : Nat)
    (hi : ThickAt_l E p (2^(i+d))) :
    ∃ j, i ≤ j ∧ j < i+d ∧ GoodBlock_l E (2*p) j := by
  apply Classical.byContradiction
  intro no
  have v := sum_blocks_l E (p := 2*p) (Nat.le_add_right i d)
    (fun j l g t => no ⟨j,l,g,t⟩)
  have small := Nat.le_trans (Nat.mul_le_mul_left (2*p) (rank_le_l E (2^i)))
    (Nat.mul_le_mul_right (2^i) scale)
  rw [Nat.mul_comm (2^d),← Nat.pow_add] at small
  rw [Nat.mul_assoc 2 p] at v
  have z := Nat.two_pow_pos i
  unfold ThickAt_l at hi
  omega

theoremₛ Sustained_l.blocks_l (h : Sustained_l E) :
    ∃ p, PiecewiseSyndetic_l (GoodBlock_l E p) := by
  obtain ⟨p,hp⟩ := h
  let d := 2*p
  have big : 2*p ≤ 2^d := Nat.le_of_lt Nat.lt_two_pow_self
  refine ⟨2*p,d,fun L b => ?_⟩
  obtain ⟨n,y,good⟩ := hp (2^(L+d)*2) (2^b)
  have pos := Nat.ne_of_gt (Nat.lt_trans (Nat.two_pow_pos _) y)
  let a := n.log2+1
  have large : b ≤ a := Nat.le_succ_of_le ((Nat.le_log2 pos).mpr (Nat.le_of_lt y))
  have lower : n ≤ 2^a := Nat.le_of_lt Nat.lt_log2_self
  have upper : 2^a ≤ 2*n := by
    unfold a
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le pos)
  refine ⟨a,large,fun i v w => block_l big i (good _ ?_ ?_)⟩
  · exact Nat.le_trans lower (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [Nat.mul_assoc]
    have z := Nat.mul_le_mul_left (2^(L+d)) upper
    rw [← Nat.pow_add] at z
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) z

theoremₛ PiecewiseSyndetic_l.sustained_l {p : Nat} (h : PiecewiseSyndetic_l (GoodBlock_l E p)) :
    Sustained_l E := by
  obtain ⟨d,all⟩ := h
  refine ⟨2^(d+1)*p,fun L b => ?_⟩
  obtain ⟨a,v,g⟩ := all L b
  have le : b < 2^(a+d) := Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  refine ⟨_,le,fun n l s => ?_⟩
  have pos := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_le le l))
  have w := (Nat.le_log2 pos).mpr l
  have z : n.log2 ≤ L+a+d := by
    have t := Nat.le_trans (Nat.log2_self_le pos)
      (Nat.le_trans s (Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_two_pow_self (n := L)))))
    rw [← Nat.pow_add] at t
    exact Nat.le_of_not_lt (fun c => Nat.not_lt_of_ge t
      (Nat.pow_lt_pow_right (by decide) (by omega)))
  obtain ⟨j,low,up,dense⟩ := g (n.log2-d) (by omega) (by omega)
  have e := (Nat.le_log2 pos).mp (show j+1 ≤ n.log2 by omega)
  have bound : 2^j ≤ p*tally_l E n :=
    Nat.le_trans dense (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.sub_le _ _) (tally_bound_l _ e)))
  have high : n ≤ 2^(d+1)*2^j := by
    rw [← Nat.pow_add]
    exact Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
      (Nat.pow_le_pow_right (by decide) (by omega))
  unfold ThickAt_l
  rw [Nat.mul_assoc]
  exact Nat.le_trans high (Nat.mul_le_mul_left _ bound)

theoremₛ dyadic_iff_l (E : Bits) :
    Changes_l E ↔ ∃ p, PiecewiseSyndetic_l (GoodBlock_l E p) := by
  constructor
  · exact fun h => h.rich_l.sustained_l.blocks_l
  · rintro ⟨p,g⟩
    exact (sustained_iff_l _).mp g.sustained_l

end YesMetaZFC.SetTheory.Supertasks.Gamma.Trace

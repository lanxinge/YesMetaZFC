import Riemann
import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.Merge

/-! # 原序部分和的范围与重排所需的区间数

宽度上限经常降到 k+1 与始终至多 k+2 这两种条件，
对可达到的极限都给出同样的必要区间。
-/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman

namespace YesMetaZFC.VellemanReal

open Urn Arrival

variable {a : ℕ → ℝ} {P : Masks.Bits} {A B L : ℝ} {N k : ℕ} {b f : Plan}

def Band_l (a : ℕ → ℝ) (A B : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n, N ≤ n → A-ε ≤ sums_l a n ∧ sums_l a n ≤ B+ε

theorem Ordered_l.band_l (h : Ordered_l a L) : Band_l a L L := by
  intro ε p
  obtain ⟨N,s⟩ := (real_limit_l _ _).mp h ε p
  exact ⟨N,fun n l => by rw [sums_total_l]; exact ⟨(s _ l).1.le,(s _ l).2.le⟩⟩

noncomputable def lost_l (P : Masks.Bits) (n : ℕ) (A B : ℝ) :=
  (tally_l (Tip_l P) n : ℝ) * (B-A)

theorem finite_band_l (cover : ∀ i, i ≤ N → P i)
    (s : ∀ n, N ≤ n → A ≤ total_l a n ∧ total_l a n ≤ B) (n : ℕ) :
    (P n → total_l a n - lost_l P n A B ≤ mass_l a P n ∧
      mass_l a P n ≤ total_l a n + lost_l P n A B) ∧
    (¬ P n → B - lost_l P n A B ≤ mass_l a P n ∧
      mass_l a P n ≤ A + lost_l P n A B) := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => ?_,fun no => (no (cover 0 (Nat.zero_le _))).elim⟩
    simp [total_l,mass_l,lost_l,tally_l]
  | succ n ih =>
    have next : lost_l P (n+1) A B = lost_l P n A B + if Tip_l P n then B-A else 0 := by
      unfold lost_l
      rw [tally_l]
      by_cases g : Tip_l P n
      · simp only [g,ite_true,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      simp [g]
    rw [mass_next_l,next,total_l]
    by_cases prev : P n
    · obtain ⟨l,r⟩ := ih.1 prev
      rw [ite_eq_left prev]
      by_cases new : P (n+1)
      · rw [ite_eq_right (show ¬ Tip_l P n from fun u => u.2 new)]
        exact ⟨fun _ => ⟨by linarith,by linarith⟩,fun no => (no new).elim⟩
      rw [ite_eq_left (show Tip_l P n from ⟨prev,new⟩)]
      have late : N ≤ n+1 := le_of_not_gt fun v => new (cover _ v.le)
      obtain ⟨l1,r1⟩ := s _ late
      rw [total_l] at l1 r1
      exact ⟨fun y => (new y).elim,fun _ => ⟨by linarith,by linarith⟩⟩
    obtain ⟨l,r⟩ := ih.2 prev
    rw [ite_eq_right prev,ite_eq_right (show ¬ Tip_l P n from fun u => prev u.1)]
    have late : N ≤ n+1 := le_of_not_gt fun v => prev (cover _ (by omega))
    obtain ⟨l1,r1⟩ := s _ late
    rw [total_l] at l1 r1
    exact ⟨fun _ => ⟨by linarith,by linarith⟩,fun _ => ⟨by linarith,by linarith⟩⟩

theorem reading_band_l (πf : Function.Bijective f)
    (s : ∀ n, N ≤ n → A ≤ total_l a n ∧ total_l a n ≤ B)
    {t : ℕ} (cover : ∀ i, i ≤ N → Gone_l f t i) (h : Pieces_l (Gone_l f t) (k+1)) :
    A-k*(B-A) ≤ total_l (a ∘ f) t ∧ total_l (a ∘ f) t ≤ B+k*(B-A) := by
  obtain ⟨m,p⟩ := finite_bound_l f t
  have no : ¬ Gone_l f t m := fun ⟨i,l,v⟩ => (p i l).ne v
  have cap : A ≤ B := (s N le_rfl).1.trans (s N le_rfl).2
  have lim : lost_l (Gone_l f t) m A B ≤ (k+1 : ℝ)*(B-A) := by
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr cap)
    exact_mod_cast h m
  obtain ⟨l,r⟩ := (finite_band_l cover s m).2 no
  rw [prefix_sum_l _ πf.1 p]
  constructor <;> linarith

private theorem pass_l {x y : ℝ} (k : ℕ)
    (h : ∀ δ : ℝ, 0 < δ → x ≤ y+(2*k+2)*δ) : x ≤ y := by
  by_contra! bad
  let d := (x-y)/(2*k+2)/2
  have den : (0 : ℝ) < 2*k+2 := by positivity
  have p : 0 < d := half_pos (div_pos (sub_pos.mpr bad) den)
  have e : (2*k+2 : ℝ)*d = (x-y)/2 := by
    unfold d
    rw [← mul_div_assoc,mul_div_cancel₀ _ den.ne']
  linarith [h _ p]

theorem often_band_l (band : Band_l a A B) (πf : Function.Bijective f)
    (often : Often_l f (k+1)) (lim : Ordered_l (a ∘ f) L) :
    A-k*(B-A) ≤ L ∧ L ≤ B+k*(B-A) := by
  have facts (δ : ℝ) (p : 0 < δ) :
      A-k*(B-A) ≤ L+(2*k+2)*δ ∧ L ≤ B+k*(B-A)+(2*k+2)*δ := by
    obtain ⟨n,w⟩ := band δ p
    obtain ⟨s,covered⟩ := bounds_l πf n
    obtain ⟨m,final⟩ := (real_limit_l _ _).mp lim δ p
    obtain ⟨t,j,h⟩ := often (s+m)
    have raw i (l : n ≤ i) : A-δ ≤ total_l a i ∧ total_l a i ≤ B+δ := by
      simpa only [sums_total_l] using w i l
    obtain ⟨x,y⟩ := reading_band_l πf raw (covered _ (by omega : s ≤ t)) h
    obtain ⟨l,u⟩ := final t (by omega)
    constructor <;> linarith
  exact ⟨pass_l k (fun d p => (facts d p).1),pass_l k (fun d p => (facts d p).2)⟩

theorem sharp_bound_l (band : Band_l a A B)
    (ok : L ∈ AllowedSums_l (fun _ => k+2) a) :
    A-k*(B-A) ≤ L ∧ L ≤ B+k*(B-A) := by
  obtain ⟨f,πf,h,g⟩ := ok
  exact often_band_l band πf (often_drop_l πf h) g

theorem positive_needed_l (has : (AllowedSums_l b a).Nonempty) : ∀ n, 1 ≤ b (n+1) := by
  obtain ⟨_,_,_,h,_⟩ := has
  exact h.pos_l

theorem collapse_on_return_l (room : ∀ n, 1 ≤ b (n+1)) (no : ¬ Escapes_l b)
    (lim : Ordered_l a L) : AllowedSums_l b a = {L} := by
  apply Set.ext
  intro T
  constructor
  · rintro ⟨f,πf,h,w⟩
    obtain ⟨k,v⟩ := h.often_l no
    obtain ⟨l,r⟩ := often_band_l lim.band_l πf v w
    exact Set.mem_singleton_iff.mpr (by linarith)
  intro q
  rw [Set.mem_singleton_iff] at q
  subst T
  exact ⟨id,Function.bijective_id,Within_l.identity_l room,lim⟩

theorem conditional_iff_l (lim : Ordered_l a L) (cond : ¬ Summable a) :
    AllowedSums_l b a = Set.univ ↔ (∀ n, 1 ≤ b (n+1)) ∧ Escapes_l b := by
  constructor
  · intro all
    have pos := positive_needed_l (show (AllowedSums_l b a).Nonempty by
      rw [all]; exact Set.univ_nonempty)
    refine ⟨pos,fun k => ?_⟩
    by_contra no
    have eq := collapse_on_return_l pos (fun h => no (h k)) lim
    have mem : L+1 ∈ AllowedSums_l b a := by rw [all]; trivial
    rw [eq,Set.mem_singleton_iff] at mem
    linarith
  rintro ⟨p,s⟩
  rw [full_range_l p s]
  exact Set.eq_univ_of_forall (riemann_l lim cond)

/-- 任一步若没有足够容纳一个非空区间的空间，则根本没有合法置换。 -/
theorem zero_forbids_l (no : ¬ ∀ n, 1 ≤ b (n+1)) : AllowedSums_l b a = ∅ :=
  Set.not_nonempty_iff_eq_empty.mp (fun w => no (positive_needed_l w))

/-- 任意有界部分和，只要预算有无穷多次回到同一有限上界，
则整个和集受同一个有限区间限制。 -/
theorem return_bound_l (band : Band_l a A B) (no : ¬ Escapes_l b) :
    ∃ k : ℕ, AllowedSums_l b a ⊆ Set.Icc (A-k*(B-A)) (B+k*(B-A)) := by
  unfold Escapes_l at no
  push Not at no
  obtain ⟨k,small⟩ := no
  refine ⟨k,?_⟩
  rintro L ⟨f,p,h,r⟩
  apply often_band_l band p (k := k) _ r
  intro s
  obtain ⟨t,u,v⟩ := small s
  exact ⟨t,u,(h t).weaken_l (by omega)⟩

theorem divergent_band_iff_l (band : Band_l a A B)
    (bad : ¬ Converges_l a) (has : (FreeSums_l a).Nonempty) :
    AllowedSums_l b a = Set.univ ↔ (∀ n, 1 ≤ b (n+1)) ∧ Escapes_l b := by
  refine ⟨fun all => ⟨positive_needed_l (a := a) (by rw [all]; exact Set.univ_nonempty),?_⟩,
    fun h => growing_real_l bad has h.1 h.2⟩
  by_contra no
  obtain ⟨k,u⟩ := return_bound_l band no
  have w : B+k*(B-A)+1 ∈ AllowedSums_l b a := by rw [all]; trivial
  have z := (u w).2
  linarith

end YesMetaZFC.VellemanReal

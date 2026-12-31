import YesMetaZFC.Model.SetTheory.Supertasks.Velleman.SparseTests

/-! # 任意无界的段数亏损都可配上同一个自由排列 -/
namespace YesMetaZFC.SetTheory.Supertasks.Velleman
open Urn Masks Classical

/-- 有有限常数 d，使得及时取足一个长度为 d+1 的前缀后，
即使余下的每次都新增一段也不超额。 -/
defₛ BoundedLoss_l (b : Plan) := ∃ d, ∀ t, t ≤ b t + d

/-- 第 n 批从位置 g n 开始，先一项正值，再连续 T n 项等量的负值。
同一个 T n 也是观察受限排列的时刻。 -/
structure Batch_l (b g T : Plan) : Prop where
  start : g 0 = 0
  next : ∀ n, g (n+1) = g n + 1 + T n
  high : ∀ n, g n < T n
  loss : ∀ n, b (T n) + g n + (n+1)*(g n + n + 3) ≤ T n

defₛ Head_l (g : Plan) (i : Nat) := ∃ k, g k = i

variable {b g T σ f v : Plan} {m n i j : Nat}

theoremₛ batch_l (h : ¬ BoundedLoss_l b) : ∃ g T, Batch_l b g T := by
  have pick n m : ∃ t, m < t ∧ b t + m + (n+1)*(m+n+3) ≤ t := by
    apply Classical.byContradiction
    intro no
    exact h ⟨m+(n+1)*(m+n+3),fun t => Nat.le_of_not_gt fun l =>
      no ⟨t,by omega,by omega⟩⟩
  obtain ⟨t,ok⟩ := Classical.axiomOfChoice fun n => Classical.axiomOfChoice (pick n)
  let g : Plan := Nat.rec 0 fun n m => m + 1 + t n m
  exact ⟨g,fun n => t n (g n),rfl,fun _ => rfl,fun n => (ok n _).1,fun n => (ok n _).2⟩

theoremₛ Batch_l.starts_l (u : Batch_l b g T) : Starts_l g :=
  ⟨u.start,fun i => by rw [u.next]; omega⟩

theoremₛ Batch_l.pos_l (u : Batch_l b g T) (i : Nat) : 0 < T i :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (u.high i)

theoremₛ Batch_l.mono_l (u : Batch_l b g T) (l : i ≤ j) : T i ≤ T j := by
  induction l with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    have a := u.high (k+1)
    rw [u.next k] at a
    exact Nat.le_trans ih (show T k ≤ T (k+1) by omega)

theoremₛ Batch_l.placement_l (u : Batch_l b g T) :
    ∃ σ, Hotel.Full_l σ ∧ ∀ i, ¬ Head_l g i → σ i = major_l T i := by
  let R i j := ¬ Head_l g i ∧ major_l T i = j
  have strict : Strict_l (major_l T) := by
    intro i j l
    have v := major_mono_l T l
    rw [major_l] at v
    omega
  have left : ∀ n, ∃ i, n ≤ i ∧ Porosity.FreeLeft_l R i :=
    fun n => ⟨g n,u.starts_l.high_l n,fun _ e => e.1 ⟨n,rfl⟩⟩
  have right : ∀ n, ∃ i, n ≤ i ∧ Porosity.FreeRight_l R i := by
    intro n
    refine ⟨major_l T n+1,Nat.le_succ_of_le (strict.high_l _),fun j h => ?_⟩
    have e := h.2
    rcases Nat.lt_or_ge n j with l|l
    · have v := major_mono_l T l
      rw [major_l] at v
      have a := u.pos_l n
      omega
    have v := major_mono_l T l
    omega
  obtain ⟨σ,p,w⟩ := Porosity.matching_l R
    (fun _ _ _ e a => e.2.symm.trans a.2)
    (fun _ _ _ e a => strict.injective_l (e.2.trans a.2.symm)) left right
  exact ⟨σ,p,fun i no => w _ _ ⟨no,rfl⟩⟩

theoremₛ Batch_l.spacing_l (u : Batch_l b g T) (place : ∀ i, ¬ Head_l g i → σ i = major_l T i)
    (a : g n ≤ i) (e : ¬ Head_l g i) (d : ¬ Head_l g j) (l : σ i < σ j) :
    σ i+T n ≤ σ j := by
  rw [place _ e,place _ d] at l ⊢
  have ij : i < j := Nat.lt_of_not_ge fun v => Nat.not_le_of_gt l (major_mono_l T v)
  have v := major_mono_l T ij
  rw [major_l] at v
  have k := u.mono_l (Nat.le_trans (u.starts_l.high_l n) a)
  omega

defₛ Main_l (g v : Plan) (n i : Nat) := g n ≤ v i ∧ Head_l g (v i)
defₛ Rare_l (g v : Plan) (n i : Nat) := g n ≤ v i ∧ ¬ Head_l g (v i)
defₛ Early_l (g v : Plan) (n i : Nat) := v i < g n

theoremₛ Batch_l.count_l (u : Batch_l b g T) (place : ∀ i, ¬ Head_l g i → σ i = major_l T i)
    (p : Function.Injective f) (room : Within_l b f) (eq : ∀ i, σ (v i) = f i) (n : Nat) :
    tally_l (Early_l g v n) (T n) ≤ g n ∧
      (n+1)*(g n+n+3) ≤ tally_l (Main_l g v n) (T n) := by
  have early : tally_l (Early_l g v n) (T n) ≤ g n := by
    apply inject_count_l v (fun i _ e => e)
    intro i j _ _ _ _ w
    exact p ((eq _).symm.trans ((congrArg σ w).trans (eq _)))
  have rare : tally_l (Rare_l g v n) (T n) ≤ b (T n) := by
    apply sparse_count_l p (room _)
    rintro i j _ _ ⟨a,d⟩ ⟨_,e⟩ l
    rw [← eq,← eq] at l ⊢
    exact u.spacing_l place a d e l
  let Z i := ¬ Main_l g v n i
  have split : ∀ i, Z i → Early_l g v n i ∨ Rare_l g v n i := by
    intro i no
    rcases Nat.lt_or_ge (v i) (g n) with h|h
    · exact Or.inl h
    exact Or.inr ⟨h,fun a => no ⟨h,a⟩⟩
  have sum := tally_cover_l split (T n)
  have all : tally_l (Main_l g v n) (T n) + tally_l Z (T n) = T n :=
    tally_compl_l _ _
  have l := u.loss n
  exact ⟨early,by omega⟩

end YesMetaZFC.SetTheory.Supertasks.Velleman

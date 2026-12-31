import YesMetaZFC.Model.SetTheory.Supertasks.ArrivalClassification

/-! # 所有允许长期预留的集合共有一个最大的前缀计数

定义 A(m)=min(m, inf_n max(b(n)-n,m-n))。它在每步至多增长一，
故本身就是某集合的计数。判定所需的余量只要取未来的下包络。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Arrival
open Urn Masks Classical

structure Best_l (b A : Plan) : Prop where
  bound : ∀ m, A m ≤ m
  le : ∀ m n, A m ≤ max (spare_l b n) (m-n)
  greatest : ∀ m t, t ≤ m → (∀ n, t ≤ max (spare_l b n) (m-n)) → t ≤ A m

structure Floor_l (b g : Plan) : Prop where
  lower : ∀ n i, n ≤ i → g n ≤ spare_l b i
  hit : ∀ n, ∃ i, n ≤ i ∧ g n = spare_l b i

defₛ Jumps_l (A : Plan) : Bits := fun m => A m < A (m+1)

variable {b A g : Plan} {D : Bits} {m n : Nat}

theoremₛ floor_l (b : Plan) : ∃ g, Floor_l b g := by
  have pick n : ∃ u, (∀ m, n ≤ m → u ≤ spare_l b m) ∧ ∃ i, n ≤ i ∧ u = spare_l b i := by
    let P y := ∃ i, n ≤ i ∧ y = spare_l b i
    obtain ⟨m,_,a,t⟩ := first_l (P := P) (n := spare_l b n) ⟨n,Nat.le_refl _,rfl⟩
    exact ⟨m,fun i l => Nat.le_of_not_gt fun e => t _ e ⟨i,l,rfl⟩,a⟩
  obtain ⟨g,h⟩ := Classical.axiomOfChoice pick
  exact ⟨g,fun n => (h n).1,fun n => (h n).2⟩

theoremₛ best_l (b : Plan) : ∃ A, Best_l b A := by
  let P m t := t = m ∨ ∃ n, t = max (spare_l b n) (m-n)
  have pick m : ∃ t, t ≤ m ∧ P m t ∧ ∀ j, j < t → ¬ P m j :=
    first_l (P := P m) (n := m) (Or.inl rfl)
  obtain ⟨A,s⟩ := Classical.axiomOfChoice pick
  refine ⟨A,fun m => (s m).1,?_,?_⟩
  · exact fun m n => Nat.le_of_not_gt fun l => (s m).2.2 _ l (Or.inr ⟨n,rfl⟩)
  · intro m t l u
    rcases (s m).2.1 with h|⟨n,h⟩
    · rwa [h]
    · rw [h]; exact u _

theoremₛ Best_l.step_l (h : Best_l b A) (m : Nat) :
    A m ≤ A (m+1) ∧ A (m+1) ≤ A m+1 := by
  have v := h.bound (m+1)
  constructor
  · apply h.greatest _ _ (Nat.le_succ_of_le (h.bound _))
    intro n
    have := h.le m n
    omega
  · have l : A (m+1)-1 ≤ A m := by
      apply h.greatest _ _ (by omega)
      intro n
      have := h.le (m+1) n
      omega
    omega

theoremₛ Best_l.count_l (h : Best_l b A) (m : Nat) :
    tally_l (Jumps_l A) m = A m := by
  induction m with
  | zero => have := h.bound 0; rw [tally_l]; omega
  | succ m ih =>
    rw [tally_l,ih]
    have := h.step_l m
    unfold Jumps_l
    split <;> omega

theoremₛ tally_gap_l (D : Bits) (m n : Nat) : tally_l D m ≤ tally_l D n+(m-n) := by
  rcases Nat.le_total m n with h|h
  · exact Nat.le_trans (tally_bound_l _ h) (Nat.le_add_right _ _)
  induction h with
  | refl => exact Nat.le_add_right _ _
  | @step k l ih =>
    change n ≤ k at l
    have e := tally_l.eq_2 D k
    change tally_l D (k+1) ≤ tally_l D n+(k+1-n)
    rw [e]
    split <;> omega

theoremₛ Best_l.reserve_iff_l (e : Best_l b A) (front : Front_l b) (D : Bits) :
    Reserve_l b D ↔ ∀ m, tally_l D m ≤ A m := by
  constructor
  · intro h m
    apply e.greatest _ _ (by have := tally_compl_l D m; omega)
    intro n
    have c := h n
    have t := tally_gap_l D m (b n)
    unfold spare_l
    omega
  · intro bound n
    have w := front.1 n
    have l := e.le (b n) n
    have v := bound (b n)
    unfold spare_l at l
    omega

theoremₛ Best_l.reserve_l (e : Best_l b A) (front : Front_l b) :
    Reserve_l b (Jumps_l A) :=
  (e.reserve_iff_l front _).mpr (fun m => Nat.le_of_eq (e.count_l m))

theoremₛ Best_l.bounds_l (h : Best_l b A) (e : Floor_l b g) (m : Nat) :
    min (m/2) (g (m/2)) ≤ A m ∧ A m ≤ min m (g m) := by
  constructor
  · apply h.greatest _ _ (by omega)
    intro n
    by_cases p : m/2 ≤ n
    · have := e.lower _ _ p
      omega
    omega
  · obtain ⟨n,l,s⟩ := e.hit m
    have u := h.le m n
    have := h.bound m
    omega

theoremₛ Floor_l.monotone_l (e : Floor_l b g) (l : m ≤ n) : g m ≤ g n := by
  obtain ⟨i,t,v⟩ := e.hit n
  exact Nat.le_trans (e.lower _ _ (Nat.le_trans l t)) (Nat.le_of_eq v.symm)

theoremₛ Floor_l.reserve_iff_l (e : Floor_l b g) (front : Front_l b) (D : Bits) :
    Reserve_l b D ↔ Reserve_l (fun n => n+g n) D := by
  constructor
  · intro h n
    obtain ⟨i,t,v⟩ := e.hit n
    have u := front.1 i
    unfold spare_l at v
    have l := tally_bound_l D (show n+g n ≤ b i by omega)
    have c := h i
    change n+tally_l D (n+g n) ≤ n+g n
    omega
  intro h n
  have v := e.lower n n (Nat.le_refl _)
  unfold spare_l at v
  have u := front.1 n
  have l := tally_gap_l D (b n) (n+g n)
  have c : n+tally_l D (n+g n) ≤ n+g n := h n
  omega

theoremₛ Floor_l.front_l (e : Floor_l b g) : Front_l (fun n => n+g n) :=
  ⟨fun _ => Nat.le_add_right _ _, fun _ _ l => Nat.add_le_add l (e.monotone_l l)⟩

open Lean.Grind
universe u
variable {M : Type u} [IntModule M] [LE M] [LT M] [Std.LawfulOrderLT M]
  [Std.IsLinearOrder M] [OrderedAdd M] {a : Nat → M} {L T : M}

omit [Std.LawfulOrderLT M] [Std.IsLinearOrder M] [OrderedAdd M] in
theoremₛ Floor_l.available_iff_l (e : Floor_l b g) (h : Front_l b) (a : Nat → M) :
    Available_l b a ↔ Available_l (fun n => n+g n) a := by
  unfold Available_l
  exact exists_congr fun _ => and_congr_left' (e.reserve_iff_l h _)

/-- 暂时放宽的到达上界不会增大可达的收敛和集合。 -/
theoremₛ Floor_l.attains_iff_l (e : Floor_l b g) (h : Front_l b)
    (shrink : Shrink_l M) (arch : Arch_l M) (orig : Limit_l (total_l a) L) (T : M) :
    Attains_l b a T ↔ Attains_l (fun n => n+g n) a T := by
  rw [classification_l h shrink arch orig,classification_l e.front_l shrink arch orig,
    e.available_iff_l h a,e.available_iff_l h (fun i => -a i)]

end YesMetaZFC.SetTheory.Supertasks.Arrival

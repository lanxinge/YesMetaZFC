import YesMetaZFC.Model.SetTheory.Supertasks.UrnDeadline
import YesMetaZFC.Logic.Arithmetic.NatPairing

/-! # 逐球期限表的覆盖数

把无限枝上的等待时间与每个球必须离开的最晚步数互相换算。
全树需要的表数由通常的支配数给出。 -/
namespace YesMetaZFC.SetTheory.Supertasks.Urn
open YesMetaZFC.Logic.Arithmetic.NatPairing
universe u

defₛ Meets_l (r b : Plan) : Prop := ∀ x, ∃ j, j < b x ∧ r j = x

defₛ Covers_l {I : Type u} (T : Tree) (B : I → Plan) : Prop :=
  ∀ r, Allowed_l T r → (∀ x, ¬ Left_l r x) → ∃ i, Meets_l r (B i)

defₛ Dom_l {I : Type u} (T : Tree) (G : I → Plan) : Prop :=
  ∀ p, Branch_l T p → ∃ i, ∀ n, p n ≤ G i n

defₛ Eventual_l {I : Type u} (T : Tree) (G : I → Plan) : Prop :=
  ∀ p, Branch_l T p → ∃ i k, ∀ n, k ≤ n → p n ≤ G i n

def clock_l (g : Plan) (x : Nat) : Nat := times_l g x + 1

def envelope_l (b : Plan) : Nat → Nat
  | 0 => b 0
  | n+1 => max (envelope_l b n) (b (n+1))

def horizon_bound_l (b : Plan) : Nat → Nat
  | 0 => 0
  | n+1 => envelope_l b (horizon_bound_l b n + 1)

def wait_bound_l (b : Plan) (n : Nat) : Nat := horizon_bound_l b (n+1)

theoremₛ envelope_ge_l (b : Plan) {i j} (l : i ≤ j) : b i ≤ envelope_l b j := by
  induction j with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero l
    exact Nat.le_refl _
  | succ j ih =>
    rw [envelope_l]
    rcases Nat.eq_or_lt_of_le l with rfl | a
    · exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (Nat.le_of_lt_succ a)) (Nat.le_max_left _ _)

theoremₛ times_le_l (p : Plan) (n : Nat) : n ≤ times_l p n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [times_l]; omega

theoremₛ times_mono_l {p g : Plan} (d : ∀ i, p i ≤ g i) (n : Nat) :
    times_l p n ≤ times_l g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have l := d n
    rw [times_l,times_l]
    omega

theoremₛ clock_suffices_l {p g : Plan} (d : ∀ i, p i ≤ g i) :
    Meets_l (take_l (signals_l p)) (clock_l g) := by
  intro x
  have hi : times_l p x < clock_l g x := Nat.lt_succ_of_le (times_mono_l d x)
  have jumped := changed_l (c := signals_l p) ⟨x,rfl⟩ hi
  have held := times_le_l p x
  exact (hold_gone_l _ _ _).mpr ⟨by omega,by omega⟩

variable {p b : Plan}

theoremₛ Meets_l.next_l (fit : Meets_l (take_l (signals_l p)) b) (i : Nat) :
    times_l p (i+1) < b (times_l p i+1) := by
  let t := times_l p i
  let c := signals_l p
  have present : hold_l c (t+1) = t+1 := by
    rw [hold_l,ite_eq_left (show c t from ⟨i,rfl⟩)]
  obtain ⟨j,l,e⟩ := fit (t+1)
  have early : t < j := by
    apply Nat.le_of_not_lt
    intro s
    exact ((hold_gone_l c _ _).mp ⟨j,s,e⟩).2 present.symm
  have event : signals_l p j := by
    apply (switch_recovers_l _ _).mpr
    rw [e]
    exact early
  obtain ⟨m,rfl⟩ := event
  have step : i < m := by
    rcases Nat.lt_trichotomy i m with a | rfl | a
    · exact a
    · exact (Nat.lt_irrefl _ early).elim
    · exact (Nat.lt_asymm early (times_strict_l p a)).elim
  rcases Nat.eq_or_lt_of_le step with a | a
  · subst m
    exact l
  · exact Nat.lt_trans (times_strict_l p a) l

theoremₛ Meets_l.forces_bound_l (fit : Meets_l (take_l (signals_l p)) b) :
    ∀ i, p i ≤ wait_bound_l b i := by
  have lim n : times_l p n ≤ horizon_bound_l b n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      rw [horizon_bound_l]
      exact Nat.le_trans (Nat.le_of_lt (fit.next_l n)) (envelope_ge_l b (Nat.succ_le_succ ih))
  intro i
  apply Nat.le_trans _ (lim (i+1))
  rw [times_l]
  omega

variable {I : Type u} {T : Tree} {B G : I → Plan}

theoremₛ Covers_l.dom_l (h : Covers_l T B) : Dom_l T (fun i => wait_bound_l (B i)) := by
  intro p path
  obtain ⟨a,b⟩ := signal_clear_l path
  obtain ⟨i,l⟩ := h _ a b
  exact ⟨i,l.forces_bound_l⟩

theoremₛ Dom_l.covers_l (h : Dom_l T G) : Covers_l T (fun i => clock_l (G i)) := by
  intro r ok empty
  obtain ⟨p,path,rfl⟩ := clear_codes_l ok empty
  obtain ⟨i,d⟩ := h p path
  exact ⟨i,clock_suffices_l d⟩

/-- 同一个任意指标类型 I，不增加表的数目。 -/
theoremₛ cover_iff_dom_l (T : Tree) (I : Type u) :
    (∃ B : I → Plan, Covers_l T B) ↔ ∃ G : I → Plan, Dom_l T G :=
  ⟨fun ⟨_,h⟩ => ⟨_,h.dom_l⟩,fun ⟨_,h⟩ => ⟨_,h.covers_l⟩⟩

theoremₛ no_countable_l (B : Nat → Plan) : ¬ Covers_l (fun _ => True) B := by
  intro h
  let p i := wait_bound_l (B i) i+1
  obtain ⟨j,t⟩ := h.dom_l p (fun _ => trivial)
  exact Nat.not_succ_le_self _ (t j)

theoremₛ Eventual_l.countable_factor_l (h : Eventual_l T G) :
    Dom_l T (fun t : I × Nat => fun n => max (G t.1 n) t.2) := by
  intro p path
  obtain ⟨i,k,l⟩ := h p path
  refine ⟨(i,envelope_l p k),fun n => ?_⟩
  by_cases a : k ≤ n
  · exact Nat.le_trans (l n a) (Nat.le_max_left _ _)
  · exact Nat.le_trans (envelope_ge_l p (by omega : n ≤ k)) (Nat.le_max_right _ _)

theoremₛ Covers_l.eventual_l (h : Covers_l T B) : Eventual_l T (fun i => wait_bound_l (B i)) := by
  intro p t
  obtain ⟨i,v⟩ := h.dom_l p t
  exact ⟨i,0,fun n _ => v n⟩

/-- 任意可吸收一个可数因子的指标集，按最终支配和按期限覆盖完全等价。 -/
theoremₛ cover_iff_eventual_l (T : Tree) {I : Type u} (q : I → I × Nat)
    (onto : Function.Surjective q) :
    (∃ B : I → Plan, Covers_l T B) ↔ ∃ G : I → Plan, Eventual_l T G := by
  constructor
  · exact fun ⟨_,h⟩ => ⟨_,h.eventual_l⟩
  · rintro ⟨G,h⟩
    let L (t : I × Nat) (n : Nat) := max (G t.1 n) t.2
    refine (cover_iff_dom_l T I).mpr ⟨fun i => L (q i),?_⟩
    intro p path
    obtain ⟨t,lim⟩ := h.countable_factor_l p path
    obtain ⟨i,rfl⟩ := onto t
    exact ⟨i,lim⟩

theoremₛ countable_cover_iff_l (T : Tree) :
    (∃ B : Nat → Plan, Covers_l T B) ↔
      ∃ g : Plan, ∀ p, Branch_l T p → ∃ k, ∀ n, k ≤ n → p n ≤ g n := by
  have onto : Function.Surjective unpair_l := fun ⟨i,j⟩ => ⟨pair_l i j,unpair_pair_l _ _⟩
  rw [cover_iff_eventual_l T unpair_l onto]
  constructor
  · rintro ⟨G,h⟩
    refine ⟨fun n => envelope_l (fun i => G i n) n,fun p branch => ?_⟩
    obtain ⟨i,k,l⟩ := h p branch
    exact ⟨i+k,fun n a => Nat.le_trans (l n (by omega))
      (envelope_ge_l (fun j => G j n) (by omega : i ≤ n))⟩
  · rintro ⟨g,v⟩
    exact ⟨fun _ => g,fun p h => ⟨0,v p h⟩⟩

end YesMetaZFC.SetTheory.Supertasks.Urn

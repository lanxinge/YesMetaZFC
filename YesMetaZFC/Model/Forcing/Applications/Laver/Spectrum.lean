import YesMetaZFC.Model.Forcing.Applications.Laver.Upper
import YesMetaZFC.Model.Forcing.Applications.Laver.Branch

/-! # 理想 Laver 力迫的新鲜函数谱

用严格良序表示序数。正则性要求每个真初始段索引的函数都有严格上界。
值域无需带序，故上界同时覆盖任意序数值域。下界只使用自然数值。
-/

namespace YesMetaZFC.Model.Forcing.Laver
open Tree
universe v w
variable {D : Type v} {lt : D → D → Prop}

/-- 用于表示定义域及值域的严格良序。 -/
structure Ordinal_l (lt : D → D → Prop) : Prop where
  wf : WellFounded lt
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  irrefl : ∀ x, ¬lt x x
  cmp : ∀ x y, lt x y ∨ x = y ∨ lt y x

/-- 无限正则序数的序型刻画。 -/
structure Regular_l (lt : D → D → Prop) : Prop extends Ordinal_l lt where
  inhabited : Nonempty D
  limit : ∀ x, ∃ y, lt x y
  bound : ∀ d (f : {x // lt x d} → D), ∃ b, ∀ x, lt (f x) b

/-- 显式序同构，不按载体类型的定义相等区分不同的 ω 副本。 -/
def Omega_l (lt : D → D → Prop) : Prop :=
  ∃ e : D → Nat, Function.Injective e ∧ Function.Surjective e ∧
    ∀ x y, lt x y ↔ e x < e y

namespace Regular_l

private theorem least_l (r : Regular_l lt) (P : D → Prop) (ex : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → x = y ∨ lt x y := by
  have aux (a : D) : P a → ∃ x, P x ∧ ∀ y, P y → x = y ∨ lt x y := by
    induction a using r.wf.induction with
    | h a ih =>
      intro pa
      by_cases e : ∃ b, lt b a ∧ P b
      · obtain ⟨b, l, pb⟩ := e
        exact ih b l pb
      · refine ⟨a, pa, ?_⟩
        intro y py
        rcases r.cmp a y with l | eq | g
        · exact Or.inr l
        · exact Or.inl eq
        · exact False.elim (e ⟨y, g, py⟩)
  exact ex.elim aux

/-- 自最小元起逐次取直接后继。若仍遗漏一点，则 ω 嵌入其真初始段，
正则性由此给出任一可数序列的严格上界。 -/
theoremₛ omega_of_unbounded_l (r : Regular_l lt) (u : ¬ Bounded_l lt) : Omega_l lt := by
  classical
  obtain ⟨a⟩ := r.inhabited
  obtain ⟨z, _, min⟩ := r.least_l (fun _ => True) ⟨a, trivial⟩
  obtain ⟨s, hs⟩ := Classical.axiomOfChoice fun x => r.least_l (lt x) (r.limit x)
  let f : Nat → D := Nat.rec z (fun _ => s)
  have next (n : Nat) : lt (f n) (f (n+1)) := (hs (f n)).1
  have mono {n m : Nat} (e : n < m) : lt (f n) (f m) := by
    obtain ⟨k, h⟩ := Nat.le.dest (show n+1 ≤ m from e)
    subst m
    clear e
    induction k with
    | zero => exact next n
    | succ k ih => exact r.trans ih (next _)
  have inj : Function.Injective f := by
    intro n m e
    rcases Nat.lt_trichotomy n m with l | eq | g
    · have t := mono l
      rw [e] at t
      exact False.elim (r.irrefl _ t)
    · exact eq
    · have t := mono g
      rw [e] at t
      exact False.elim (r.irrefl _ t)
  have onto (d : D) : ∃ n, f n = d := by
    apply Classical.byContradiction
    intro missing
    have below (n : Nat) : lt (f n) d := by
      induction n with
      | zero => exact (min d trivial).resolve_left fun e => missing ⟨0, e⟩
      | succ n ih => exact ((hs (f n)).2 d ih).resolve_left fun e => missing ⟨n+1, e⟩
    apply u
    intro g
    have ext (x : {x // lt x d}) : ∃ y, ∀ n, f n = x.val → y = g n := by
      by_cases m : ∃ n, f n = x.val
      · obtain ⟨k, hk⟩ := m
        exact ⟨g k, fun n hn => congrArg g (inj (hk.trans hn.symm))⟩
      · exact ⟨z, fun n hn => False.elim (m ⟨n, hn⟩)⟩
    obtain ⟨G, hG⟩ := Classical.axiomOfChoice ext
    obtain ⟨b, hb⟩ := r.bound d G
    refine ⟨b, fun n => ?_⟩
    have t := hb ⟨f n, below n⟩
    rw [hG _ n rfl] at t
    exact t
  obtain ⟨e, he⟩ := Classical.axiomOfChoice onto
  refine ⟨e, fun {x y} h => (he x).symm.trans ((congrArg f h).trans (he y)),
    fun n => ⟨f n, inj (he _)⟩, ?_⟩
  intro x y
  constructor
  · intro h
    rcases Nat.lt_trichotomy (e x) (e y) with l | eq | g
    · exact l
    · have t := (he x).symm.trans ((congrArg f eq).trans (he y))
      exact False.elim (r.irrefl y (t ▸ h))
    · have t := mono g
      rw [he, he] at t
      exact False.elim (r.irrefl x (r.trans h t))
  · intro h
    have t := mono h
    rw [he, he] at t
    exact t

theoremₛ nat_l : Regular_l Nat.lt where
  wf := Nat.lt_wfRel.wf
  trans := Nat.lt_trans
  irrefl := Nat.lt_irrefl
  cmp := Nat.lt_trichotomy
  inhabited := ⟨0⟩
  limit x := ⟨x+1, Nat.lt_succ_self _⟩
  bound := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨0, fun x => False.elim (Nat.not_lt_zero _ x.property)⟩
    | succ n ih =>
      intro f
      obtain ⟨b, hb⟩ := ih (fun x => f ⟨x.val, Nat.lt_succ_of_lt x.property⟩)
      refine ⟨b + f ⟨n, Nat.lt_succ_self _⟩ + 1, ?_⟩
      rintro ⟨i, m⟩
      rcases Nat.lt_or_ge i n with e | e
      · have a := hb ⟨i, e⟩
        exact Nat.lt_of_lt_of_le a (Nat.le.step (Nat.le_add_right _ _))
      · obtain rfl := Nat.le_antisymm (Nat.le_of_lt_succ m) e
        exact Nat.lt_succ_of_le (Nat.le_add_left _ _)

end Regular_l

/-- 对任意 ω 的序表示重排泛型分支。值域可提升到任意宇宙。 -/
theoremₛ Omega_l.fresh_l (h : Omega_l lt) (I : Ideal) :
    (order_l I).AddsFresh_l lt (ULift.{w} Nat) := by
  obtain ⟨e, _, onto, ord⟩ := h
  obtain ⟨u, T, f, v⟩ := branch_fresh_l I
  obtain ⟨seg, fresh⟩ := ((order_l I).fresh_iff_l _ _ _).mp v
  let a : (order_l I).Matrix_l D (ULift.{w} Nat) := fun i y => u (e i) y.down
  refine ⟨a, T, ⟨?_, ?_⟩, ((order_l I).fresh_iff_l _ _ _).mpr ⟨?_, ?_⟩⟩
  · intro i S s
    obtain ⟨R, r, n, m⟩ := f.1 (e i) S s
    exact ⟨R, r, ⟨n⟩, m⟩
  · rintro R r i ⟨y⟩ ⟨z⟩ p q
    exact congrArg ULift.up (f.2 R r (e i) y z p q)
  · intro d
    apply ((order_l I).old_iff_l _ _ _).mpr
    intro S s
    obtain ⟨R, r, m⟩ := ((order_l I).old_iff_l _ _ _).mp (seg (e d)) S s
    refine ⟨R, r, ?_⟩
    intro i l
    obtain ⟨n, g⟩ := m (e i) ((ord i d).mp l)
    exact ⟨⟨n⟩, g⟩
  · intro S s read
    apply fresh S s
    intro k _
    obtain ⟨i, rfl⟩ := onto k
    obtain ⟨y, g⟩ := read i trivial
    exact ⟨y.down, g⟩

/-- 任意真理想（含单点）的 Laver 力迫，在无限正则序型上的谱恰为 {ω}。 -/
theoremₛ spectrum_l (I : Ideal) (r : Regular_l lt) :
    (∃ Y : Type w, (order_l I).AddsFresh_l lt Y) ↔ Omega_l lt := by
  constructor
  · rintro ⟨Y, h⟩
    exact r.omega_of_unbounded_l fun b => no_fresh_l I b Y h
  · exact fun h => ⟨_, h.fresh_l I⟩

end YesMetaZFC.Model.Forcing.Laver

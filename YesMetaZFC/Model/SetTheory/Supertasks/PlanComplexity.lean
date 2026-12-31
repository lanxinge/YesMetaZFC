import YesMetaZFC.Model.SetTheory.Supertasks.TruthTree

/-! # 标准 Baire 空间中的投影与有限检验

闭关系用有限前缀保持来定义。解析集用闭关系的第一坐标投影来定义。
没有给参数空间加上可计算性要求。 -/
namespace YesMetaZFC.SetTheory.Supertasks
open Urn YesMetaZFC.Logic.Arithmetic.NatPairing
open Classical

defₛ ClosedPair_l (R : Plan → Plan → Prop) : Prop :=
  ∀ x y, (∀ n, ∃ u v, R u v ∧ Agree_l n u x ∧ Agree_l n v y) → R x y

defₛ Analytic_l (P : Plan → Prop) : Prop :=
  ∃ R, ClosedPair_l R ∧ ∀ x, P x ↔ ∃ y, R x y

/-- Baire 空间的 Borel 类，基元为有限前缀柱。 -/
inductive Borel_l : (Plan → Prop) → Prop
  | cylinder (n : Nat) (s : Plan) : Borel_l (fun x => Agree_l n x s)
  | complement {P} : Borel_l P → Borel_l (fun x => ¬ P x)
  | union (p : Nat → Plan → Prop) : (∀ n, Borel_l (p n)) → Borel_l (fun x => ∃ n, p n x)

variable {P : Plan → Prop} {x y : Plan} {a b : Nat}

theoremₛ Agree_l.symm_l (p : Agree_l a x y) : Agree_l a y x :=
  fun i l => (p i l).symm

theoremₛ Agree_l.weaken_l (p : Agree_l a x y) (l : b ≤ a) : Agree_l b x y :=
  fun i t => p i (Nat.lt_of_lt_of_le t l)

theoremₛ Agree_l.trans_l {z} (p : Agree_l a x y) (q : Agree_l a y z) : Agree_l a x z :=
  fun i l => (p i l).trans (q i l)

theoremₛ Closed_l.analytic_l (p : Closed_l P) : Analytic_l P := by
  refine ⟨fun x _ => P x,?_,fun x => ⟨fun h => ⟨x,h⟩,fun ⟨_,h⟩ => h⟩⟩
  intro x y h
  apply p
  intro n
  obtain ⟨u,_,a,b,_⟩ := h n
  exact ⟨u,a,b⟩

theoremₛ finite_bound_l (f : Plan) (n : Nat) :
    ∃ k, ∀ i, i < n → f i < k := by
  induction n with
  | zero => exact ⟨0,fun i l => (Nat.not_lt_zero _ l).elim⟩
  | succ n ih =>
    obtain ⟨k,l⟩ := ih
    refine ⟨k+f n+1,fun i s => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ s) with rfl | a
    · omega
    · have := l i a; omega

theoremₛ analytic_union_l {F : Nat → Plan → Prop} (p : ∀ i, Analytic_l (F i)) :
    Analytic_l (fun x => ∃ i, F i x) := by
  obtain ⟨R,h⟩ := Classical.axiomOfChoice p
  let tail (y : Plan) := fun i => y (i+1)
  refine ⟨fun x y => R (y 0) x (tail y),?_,?_⟩
  · intro x y all
    apply (h (y 0)).1
    intro n
    obtain ⟨u,v,r,a,b⟩ := all (n+1)
    refine ⟨u,tail v,?_,a.weaken_l (Nat.le_succ _),fun i l => b _ (Nat.succ_lt_succ l)⟩
    exact b 0 (Nat.zero_lt_succ _) ▸ r
  · intro x
    constructor
    · rintro ⟨n,v⟩
      obtain ⟨y,r⟩ := ((h n).2 x).mp v
      let z : Plan := fun i => match i with | 0 => n | j+1 => y j
      exact ⟨z,r⟩
    · rintro ⟨y,v⟩
      exact ⟨y 0,((h _).2 x).mpr ⟨_,v⟩⟩

theoremₛ analytic_inter_l {F : Nat → Plan → Prop} (p : ∀ i, Analytic_l (F i)) :
    Analytic_l (fun x => ∀ i, F i x) := by
  obtain ⟨R,h⟩ := Classical.axiomOfChoice p
  let part (y : Plan) i := fun j => y (pair_l i j)
  refine ⟨fun x y => ∀ i, R i x (part y i),?_,?_⟩
  · intro x y all i
    apply (h i).1
    intro n
    obtain ⟨k,b⟩ := finite_bound_l (pair_l i) n
    obtain ⟨u,v,r,a,t⟩ := all (n+k)
    exact ⟨u,part v i,r i,a.weaken_l (by omega),fun j s =>
      t _ (Nat.lt_of_lt_of_le (b _ s) (by omega))⟩
  · intro x
    constructor
    · intro all
      obtain ⟨y,r⟩ := Classical.axiomOfChoice fun i => ((h i).2 x).mp (all i)
      refine ⟨fun n => y (unpair_l n).1 (unpair_l n).2,fun i => ?_⟩
      simpa only [part,unpair_pair_l] using r i
    · exact fun ⟨y,r⟩ i => ((h i).2 x).mpr ⟨_,r i⟩

theoremₛ Borel_l.both_l (h : Borel_l P) : Analytic_l P ∧ Analytic_l (fun x => ¬ P x) := by
  induction h with
  | cylinder n s =>
    constructor
    · apply Closed_l.analytic_l
      intro x ok
      obtain ⟨y,a,b⟩ := ok n
      exact b.symm_l.trans_l a
    · apply Closed_l.analytic_l
      intro x ok v
      obtain ⟨y,a,b⟩ := ok n
      exact a (b.trans_l v)
  | complement a ih =>
    exact ⟨ih.2,by simpa only [not_not] using ih.1⟩
  | union p _ ih =>
    refine ⟨analytic_union_l fun n => (ih n).1,?_⟩
    simp only [not_exists]
    exact analytic_inter_l fun n => (ih n).2

/-- 两个长度相同的前缀用一个自然数编码。 -/
noncomputable def slot_l (x y : Plan) (n : Nat) := pair_l (Yablo.node_l x n) (Yablo.node_l y n)

defₛ Universal_l (a x y : Plan) : Prop := ∀ n, a (slot_l x y n) ≠ 0

defₛ Diagonal_l (x : Plan) : Prop := ∃ y, Universal_l x x y

theoremₛ slot_eq_l {u v : Plan} {m n} (e : slot_l u v m = slot_l x y n) :
    m = n ∧ Agree_l n u x ∧ Agree_l n v y := by
  have a := congrArg unpair_l e
  simp only [slot_l,unpair_pair_l] at a
  obtain ⟨rfl,b⟩ := Yablo.node_eq_l (congrArg Prod.fst a)
  exact ⟨rfl,b,(Yablo.node_eq_l (congrArg Prod.snd a)).2⟩

theoremₛ analytic_code_l (p : Analytic_l P) :
    ∃ a, ∀ x, P x ↔ ∃ y, Universal_l a x y := by
  obtain ⟨R,closed,pr⟩ := p
  let hit i := ∃ u v n, R u v ∧ slot_l u v n = i
  let a (i : Nat) := if hit i then 1 else 0
  have read i : a i ≠ 0 ↔ hit i := by by_cases h : hit i <;> simp [a,h]
  refine ⟨a,fun x => (pr x).trans (exists_congr fun y => ⟨?_,?_⟩)⟩
  · exact fun v n => (read _).mpr ⟨x,y,n,v,rfl⟩
  · intro ok
    apply closed
    intro k
    obtain ⟨u,v,n,s,e⟩ := (read _).mp (ok k)
    exact ⟨u,v,s,(slot_eq_l e).2⟩

theoremₛ diagonal_analytic_l : Analytic_l Diagonal_l := by
  refine ⟨fun x y => Universal_l x x y,?_,fun _ => Iff.rfl⟩
  intro x y all n
  let i := slot_l x y n
  obtain ⟨u,v,yes,p,q⟩ := all (n+i+1)
  have eq : slot_l u v n = i := by
    unfold i slot_l
    rw [Yablo.node_agree_l (p.weaken_l (by omega : n ≤ n+i+1)),
        Yablo.node_agree_l (q.weaken_l (by omega : n ≤ n+i+1))]
  have a := yes n
  rw [eq,p i (by omega)] at a
  exact a

theoremₛ diagonal_not_coanalytic_l : ¬ Analytic_l (fun x => ¬ Diagonal_l x) := by
  intro hyp
  obtain ⟨a,p⟩ := analytic_code_l hyp
  have eq : ¬ Diagonal_l a ↔ Diagonal_l a := p a
  have no : ¬ Diagonal_l a := fun h => eq.mpr h h
  exact no (eq.mp no)

theoremₛ diagonal_not_borel_l : ¬ Borel_l Diagonal_l :=
  fun h => diagonal_not_coanalytic_l h.both_l.2

/-- 日程与参数一起闭。各项检验固定见证后也闭，就有统一的解析上界。 -/
theoremₛ witness_analytic_l {A : Plan → Plan → Prop} (cl : ClosedPair_l A)
    (K : Nat → Nat → Plan → Prop) (check : ∀ i j, Closed_l (K i j)) :
    Analytic_l (fun x => ∃ y, A x y ∧ ∀ i, ∃ j, K i j y) := by
  let r (p : Plan) (i : Nat) := p (2*i)
  let g (p : Plan) (i : Nat) := p (2*i+1)
  let R x p := A x (r p) ∧ ∀ i, K i (g p i) (r p)
  refine ⟨R,?_,fun x => ?_⟩
  · intro x p all
    constructor
    · apply cl
      intro n
      obtain ⟨u,v,h,a,b⟩ := all (2*n)
      exact ⟨u,r v,h.1,a.weaken_l (by omega),fun i l => b _ (by omega : 2*i < 2*n)⟩
    · intro i
      apply check i (g p i)
      intro n
      obtain ⟨_,v,h,_,b⟩ := all (2*(i+n)+2)
      have eg : g v i = g p i := b (2*i+1) (by omega)
      refine ⟨r v,?_,fun j l => b _ (by omega : 2*j < 2*(i+n)+2)⟩
      rw [← eg]
      exact h.2 i
  · constructor
    · rintro ⟨t,h,empty⟩
      obtain ⟨f,ok⟩ := Classical.axiomOfChoice empty
      let p (n : Nat) := if n%2 = 0 then t (n/2) else f (n/2)
      have er : r p = t := by
        exact funext fun i => by simp only [r,p,show 2*i%2 = 0 by omega,ite_true,show 2*i/2 = i by omega]
      have eg : g p = f := by
        exact funext fun i => by
          simp only [g,p,show ¬ (2*i+1)%2 = 0 by omega,ite_false,show (2*i+1)/2 = i by omega]
      refine ⟨p,?_⟩
      unfold R
      rw [er,eg]
      exact ⟨h,ok⟩
    · rintro ⟨p,ok,h⟩
      exact ⟨_,ok,fun i => ⟨g p i,h i⟩⟩

theoremₛ closed_layers_l {z : Plan} {g : Nat → Plan} (tends : ∀ i, Agree_l i (g i) z)
    {C : Nat → Plan → Prop} (closed : ∀ i, Closed_l (C i)) :
    ClosedPair_l (fun x y => y = z ∨ ∃ i, C i x ∧ y = g i) := by
  intro x y all
  by_cases e : y = z
  · exact Or.inl e
  have ne : ∃ i, y i ≠ z i := Classical.byContradiction fun no =>
    e (funext fun i => Classical.byContradiction fun v => no ⟨i,v⟩)
  obtain ⟨i,diff⟩ := ne
  let P j n := ∃ u, C j u ∧ Agree_l n u x ∧ Agree_l n (g j) y
  have h : Often_l (fun n => ∃ j, j < i+1 ∧ P j n) := by
    intro m
    obtain ⟨a,b,s,t,v⟩ := all (i+m+1)
    have eq := v i (by omega)
    rcases s with rfl | ⟨j,c,rfl⟩
    · exact (diff eq.symm).elim
    · have low := Nat.le_of_not_lt fun l => diff (eq.symm.trans (tends j i l))
      exact ⟨i+m+1,by omega,j,Nat.lt_succ_of_le low,a,c,t,v⟩
  obtain ⟨j,_,p⟩ := Often_l.finite_l (p := P) h
  refine Or.inr ⟨j,closed j x ?_,funext fun n => ?_⟩
  · intro n
    obtain ⟨m,l,u,c,a,_⟩ := p n
    exact ⟨u,c,a.weaken_l l⟩
  · obtain ⟨m,l,_,_,_,a⟩ := p (n+1)
    exact (a n l).symm

end YesMetaZFC.SetTheory.Supertasks

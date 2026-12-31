import YesMetaZFC.Model.SetTheory.Supertasks.UrnSlack
import YesMetaZFC.Model.SetTheory.Supertasks.Hotel
import YesMetaZFC.Model.SetTheory.Supertasks.MaskCover

/-! # 在单侧到达约束下枚举递增的有限集合

第 i 步只能取严格小于 b(i+1) 的编号。若到第 b(n) 层已释放
至少 n 项，便可逐层枚举，精确命中所有层边界，并满足单侧约束。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Arrival
open Urn Masks Classical

defₛ Front_l (b : Plan) := (∀ i, i ≤ b i) ∧ ∀ i j, i ≤ j → b i ≤ b j
defₛ Permitted_l (b f : Plan) := Hotel.Full_l f ∧ ∀ i, f i < b (i+1)
defₛ Reserve_l (b : Plan) (D : Bits) := ∀ n, n + tally_l D (b n) ≤ b n

noncomputable def count_l (A : Mask) (n : Nat) := tally_l (A n) n
defₛ New_l (A : Mask) (n : Nat) : Bits := fun x => A (n+1) x ∧ ¬ A n x
structure Layers_l (b : Plan) (A : Mask) : Prop where
  before : ∀ n x, A n x → x < n
  grow : ∀ m n, m ≤ n → ∀ x, A m x → A n x
  enough : ∀ n, n ≤ count_l A (b n)
  all : ∀ x, ∃ n, A n x

variable {b : Plan} {A : Mask}

theoremₛ first_l {P : Bits} {n : Nat} (h : P n) :
    ∃ i, i ≤ n ∧ P i ∧ ∀ j, j < i → ¬ P j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases yes : ∃ j, j < n ∧ P j
    · obtain ⟨j,u,v⟩ := yes
      obtain ⟨i,l,a,s⟩ := ih j u v
      exact ⟨i,by omega,a,s⟩
    exact ⟨n,Nat.le_refl _,h,fun j l v => yes ⟨j,l,v⟩⟩

theoremₛ no_after_l {P : Bits} {n : Nat} (h : ∀ x, P x → x < n)
    {m : Nat} (l : n ≤ m) : tally_l P m = tally_l P n := by
  induction l with
  | refl => rfl
  | @step k a ih =>
    rw [tally_l,ite_eq_right (show ¬ P k from fun x => Nat.not_lt_of_ge a (h k x)),ih,Nat.add_zero]

theoremₛ Layers_l.le_l (u : Layers_l b A) {m n : Nat} (l : m ≤ n) :
    count_l A m ≤ count_l A n :=
  Nat.le_trans (tally_bound_l _ l) (tally_mono_l (fun _ _ e => u.grow _ _ l _ e))

theoremₛ Layers_l.new_count_l (u : Layers_l b A) (n : Nat) :
    tally_l (New_l A n) (n+1) + count_l A n = count_l A (n+1) := by
  have e := split_count_l (u.grow n (n+1) (Nat.le_succ n)) (n+1)
  rw [no_after_l (u.before n) (Nat.le_succ _)] at e
  exact e

theoremₛ Layers_l.level_l (u : Layers_l b A) (i : Nat) :
    ∃ n, count_l A n ≤ i ∧ i < count_l A (n+1) := by
  obtain ⟨n,_,v,t⟩ := first_l (P := fun n => i < count_l A n) (u.enough (i+1))
  cases n with
  | zero => exact (Nat.not_lt_zero _ v).elim
  | succ n => exact ⟨n,Nat.le_of_not_lt (t n (Nat.lt_succ_self _)),v⟩

theoremₛ Layers_l.index_l (u : Layers_l b A) (i : Nat) :
    ∃ x, ∃ n, count_l A n ≤ i ∧ i < count_l A (n+1) ∧
      New_l A n x ∧ tally_l (New_l A n) x + count_l A n = i := by
  obtain ⟨n,l,t⟩ := u.level_l i
  have h := u.new_count_l n
  obtain ⟨x,_,e,m⟩ := rank_l (New_l A n) (k := i-count_l A n) (n := n+1) (by omega)
  exact ⟨x,n,l,t,e,by omega⟩

theoremₛ Layers_l.enumerate_l (u : Layers_l b A) :
    ∃ f, Permitted_l b f ∧ ∀ n, Gone_l f (count_l A n) = A n := by
  obtain ⟨f,h⟩ := Classical.axiomOfChoice u.index_l
  have iffA i n : A n (f i) ↔ i < count_l A n := by
    obtain ⟨m,l,t,⟨yes,no⟩,_⟩ := h i
    constructor
    · intro e
      have v : m < n := Nat.lt_of_not_ge (fun s => no (u.grow _ _ s _ e))
      exact Nat.lt_of_lt_of_le t (u.le_l v)
    intro e
    have v : m < n := Nat.lt_of_not_ge (fun s =>
      Nat.not_lt_of_ge (Nat.le_trans (u.le_l s) l) e)
    exact u.grow _ _ v _ yes
  have inj : Function.Injective f := by
    intro i j e
    obtain ⟨m,_,_,⟨g,a⟩,c⟩ := h i
    obtain ⟨n,_,_,⟨z,t⟩,d⟩ := h j
    rw [e] at g a c
    have eq : m = n := by
      rcases Nat.lt_trichotomy m n with l|l|l
      · exact (t (u.grow _ _ l _ g)).elim
      · exact l
      · exact (a (u.grow _ _ l _ z)).elim
    subst n
    exact c.symm.trans d
  have done n : Gone_l f (count_l A n) = A n := by
    have small i l := (iffA i n).mpr l
    have le := gone_count_l (n := count_l A n) (b := n) inj
      (fun i l => u.before _ _ (small i l))
    refine funext fun x => propext ⟨fun ⟨i,l,e⟩ => e ▸ small i l,fun a => ?_⟩
    apply Classical.byContradiction
    intro no
    have more : tally_l (fun t => Gone_l f (count_l A n) t ∨ t = x) n ≤ tally_l (A n) n := by
      apply tally_mono_l
      rintro _ _ (⟨i,l,rfl⟩|rfl)
      · exact small _ l
      exact a
    rw [tally_add_l no,ite_eq_left (u.before n x a),le] at more
    exact Nat.not_succ_le_self (count_l A n) more
  refine ⟨f,⟨⟨inj,?_⟩,fun i => u.before _ _ ((iffA i _).mpr (u.enough (i+1)))⟩,done⟩
  intro x
  obtain ⟨n,a⟩ := u.all x
  rw [← done] at a
  obtain ⟨i,_,e⟩ := a
  exact ⟨i,e⟩

end YesMetaZFC.SetTheory.Supertasks.Arrival

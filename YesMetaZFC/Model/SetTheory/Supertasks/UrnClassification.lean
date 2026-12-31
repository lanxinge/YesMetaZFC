import YesMetaZFC.Model.SetTheory.Supertasks.TaskClassification
import YesMetaZFC.Model.SetTheory.Supertasks.UrnRelay

/-! # 罐子为何没有可数个期限表的严格中间情形 -/
namespace YesMetaZFC.SetTheory.Supertasks.Urn
open Classical
variable {K : Nat} {r s : Plan} {E : Nat → Prop}

theoremₛ editable_closed_l (K : Nat) (r : Plan) (E : Nat → Prop) :
    Closed_l (fun s => Legal_l K s ∧ Edit_l r E s) := by
  intro s h
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j e
    obtain ⟨t,⟨a,_⟩,u⟩ := h (i+j+1)
    exact a.1 ((u i (by omega)).trans (e.trans (u j (by omega)).symm))
  · intro i
    obtain ⟨t,⟨a,_⟩,u⟩ := h (i+1)
    exact u i (Nat.lt_succ_self _) ▸ a.2 i
  · intro i v
    obtain ⟨t,⟨_,b⟩,u⟩ := h (i+1)
    exact (u i (Nat.lt_succ_self _)).symm.trans (b i v)

/-- 每个球是否已被取出，完全由到目前为止的有限历史决定。 -/
def task_l (K : Nat) (r : Plan) (E : Nat → Prop) : Task where
  legal s := Legal_l K s ∧ Edit_l r E s
  width i := K*(i+1)
  closed := editable_closed_l _ _ _
  bound _ h := h.1.2
  done i n s := Gone_l s n i
  initial _ _ _ _ e :=
    ⟨fun ⟨j,l,p⟩ => ⟨j,l,(e j l).symm.trans p⟩,
      fun ⟨j,l,p⟩ => ⟨j,l,(e j l).trans p⟩⟩
  persist _ _ _ _ l h := h.imp fun _ p => ⟨Nat.lt_of_lt_of_le p.1 l,p.2⟩

theoremₛ win_iff_l (K : Nat) (r : Plan) (E : Nat → Prop) (s : Plan) :
    (task_l K r E).Win_l s ↔ (Legal_l K s ∧ Edit_l r E s) ∧ ∀ x, ¬ Left_l s x := by
  refine and_congr_right fun _ => ?_
  rw [← surj_iff_empty_l]
  refine ⟨?_,?_⟩
  · intro f i
    obtain ⟨_,j,_,e⟩ := f i
    exact ⟨j,e⟩
  · intro g i
    obtain ⟨j,e⟩ := g i
    exact ⟨j+1,j,Nat.lt_succ_self _,e⟩

theoremₛ Admissible_l.to_task_l {A} (h : Admissible_l K r E A) :
    (task_l K r E).Admits_l A ∧ ∀ x, (task_l K r E).Solves_l A x ↔ Clears_l A x := by
  refine ⟨⟨h.closed,h.law,?_⟩,?_⟩
  · intro n x
    obtain ⟨k,w⟩ := h.finite n
    obtain ⟨y,t,p⟩ := w x
    exact ⟨y,t,fun i l => ⟨k,p i l⟩⟩
  · intro x
    exact exists_congr fun y => and_congr_right fun a =>
      (win_iff_l _ _ _ _).trans (and_iff_right (h.law x y a))

/-- 无歧义时所有成功日程共有一张期限表。没有成功日程时这也真。 -/
theoremₛ bounded_of_unique_l (no : ¬ Ambiguous_l K r E) :
    (task_l K r E).Bounded_l (task_l K r E).Win_l := by
  apply (Task.bounded_iff_closed_l _).mpr
  intro y all
  have legal := (task_l K r E).closed y fun n => (all n).imp fun _ p => ⟨p.1.1,p.2⟩
  obtain ⟨s,yes,_⟩ := all 0
  obtain ⟨⟨p,e⟩,empty⟩ := (win_iff_l _ _ _ _).mp yes
  exact (win_iff_l _ _ _ _).mpr ⟨legal,fun i t =>
    no ⟨⟨s,p,e,empty⟩,y,legal.1,legal.2,i,t⟩⟩

/-- 一旦有两个日程对终态是否为空给出不同答案，任何可数多张表都不够。
反向若没有这样的两份日程，单表就够。 -/
theoremₛ zero_one_l (K : Nat) (r : Plan) (E : Nat → Prop) :
    Ambiguous_l K r E ↔ ¬ (task_l K r E).Covered_l (task_l K r E).Win_l := by
  constructor
  · intro t covered
    obtain ⟨A,h,bad⟩ := (ambiguity_iff_l _ _ _).mp t
    obtain ⟨s,v⟩ := h.to_task_l
    have eq : (task_l K r E).Solves_l A = Clears_l A := funext fun _ => propext (v _)
    exact bad (eq ▸ (s.fsigma_l covered).borel_l)
  · intro v
    exact Classical.byContradiction fun no => v (bounded_of_unique_l no).covered_l

end YesMetaZFC.SetTheory.Supertasks.Urn

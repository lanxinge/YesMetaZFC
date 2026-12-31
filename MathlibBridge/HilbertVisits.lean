import HilbertRoom

/-! # 每个全局排列在每个位置上给出带停顿的完整枚举 -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace YesMetaZFC.HilbertRange
noncomputable section

variable {e : Entry} {s : Finset Entry} {q : Slot} {a : Term} {π : ℕ → Entry}

def start (q : Slot) : ℕ := q.1 + q.2
def active (e : Entry) : Prop := start e.1 ≤ level e.2
instance (e : Entry) : Decidable (active e) := Nat.decLe _ _

def feed (e : Entry) : Signal := if active e then term e.2 else 0

def visits (s : Finset Entry) (q : Slot) : Finset Term :=
  (s.filter fun e => e.1 = q ∧ active e).image Prod.snd

theorem mem_visits : a ∈ visits s q ↔ (q,a) ∈ s ∧ start q ≤ level a := by
  constructor
  · intro h
    obtain ⟨⟨p,b⟩,v,w⟩ := Finset.mem_image.mp h
    obtain ⟨u,e,r⟩ := Finset.mem_filter.mp v
    change p = q at e
    change b = a at w
    subst p b
    exact ⟨u,r⟩
  rintro ⟨h,g⟩
  exact Finset.mem_image.mpr ⟨(q,a),Finset.mem_filter.mpr ⟨h,rfl,g⟩,rfl⟩

theorem add_visit (s : Finset Entry) (q : Slot) (e : Entry) :
    visits (insert e s) q = if e.1 = q ∧ active e
      then insert e.2 (visits s q) else visits s q := by
  unfold visits
  rw [Finset.filter_insert]
  split <;> simp

def selected (π : ℕ → Entry) (n : ℕ) := (Finset.range n).image π

theorem selected_succ (π : ℕ → Entry) (n : ℕ) :
    selected π (n+1) = insert (π n) (selected π n) := by
  rw [selected,Finset.range_add_one,Finset.image_insert]
  rfl

theorem selected_all (h : Function.Surjective π) (e : Entry) :
    ∀ᶠ n in atTop, e ∈ selected π n := by
  obtain ⟨i,rfl⟩ := h e
  filter_upwards [eventually_gt_atTop i] with n a
  exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr a,rfl⟩

theorem selections_walk (h : Function.Surjective π) (q : Slot) :
    Walk (start q) (fun n => visits (selected π n) q) := by
  refine ⟨fun n => ?_,fun n _ u => (mem_visits.mp u).2,fun a ok => ?_⟩
  · rw [selected_succ,add_visit]
    split
    · by_cases b : (π n).2 ∈ visits (selected π n) q
      · left; exact Finset.insert_eq_of_mem b
      right; exact ⟨_,b,rfl⟩
    exact Or.inl rfl
  exact (selected_all h (q,a)).mono fun _ e => mem_visits.mpr ⟨e,ok⟩

theorem visits_value (s : Finset Entry) (q : Slot) :
    value (visits s q) = ∑ e ∈ s, if e.1 = q then feed e else 0 := by
  unfold visits value
  have h : Set.InjOn Prod.snd (↑(s.filter fun e => e.1 = q ∧ active e) : Set Entry) := by
    intro a u b v e
    exact Prod.ext ((Finset.mem_filter.mp u).2.1.trans (Finset.mem_filter.mp v).2.1.symm) e
  rw [Finset.sum_image h,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases i : e.1 = q <;> simp [feed,i]

def names (s : Finset Entry) := s.image (fun e => e.1.2)

theorem unseen {d i : ℕ} (h : i ∉ names s) : visits s (d,i) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro a v
  exact h (Finset.mem_image.mpr ⟨((d,i),a),(mem_visits.mp v).1,rfl⟩)

end
end YesMetaZFC.HilbertRange

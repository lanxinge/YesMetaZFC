import YesMetaZFC.SetTheory.Separation
import YesMetaZFCMathlib.Reading

/-! # 幂集族的双向读法

一个外部子集无需对应模型对象。用向下封闭性和包含它的可表示成员，才可用内部的
包含检验外部的包含。仅有成员读法时，后一方向通常不成立。
-/
namespace YesMetaZFC.SetTheory.Shallow
universe u uA uB uC
variable {M : Structure.{u}} {A X Y U V W : M.Domain}
  {s : Set (Point.{u,uA} A)} {S T : Set (Set (Point.{u,uA} A))}

structure Family (U : M.Domain) (S : Set (Set (Point.{u,uA} A))) : Prop where
  bound : ∀ X, M.mem X U → M.MemberSubset X A
  mem : ∀ {X s}, Reads X s → (M.mem X U ↔ s ∈ S)
  lower : ∀ {s t}, s ⊆ t → t ∈ S → s ∈ S
  cover : ∀ {s}, s ∈ S → ∃ X t, Reads X t ∧ s ⊆ t ∧ M.mem X U

theorem power_l (r : Reads X s) (h : M.IsPowerSetOf U X) : Family U (Set.powerset s) where
  bound Y hy x hx := r.sub x ((h Y).mp hy x hx)
  mem {Y _} q := (h Y).trans (q.subset_l r)
  lower sub hst := fun _ hx => hst (sub hx)
  cover sub := ⟨X, s, r, sub, (h X).mpr fun _ hx => hx⟩

theorem whole_l (A : M.Domain) (h : M.IsPowerSetOf U A) :
    Family U (Set.univ : Set (Set (Point.{u,uA} A))) := by
  rw [← Set.powerset_univ]
  exact power_l (univ_l A) h

theorem empty_family_l (A : M.Domain) (h : Empty_d U) :
    Family U (∅ : Set (Set (Point.{u,uA} A))) where
  bound X hx := (h X hx).elim
  mem {X _} _ := ⟨fun hx => (h X hx).elim, fun hx => False.elim hx⟩
  lower _ ht := False.elim ht
  cover hs := False.elim hs

theorem singleton_empty_l (e : Extensional M) (r : Reads X (∅ : Set (Point.{u,uA} A)))
    (h : M.IsSingletonOf U X) : Family U ({∅} : Set (Set (Point.{u,uA} A))) where
  bound Y hy := (h Y).mp hy ▸ r.sub
  mem {Y _} q := (h Y).trans (q.eq_l r e)
  lower := by
    intro s t hs ht
    obtain rfl : t = ∅ := ht
    exact Set.eq_empty_of_subset_empty hs
  cover := by
    intro s hs
    obtain rfl : s = ∅ := hs
    exact ⟨X, ∅, r, Set.Subset.rfl, (h X).mpr rfl⟩

theorem Family.union_l (r : Family U S) (q : Family V T) (h : M.IsUnionOfTwo W U V) :
    Family W (S ∪ T) where
  bound X hx := ((h X).mp hx).elim (r.bound X) (q.bound X)
  mem {X _} x := (h X).trans (or_congr (r.mem x) (q.mem x))
  lower sub ht := Or.imp (r.lower sub) (q.lower sub) ht
  cover := by
    intro s hs
    rcases hs with hs | hs
    · obtain ⟨X, t, x, sub, hx⟩ := r.cover hs
      exact ⟨X, t, x, sub, (h X).mpr (.inl hx)⟩
    · obtain ⟨X, t, x, sub, hx⟩ := q.cover hs
      exact ⟨X, t, x, sub, (h X).mpr (.inr hx)⟩

/-- 两个上界的内部交集仍覆盖原子集。这里需要构造交集，不能挪用外部幂集。 -/
theorem Family.inter_l (k : M.Models KP) (r : Family U S) (q : Family V T) (h : Inter_d W U V) :
    Family W (S ∩ T) where
  bound X hx := r.bound X ((h X).mp hx).1
  mem {X _} x := (h X).trans (and_congr (r.mem x) (q.mem x))
  lower sub ht := ⟨r.lower sub ht.1, q.lower sub ht.2⟩
  cover := by
    rintro s ⟨hs,ht⟩
    obtain ⟨X, t, x, sub, hx⟩ := r.cover hs
    obtain ⟨Y, u, y, sub', hy⟩ := q.cover ht
    obtain ⟨Z, hz⟩ := KP.intersection_exists_d k X Y
    have z := x.inter_l y hz
    refine ⟨Z, t ∩ u, z, Set.subset_inter sub sub', (h Z).mpr ⟨?_, ?_⟩⟩
    · exact (r.mem z).mpr (r.lower Set.inter_subset_left ((r.mem x).mp hx))
    · exact (q.mem z).mpr (q.lower Set.inter_subset_right ((q.mem y).mp hy))

theorem Family.subset_l (r : Family U S) (q : Family V T) :
    M.MemberSubset U V ↔ S ⊆ T := by
  constructor
  · intro sub s hs
    obtain ⟨X, t, x, ht, hx⟩ := r.cover hs
    exact q.lower ht ((q.mem x).mp (sub X hx))
  · intro sub X hx
    have x := elements_l (r.bound X hx)
    exact (q.mem x).mpr (sub ((r.mem x).mp hx))

theorem Family.eq_l (r : Family U S) (q : Family V T) (e : Extensional M) :
    U = V ↔ S = T := by
  rw [Set.Subset.antisymm_iff, ← r.subset_l q, ← q.subset_l r]
  exact ⟨by rintro rfl; exact ⟨fun _ h => h, fun _ h => h⟩,
    fun ⟨h, g⟩ => e.eq_of_same_members _ _ fun x => ⟨h x, g x⟩⟩

theorem Family.nonempty_l (r : Family U S) : Nonempty_d U ↔ S.Nonempty := by
  constructor
  · rintro ⟨X, hx⟩
    exact ⟨_, (r.mem (elements_l (r.bound X hx))).mp hx⟩
  · rintro ⟨_, hs⟩
    obtain ⟨X, _, _, _, hx⟩ := r.cover hs
    exact ⟨X, hx⟩

theorem Family.disjoint_l (k : M.Models KP) (r : Family U S) (q : Family V T) :
    M.IsDisjoint U V ↔ Disjoint S T := by
  rw [Set.disjoint_left]
  constructor
  · intro h s hs ht
    obtain ⟨Z, hz⟩ := KP.exists_empty k
    have z := empty_l A hz
    exact h Z ⟨(r.mem z).mpr (r.lower (Set.empty_subset _) hs),
      (q.mem z).mpr (q.lower (Set.empty_subset _) ht)⟩
  · rintro h X ⟨hx,hy⟩
    have x := elements_l (r.bound X hx)
    exact h ((r.mem x).mp hx) ((q.mem x).mp hy)

end YesMetaZFC.SetTheory.Shallow

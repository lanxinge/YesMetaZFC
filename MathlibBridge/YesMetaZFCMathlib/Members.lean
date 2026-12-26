import YesMetaZFC.SetTheory.Shallow.Operations
import Mathlib.Data.Set.Image

/-! # 不依赖底集的集合定律
纯集合表达式直接作用于模型域中的成员谓词，避免为两个任意集合强加共同上界。
若出现补集、全载体或函数图，则使用显式载体上的单点解释。
-/
namespace YesMetaZFC.SetTheory.Shallow
universe u
variable {M : Structure.{u}} {X Y Z : M.Domain} {s t : Set M.Domain}

structure Members (X : M.Domain) (s : Set M.Domain) : Prop where
  mem : ∀ x, M.mem x X ↔ x ∈ s

namespace Members

theorem read_l (X : M.Domain) : Members X {x | M.mem x X} := ⟨fun _ => Iff.rfl⟩

theorem singleton_l {x : M.Domain} (e : M.IsSingletonOf X x) : Members X {x} := ⟨e⟩

theorem empty_l (e : Empty_d X) : Members X ∅ :=
  ⟨fun x => ⟨fun h => (e x h).elim, fun h => False.elim h⟩⟩

theorem inter_l (r : Members X s) (q : Members Y t) (e : Inter_d Z X Y) :
    Members Z (s ∩ t) :=
  ⟨fun x => (e x).trans (and_congr (r.mem x) (q.mem x))⟩

theorem union_l (r : Members X s) (q : Members Y t) (e : M.IsUnionOfTwo Z X Y) :
    Members Z (s ∪ t) :=
  ⟨fun x => (e x).trans (or_congr (r.mem x) (q.mem x))⟩

theorem diff_l (r : Members X s) (q : Members Y t) (e : Diff_d Z X Y) :
    Members Z (s \ t) :=
  ⟨fun x => (e x).trans (and_congr (r.mem x) (not_congr (q.mem x)))⟩

theorem subset_l (r : Members X s) (q : Members Y t) : M.MemberSubset X Y ↔ s ⊆ t :=
  ⟨fun h x hx => (q.mem x).mp (h x ((r.mem x).mpr hx)),
   fun h x hx => (q.mem x).mpr (h ((r.mem x).mp hx))⟩

theorem disjoint_l (r : Members X s) (q : Members Y t) : M.IsDisjoint X Y ↔ Disjoint s t := by
  rw [Set.disjoint_left]
  exact ⟨fun h x hx hy => h x ⟨(r.mem x).mpr hx, (q.mem x).mpr hy⟩,
    fun h x hx => h ((r.mem x).mp hx.1) ((q.mem x).mp hx.2)⟩

theorem eq_l (r : Members X s) (q : Members Y t) (e : Extensional M) :
    X = Y ↔ s = t := by
  rw [Set.ext_iff]
  constructor
  · rintro rfl x
    exact (r.mem x).symm.trans (q.mem x)
  · exact fun h => e.eq_of_same_members X Y fun x => (r.mem x).trans ((h x).trans (q.mem x).symm)

theorem nonempty_l (r : Members X s) : Nonempty_d X ↔ s.Nonempty := exists_congr r.mem

theorem same_l (r : Members X s) (h : Y = X) : Members Y s := h.symm ▸ r

end Members
end YesMetaZFC.SetTheory.Shallow

import YesMetaZFC.SetTheory.Shallow.Collection
import YesMetaZFCMathlib.Selection
import YesMetaZFCMathlib.Equiv
import Mathlib.Data.Set.Lattice.Bounded

/-! # 在模型给出的集合族中量化
这里只取族中实际对象的原生像，不需要族向下封闭。
-/
namespace YesMetaZFC.SetTheory.Shallow
open Definitional.Project
universe u v w
variable {M : Structure.{u}} {C : OrderedPairConvention} {I : C.Interpretation M}
  {H K A B S U : M.Domain} {α : Type v}

structure Collection (R : M.Domain → α → Prop) (H : M.Domain) (s : Set α) : Prop where
  total : ∀ X, M.mem X H → ∃ x, R X x
  exactMem : ∀ x, x ∈ s ↔ ∃ X, M.mem X H ∧ R X x
  unique : Extensional M → ∀ {X Y x}, R X x → R Y x → X = Y

namespace Collection
variable {R : M.Domain → α → Prop} {s t : Set α} (r : Collection R H s)
include r

theorem some_l {P : α → Prop} {Q : M.Domain → Prop}
    (h : ∀ p X, R X p → (Q X ↔ P p)) : (∃ X, M.mem X H ∧ Q X) ↔ ∃ p ∈ s, P p := by
  constructor
  · rintro ⟨X,hX,q⟩
    obtain ⟨p,e⟩ := r.total X hX
    exact ⟨p,(r.exactMem p).mpr ⟨X,hX,e⟩,(h p X e).mp q⟩
  · rintro ⟨p,hp,q⟩
    obtain ⟨X,hX,e⟩ := (r.exactMem p).mp hp
    exact ⟨X,hX,(h p X e).mpr q⟩

theorem all_l {P : α → Prop} {Q : M.Domain → Prop}
    (h : ∀ p X, R X p → (Q X ↔ P p)) : (∀ X, M.mem X H → Q X) ↔ ∀ p ∈ s, P p := by
  constructor
  · intro g p hp
    obtain ⟨X,hX,e⟩ := (r.exactMem p).mp hp
    exact (h p X e).mp (g X hX)
  · intro g X hX
    obtain ⟨p,e⟩ := r.total X hX
    exact (h p X e).mpr (g p ((r.exactMem p).mpr ⟨X,hX,e⟩))

theorem mem_l {x} (a : R S x) (e : Extensional M) : M.mem S H ↔ x ∈ s := by
  rw [r.exactMem]
  exact ⟨fun h => ⟨S,h,a⟩,fun ⟨_,h,b⟩ => r.unique e b a ▸ h⟩

theorem subset_l (q : Collection R K t) (e : Extensional M) : M.MemberSubset H K ↔ s ⊆ t := by
  constructor
  · intro h p hp
    obtain ⟨X,hX,a⟩ := (r.exactMem p).mp hp
    exact (q.mem_l a e).mp (h X hX)
  · intro h X hX
    obtain ⟨p,a⟩ := r.total X hX
    exact (q.mem_l a e).mpr (h ((r.mem_l a e).mp hX))

theorem eq_l (q : Collection R K t) (e : Extensional M) : H = K ↔ s = t := by
  rw [Set.Subset.antisymm_iff, ← r.subset_l q e, ← q.subset_l r e]
  exact ⟨by rintro rfl; exact ⟨self_subset_l _,self_subset_l _⟩,
    fun ⟨h,k⟩ => e.eq_of_same_members _ _ fun X => ⟨h X,k X⟩⟩

theorem disjoint_l (q : Collection R K t) (e : Extensional M) : M.IsDisjoint H K ↔ Disjoint s t := by
  rw [Set.disjoint_left]
  constructor
  · intro d p hp hq
    obtain ⟨X,hX,a⟩ := (r.exactMem p).mp hp
    exact d X ⟨hX,(q.mem_l a e).mpr hq⟩
  · rintro d X ⟨hX,hY⟩
    obtain ⟨_,a⟩ := r.total X hX
    exact d ((r.mem_l a e).mp hX) ((q.mem_l a e).mp hY)

theorem nonempty_l : Nonempty_d H ↔ s.Nonempty := by
  constructor
  · rintro ⟨X,hX⟩
    obtain ⟨p,a⟩ := r.total X hX
    exact ⟨p,(r.exactMem p).mpr ⟨X,hX,a⟩⟩
  · rintro ⟨p,hp⟩
    obtain ⟨X,hX,_⟩ := (r.exactMem p).mp hp
    exact ⟨X,hX⟩

end Collection

theorem sets_l (h : Sets_d H A) :
    Collection Reads H {s : Set (Point.{u,v} A) | ∃ X, M.mem X H ∧ Reads X s} :=
  ⟨fun X hx => ⟨_,elements_l (h X hx)⟩,fun _ => Iff.rfl,fun e _ _ _ a b => (a.eq_l b e).mpr rfl⟩

theorem graphs_l (h : Graphs_d I H A B) :
    Collection (Maps I) H {f : Point.{u,v} A → Point.{u,w} B | ∃ F, M.mem F H ∧ Maps I F f} :=
  ⟨fun F hf => ⟨_,map_l (h F hf)⟩,fun _ => Iff.rfl,fun e _ _ _ a b => (a.eq_l b e).mpr rfl⟩

variable {s : Set (Point.{u,v} A)} {t : Set (Set (Point.{u,v} A))}
    {g : Set (Point.{u,v} A → Point.{u,w} B)}

theorem Collection.join_l (r : Collection Reads H t) (e : Join_d U H A) : Reads U (⋃₀ t) :=
  ⟨fun x h => ((e x).mp h).1,fun x hx => (e x).trans ((and_iff_right hx).trans
    (r.some_l fun _ _ a => a.mem x hx))⟩

theorem Collection.meet_l (r : Collection Reads H t) (e : Meet_d U H A) : Reads U (⋂₀ t) :=
  ⟨fun x h => ((e x).mp h).1,fun x hx => (e x).trans ((and_iff_right hx).trans
    (r.all_l fun _ _ a => a.mem x hx))⟩

theorem Collection.seq_l (r : Collection (Maps I) H g) (a : Reads S s) (e : Seq_d I U H S B) :
    Reads U (g.seq s) := by
  refine ⟨fun y hy => ((e y).mp hy).1,fun y hy => (e y).trans ((and_iff_right hy).trans ?_)⟩
  rw [Set.mem_seq_iff]
  refine r.some_l fun f F h => ⟨?_,?_⟩
  · rintro ⟨x,hx,xy⟩
    have b := a.sub x hx
    exact ⟨_,(a.mem x b).mp hx,(h.edge_l b hy).mp xy⟩
  · rintro ⟨p,hp,v⟩
    obtain ⟨x,hx,rfl⟩ := pt_cases_l p
    exact ⟨x,(a.mem x hx).mpr hp,(h.edge_l hx hy).mpr v⟩

end YesMetaZFC.SetTheory.Shallow

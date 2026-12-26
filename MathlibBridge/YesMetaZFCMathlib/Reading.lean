import YesMetaZFC.SetTheory.Shallow.Operations
import Mathlib.Data.Set.Image

/-! # 单点载体上的读法

只登记运算和关系的数学含义。每处都保存完整的载体条件，以免通过取截面丢失模型中的反例。
-/
namespace YesMetaZFC.SetTheory.Shallow
open Definitional.Project
universe u uA uB uC
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
variable {A B C F G H X Y U V a b : M.Domain} {s t : Set (Point.{u,uA} A)}
  {p q : Point.{u,uA} A} {f : Point.{u,uA} A → Point.{u,uB} B} {g : Point.{u,uB} B → Point.{u,uC} C}

/-- 图的解释保留真实的函数图证据。复合后可以换成定义上不同的原生函数。 -/
structure Maps (I : 𝒞.Interpretation M) (F : M.Domain) (f : Point.{u,uA} A → Point.{u,uB} B) : Prop where
  graph : M.IsSetFunctionFromTo I F A B
  value : act graph = f

/-- 在值项下保留实际的点与其成员证据。 -/
structure AtPoint (a : M.Domain) (p : Point.{u,uA} A) : Prop where
  mem : M.mem a A
  value : pt mem = p

theorem map_l (h : M.IsSetFunctionFromTo I F A B) : Maps I F (act.{u,uA,uB} h) := ⟨h, rfl⟩

theorem at_l (h : M.mem a A) : AtPoint a (pt.{u,uA} h) := ⟨h, rfl⟩

theorem Maps.comp_l (v : Maps I G g) (u : Maps I F f) (h : M.IsSetFunctionFromTo I H A C)
    (e : Comp_d I H G F A) : Maps I H (g ∘ f) := by
  refine ⟨h, ?_⟩
  rw [← u.value, ← v.value]
  exact Shallow.comp_l u.graph v.graph h e

theorem Maps.at_l (u : Maps I F f) (x : AtPoint a p) (e : M.PairMember I a b F) :
    AtPoint b (f p) := by
  have hb := u.graph.output_mem_of_pairMember e
  refine ⟨hb, ?_⟩
  rw [← u.value, ← x.value]
  exact ((edge_l u.graph x.mem hb).mp e).symm

theorem identity_l (h : M.IsSetFunctionFromTo I F A A) (e : Identity_d I F A) :
    Maps I F (@id (Point.{u,uA} A)) := by
  refine ⟨h, ?_⟩
  funext p
  obtain ⟨x,hx,rfl⟩ := pt_cases_l p
  exact (edge_l h hx hx).mp ((e x x).mpr ⟨hx,rfl⟩)

theorem constant_l {c} {v : Point.{u,uB} B} (y : AtPoint c v) (h : M.IsSetFunctionFromTo I F A B)
    (e : Constant_d I F A c) : Maps I F (fun _ : Point.{u,uA} A => v) := by
  refine ⟨h, ?_⟩
  funext p
  obtain ⟨x,hx,rfl⟩ := pt_cases_l p
  exact ((edge_l h hx y.mem).mp ((e x c).mpr ⟨hx,rfl⟩)).trans y.value

theorem Maps.inj_l (u : Maps I F f) : M.IsSetInjective I F ↔ Function.Injective f := by
  rw [← u.value]
  exact Shallow.inj_l u.graph

theorem Maps.surj_l (u : Maps I F f) :
    M.IsSetSurjectiveOnto I F A B ↔ Function.Surjective f := by
  rw [← u.value]
  exact Shallow.surj_l u.graph

theorem AtPoint.eq_l (x : AtPoint a p) (y : AtPoint b q) : a = b ↔ p = q := by
  rw [← x.value, ← y.value]
  exact (pt_eq_l x.mem y.mem).symm

/-- X 恰好表示 s。保留 X ⊆ A，避免丢掉载体之外的元素。 -/
structure Reads (X : M.Domain) (s : Set (Point.{u,uA} A)) : Prop where
  sub : M.MemberSubset X A
  mem : ∀ x (hx : M.mem x A), M.mem x X ↔ pt hx ∈ s

def asPredicate {α : Type u} (s : Set α) : α → Prop := fun x => x ∈ s

def elements (A X : M.Domain) : Set (Point.{u,uA} A) :=
  {p | ∃ x, p.val x ∧ M.mem x X}

theorem elements_l (hx : M.MemberSubset X A) : Reads X (elements A X) := by
  refine ⟨hx, fun x _ => ?_⟩
  change M.mem x X ↔ ∃ y, y = x ∧ M.mem y X
  simp only [exists_eq_left]

theorem univ_l (A : M.Domain) : Reads A (Set.univ : Set (Point.{u,uA} A)) :=
  ⟨fun _ h => h, fun _ h => ⟨fun _ => Set.mem_univ _, fun _ => h⟩⟩

theorem empty_l (A : M.Domain) (e : Empty_d X) : Reads X (∅ : Set (Point.{u,uA} A)) :=
  ⟨fun x h => (e x h).elim, fun x _ => ⟨fun h => (e x h).elim, fun h => False.elim h⟩⟩

theorem singleton_l (x : AtPoint a p) (e : M.IsSingletonOf X a) :
    Reads X ({p} : Set (Point.{u,uA} A)) := by
  refine ⟨fun y hy => (e y).mp hy ▸ x.mem, fun y h => ?_⟩
  exact (e y).trans ((at_l h).eq_l x)

theorem Reads.inter_l (r : Reads X s) (q : Reads Y t) (e : Inter_d U X Y) :
    Reads U (s ∩ t) :=
  ⟨fun x h => r.sub x ((e x).mp h).1,
    fun x h => (e x).trans (and_congr (r.mem x h) (q.mem x h))⟩

theorem Reads.diff_l (r : Reads X s) (q : Reads Y t) (e : Diff_d U X Y) :
    Reads U (s \ t) :=
  ⟨fun x h => r.sub x ((e x).mp h).1,
    fun x h => (e x).trans (and_congr (r.mem x h) (not_congr (q.mem x h)))⟩

theorem Reads.union_l (r : Reads X s) (q : Reads Y t) (e : M.IsUnionOfTwo U X Y) :
    Reads U (s ∪ t) :=
  ⟨fun x h => ((e x).mp h).elim (r.sub x) (q.sub x),
    fun x h => (e x).trans (or_congr (r.mem x h) (q.mem x h))⟩

theorem Reads.compl_l (r : Reads X s) (e : Diff_d U A X) : Reads U sᶜ := by
  refine ⟨fun x h => ((e x).mp h).1, fun x h => ?_⟩
  exact (e x).trans ((and_iff_right h).trans (not_congr (r.mem x h)))

theorem carrier_nonempty_l (A : M.Domain) : Nonempty_d A ↔ Nonempty (Point.{u,uA} A) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨pt hx⟩
  · rintro ⟨p⟩
    obtain ⟨x, hx, _⟩ := pt_cases_l p
    exact ⟨x, hx⟩

theorem prop_eq_l {p q r s : Prop} (h : p ↔ r) (k : q ↔ s) :
    (p ↔ q) ↔ (r = s) :=
  (iff_congr h k).trans ⟨propext, Iff.of_eq⟩

theorem Reads.image_l (v : Maps I F f) (r : Reads X s)
    (e : Image_d I U F X) : Reads U (f '' s) := by
  rw [← v.value]
  have h := v.graph
  constructor
  · intro y hy
    obtain ⟨_, _, xy⟩ := (e y).mp hy
    exact h.output_mem_of_pairMember xy
  intro y hy
  rw [e y]
  constructor
  · rintro ⟨x, hx, xy⟩
    have a := r.sub x hx
    exact ⟨pt a, (r.mem x a).mp hx, (edge_l h a hy).mp xy⟩
  · rintro ⟨p, hp, eq⟩
    obtain ⟨x, a, rfl⟩ := pt_cases_l p
    exact ⟨x, (r.mem x a).mpr hp, (edge_l h a hy).mpr eq⟩

theorem Reads.preimage_l {w : Set (Point.{u,uB} B)} (v : Maps I F f) (r : Reads Y w)
    (e : Preimage_d I U F Y) : Reads U (f ⁻¹' w) := by
  constructor
  · intro x hx
    obtain ⟨_, _, xy⟩ := (e x).mp hx
    exact v.graph.input_mem_of_pairMember xy
  intro x hx
  rw [e x, Set.mem_preimage]
  constructor
  · rintro ⟨y, hy, xy⟩
    rw [← (v.at_l (at_l hx) xy).value]
    exact (r.mem y _).mp hy
  · intro h
    obtain ⟨y, hy, xy⟩ := v.graph.2.2 x hx
    rw [← (v.at_l (at_l hx) xy).value] at h
    exact ⟨y, (r.mem y hy).mpr h, xy⟩

theorem Reads.range_l (v : Maps I F f) (e : Image_d I U F A) : Reads U (Set.range f) := by
  rw [← Set.image_univ]
  exact Reads.image_l v (univ_l A) e

theorem Reads.mem_l (r : Reads X s) (x : AtPoint a p) : M.mem a X ↔ p ∈ s := by
  rw [← x.value]
  exact r.mem a x.mem

theorem Reads.nonempty_l (r : Reads X s) : Nonempty_d X ↔ s.Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, (r.mem x (r.sub x hx)).mp hx⟩
  · rintro ⟨p, hp⟩
    obtain ⟨x, h, rfl⟩ := pt_cases_l p
    exact ⟨x, (r.mem x h).mpr hp⟩

theorem Reads.subset_l (r : Reads X s) (q : Reads Y t) :
    M.MemberSubset X Y ↔ s ⊆ t := by
  constructor
  · intro h p hp
    obtain ⟨x, a, rfl⟩ := pt_cases_l p
    exact (q.mem x a).mp (h x ((r.mem x a).mpr hp))
  · intro h x hx
    have a := r.sub x hx
    exact (q.mem x a).mpr (h ((r.mem x a).mp hx))

theorem Reads.disjoint_l (r : Reads X s) (q : Reads Y t) :
    M.IsDisjoint X Y ↔ Disjoint s t := by
  rw [Set.disjoint_left]
  constructor
  · intro h p hp hq
    obtain ⟨x, a, rfl⟩ := pt_cases_l p
    exact h x ⟨(r.mem x a).mpr hp, (q.mem x a).mpr hq⟩
  · rintro h x ⟨hx, hy⟩
    have a := r.sub x hx
    exact h ((r.mem x a).mp hx) ((q.mem x a).mp hy)

theorem Reads.eq_l (r : Reads X s) (q : Reads Y t) (hE : Extensional M) :
    X = Y ↔ s = t := by
  rw [Set.Subset.antisymm_iff, ← r.subset_l q, ← q.subset_l r]
  constructor
  · rintro rfl
    exact ⟨fun _ h => h, fun _ h => h⟩
  · exact fun ⟨h, k⟩ => hE.eq_of_same_members _ _ fun x => ⟨h x, k x⟩

/-- 量词的两侧遍历同一个载体。逐点证明允许在参数中使用任意给定的点。 -/
theorem forall_point_l {P : Point.{u,uA} A → Prop} {Q : M.Domain → Prop}
    (h : ∀ p x, AtPoint x p → (Q x ↔ P p)) :
    (∀ x, M.mem x A → Q x) ↔ ∀ p, P p := by
  constructor
  · intro g p
    obtain ⟨x, hx, rfl⟩ := pt_cases_l p
    exact (h _ _ (at_l hx)).mp (g x hx)
  · exact fun g x hx => (h _ _ (at_l hx)).mpr (g _)

theorem exists_point_l {P : Point.{u,uA} A → Prop} {Q : M.Domain → Prop}
    (h : ∀ p x, AtPoint x p → (Q x ↔ P p)) :
    (∃ x, M.mem x A ∧ Q x) ↔ ∃ p, P p := by
  constructor
  · rintro ⟨x, hx, g⟩
    exact ⟨_, (h _ _ (at_l hx)).mp g⟩
  · rintro ⟨p, g⟩
    obtain ⟨x, hx, rfl⟩ := pt_cases_l p
    exact ⟨x, hx, (h _ _ (at_l hx)).mpr g⟩

/-- 依赖绑定变量的函数值在原量词之内获得，不能在外面统一选取。 -/
theorem Maps.value_l (u : Maps I F f) (x : AtPoint a p) {P : Prop} {Q : M.Domain → Prop}
    (h : ∀ b, M.PairMember I a b F → (Q b ↔ P)) :
    (∃ b, M.PairMember I a b F ∧ Q b) ↔ P := by
  constructor
  · rintro ⟨b, e, q⟩
    exact (h b e).mp q
  · intro g
    obtain ⟨b, _, e⟩ := u.graph.2.2 a x.mem
    exact ⟨b, e, (h b e).mpr g⟩

theorem Reads.same_l (r : Reads X s) (h : Y = X) : Reads Y s := h.symm ▸ r

theorem Maps.same_l (v : Maps I F f) (h : G = F) : Maps I G f := h.symm ▸ v

end YesMetaZFC.SetTheory.Shallow

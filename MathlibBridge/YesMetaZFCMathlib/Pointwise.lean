import YesMetaZFCMathlib.Order
import YesMetaZFC.SetTheory.Shallow.Selection

/-! # 逐点存在式的内化
读法证明在点上等价，分离或选择另需公式给出的内部可表示性证明。
-/
namespace YesMetaZFC.SetTheory.Shallow
open Definitional.Project
universe u v w
variable {M : Structure.{u}} {C : OrderedPairConvention} {A B R W : M.Domain}

/-- 对每个 x 优先令它属于所求集合。若这不满足规格，原生见证保证不属于就能满足。 -/
theorem separate_iff_l {P : Point.{u,v} A → Prop → Prop} {Q : M.Domain → Prop → Prop}
    (read : ∀ (t : Prop) p x, AtPoint x p → (Q x t ↔ P p t))
    (rep : ∃ S, ∀ x, M.mem x S ↔ M.mem x A ∧ Q x (M.mem x A)) :
    (∃ S, M.MemberSubset S A ∧ ∀ x, M.mem x A → Q x (M.mem x S)) ↔
      ∃ s : Set (Point.{u,v} A), ∀ p, P p (p ∈ s) := by
  constructor
  · rintro ⟨S,h,e⟩
    refine ⟨elements A S,fun p => ?_⟩
    obtain ⟨x,hx,rfl⟩ := pt_cases_l p
    rw [← (elements_l.{u,v} h).mem x hx]
    exact (read _ _ x (at_l hx)).mp (e x hx)
  · rintro ⟨s,g⟩
    obtain ⟨S,r⟩ := rep
    refine ⟨S,fun x hx => ((r x).mp hx).1,fun x hx => ?_⟩
    by_cases h : M.mem x S
    · rw [propext (iff_of_true h hx)]
      exact ((r x).mp h).2
    have a := (read _ _ x (at_l hx)).mpr (g _)
    have e : pt hx ∉ s := fun hs =>
      h ((r x).mpr ⟨hx,propext (iff_of_true hs hx) ▸ a⟩)
    exact propext (iff_of_false e h) ▸ a

theorem pred_separate_l {P : Point.{u,v} A → Prop → Prop} {Q : M.Domain → Prop → Prop}
    (read : ∀ (t : Prop) p x, AtPoint x p → (Q x t ↔ P p t))
    (rep : ∃ S, ∀ x, M.mem x S ↔ M.mem x A ∧ Q x (M.mem x A)) :
    (∃ S, M.MemberSubset S A ∧ ∀ x, M.mem x A → Q x (M.mem x S)) ↔
      ∃ s : Point.{u,v} A → Prop, ∀ p, P p (s p) :=
  (separate_iff_l read rep).trans ⟨fun ⟨s,h⟩ => ⟨s.Mem,h⟩,fun ⟨s,h⟩ => ⟨Set.ofPred s,h⟩⟩

def Represents (I : C.Interpretation M) (A B : M.Domain) (Q : M.Domain → M.Domain → Prop) :=
  ∃ D, Rel_d I D A B ∧ ∀ x, M.mem x A → ∀ y, M.mem y B → (M.PairMember I x y D ↔ Q x y)

theorem restrict_l {I : C.Interpretation M} {Q : M.Domain → M.Domain → Prop}
    (w : M.IsUnionOfTwo W A B) (h : M.IsSetRelationOn I R W)
    (r : ∀ x y, M.PairMember I x y R ↔ M.mem x W ∧ M.mem y W ∧ M.mem x A ∧ M.mem y B ∧ Q x y) :
    Represents I A B Q := by
  refine ⟨R,⟨h.1,fun x y xy => ?_⟩,fun x hx y hy => ?_⟩
  · have k := ((r x y).mp xy).2.2
    exact ⟨k.1,k.2.1⟩
  · exact (r x y).trans ⟨fun g => g.2.2.2.2,
      fun g => ⟨(w x).mpr (.inl hx),(w y).mpr (.inr hy),hx,hy,g⟩⟩

open InnerModel

theorem restrict0_l (k : M.Models KP) {D : M.Domain} {Q : M.Domain → M.Domain → Prop}
    (h : ∀ p, M.mem p D ↔ ∃ x, M.mem x A ∧ ∃ y, M.mem y B ∧ KPair_d M p x y)
    (r : ∀ p, M.mem p R ↔ M.mem p D ∧
      ∃ x, M.mem x A ∧ ∃ y, M.mem y B ∧ KPair_d M p x y ∧ Q x y) :
    Represents (kp_pair_l k) A B Q := by
  refine ⟨R,⟨?_,?_⟩,fun x hx y hy => ⟨?_,?_⟩⟩
  · intro p hp
    obtain ⟨x,_,y,_,e⟩ := (h p).mp ((r p).mp hp).1
    exact ⟨x,y,e⟩
  · rintro x y ⟨p,hp,t⟩
    obtain ⟨_,hx,_,hy,e⟩ := (h p).mp ((r p).mp t).1
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M hp e
    exact ⟨hx,hy⟩
  · rintro ⟨p,hp,t⟩
    obtain ⟨_,_,_,_,_,e,v⟩ := (r p).mp t
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M hp e
    exact v
  · intro q
    obtain ⟨p,hp⟩ := (kp_pair_l k).total x y
    exact ⟨p,hp,(r p).mpr ⟨(h p).mpr ⟨x,hx,y,hy,hp⟩,x,hx,y,hy,hp,q⟩⟩

theorem Maps.bounded_value_l {I : C.Interpretation M} {F a : M.Domain} {p : Point.{u,v} A}
    {f : Point.{u,v} A → Point.{u,w} B} (g : Maps I F f) (x : AtPoint a p)
    {P : Prop} {Q : M.Domain → Prop} (h : ∀ b, M.PairMember I a b F → (Q b ↔ P)) :
    (∃ b, M.mem b B ∧ M.PairMember I a b F ∧ Q b) ↔ P := by
  exact (exists_congr fun b => ⟨fun t => t.2,
    fun t => ⟨g.graph.output_mem_of_pairMember t.1,t⟩⟩).trans (g.value_l x h)

theorem existing_l {I : C.Interpretation M} {r : Point.{u,v} A → Point.{u,w} B → Prop}
    (h : Relates I R r) : Represents I A B (fun x y => M.PairMember I x y R) :=
  ⟨R,h.graph,fun _ _ _ _ => Iff.rfl⟩

/-- 唯一存在时，满足该二元规格的整个集合关系就是函数图。 -/
theorem graph_iff_l (I : C.Interpretation M)
    {P : Point.{u,v} A → Point.{u,w} B → Prop} {Q : M.Domain → M.Domain → Prop}
    (read : ∀ p x, AtPoint x p → ∀ q y, AtPoint y q → (Q x y ↔ P p q))
    (rep : Represents I A B Q) :
    (∃ F, M.IsSetFunctionFromTo I F A B ∧
      ∀ x, M.mem x A → ∀ y, M.mem y B → (Q x y ↔ M.PairMember I x y F)) ↔
      ∃ g : Point.{u,v} A → Point.{u,w} B, ∀ p q, P p q ↔ g p = q := by
  constructor
  · rintro ⟨F,f,e⟩
    refine ⟨act f,fun p q => ?_⟩
    obtain ⟨x,hx,rfl⟩ := pt_cases_l p
    obtain ⟨y,hy,rfl⟩ := pt_cases_l q
    exact (read _ x (at_l hx) _ y (at_l hy)).symm.trans ((e x hx y hy).trans (edge_l f hx hy))
  · rintro ⟨g,e⟩
    obtain ⟨D,h,d⟩ := rep
    have iffG x (hx : M.mem x A) y (hy : M.mem y B) : M.PairMember I x y D ↔ g (pt hx) = pt hy :=
      (d x hx y hy).trans ((read _ x (at_l hx) _ y (at_l hy)).trans (e _ _))
    have t x (hx : M.mem x A) : ∃ y, M.mem y B ∧ M.PairMember I x y D := by
      obtain ⟨y,hy,v⟩ := pt_cases_l (g (pt hx))
      exact ⟨y,hy,(iffG x hx y hy).mpr v⟩
    refine ⟨D,⟨⟨h.1,?_⟩,fun x => ⟨?_,?_⟩,t⟩,fun x hx y hy => (d x hx y hy).symm⟩
    · intro x y z xy xz
      obtain ⟨hx,hy⟩ := h.2 x y xy
      have hz := (h.2 x z xz).2
      exact (pt_eq_l hy hz).mp (((iffG x hx y hy).mp xy).symm.trans ((iffG x hx z hz).mp xz))
    · intro hx
      obtain ⟨y,_,xy⟩ := t x hx
      exact ⟨y,xy⟩
    · exact fun ⟨y,e⟩ => (h.2 x y e).1

theorem graph_eq_l {α : Type u} {β : Type v} (r : α → β → Prop) :
    (∃ g : α → β, ∀ x y, r x y ↔ g x = y) ↔ ∃ g : α → β, r = (g · = ·) :=
  ⟨fun ⟨g,h⟩ => ⟨g,funext fun x => funext fun y => propext (h x y)⟩,
    fun ⟨g,h⟩ => ⟨g,fun x y => Iff.of_eq (congrFun (congrFun h x) y)⟩⟩

theorem symm_graph_l {α : Type u} (r : α → α → Prop) :
    ((∃ g : α → α, ∀ x y, r x y ↔ g x = y) ∧ (∀ x y, r x y → r y x)) ↔
      ∃ g : α → α, Function.Involutive g ∧ ∀ x y, r x y ↔ g x = y := by
  constructor
  · rintro ⟨⟨g,h⟩,s⟩
    exact ⟨g,fun x => (h _ _).mp (s _ _ ((h x _).mpr rfl)),h⟩
  · rintro ⟨g,i,h⟩
    exact ⟨⟨g,h⟩,fun x y e => (h y x).mpr (i.eq_iff.mp ((h x y).mp e)).symm⟩

theorem symm_graph_eq_l {α : Type u} (r : α → α → Prop) :
    ((∃ g : α → α, ∀ x y, r x y ↔ g x = y) ∧ (∀ x y, r x y → r y x)) ↔
      ∃ g : α → α, Function.Involutive g ∧ r = (g · = ·) := by
  rw [symm_graph_l]
  exact exists_congr fun g => and_congr_right fun _ =>
    ⟨fun h => funext fun x => funext fun y => propext (h x y),
     fun h x y => Iff.of_eq (congrFun (congrFun h x) y)⟩

theorem choose_iff_l (I : C.Interpretation M)
    {P : Point.{u,v} A → Point.{u,w} B → Prop} {Q : M.Domain → M.Domain → Prop}
    (read : ∀ p x, AtPoint x p → ∀ q y, AtPoint y q → (Q x y ↔ P p q))
    (select : ∀ D, (∀ x, M.mem x A → ∀ y, M.mem y B → (M.PairMember I x y D ↔ Q x y)) →
      (∀ x, M.mem x A → ∃ y, M.mem y B ∧ M.PairMember I x y D) →
      ∃ F, M.IsSetFunctionFromTo I F A B ∧ ∀ x y, M.PairMember I x y F → M.PairMember I x y D)
    (rep : Represents I A B Q) :
    (∃ F, M.IsSetFunctionFromTo I F A B ∧
      ∀ x, M.mem x A → ∀ y, M.mem y B → M.PairMember I x y F → Q x y) ↔
      ∃ g : Point.{u,v} A → Point.{u,w} B, ∀ p, P p (g p) := by
  constructor
  · rintro ⟨F,f,e⟩
    refine ⟨act f,fun p => ?_⟩
    obtain ⟨x,hx,rfl⟩ := pt_cases_l p
    obtain ⟨y,hy,h⟩ := f.2.2 x hx
    exact (read _ x (at_l hx) _ y ((map_l.{u,v,w} f).at_l (at_l hx) h)).mp (e x hx y hy h)
  · rintro ⟨g,e⟩
    obtain ⟨D,_,d⟩ := rep
    have total x (hx : M.mem x A) : ∃ y, M.mem y B ∧ M.PairMember I x y D := by
      obtain ⟨y,hy,v⟩ := pt_cases_l (g (pt hx))
      exact ⟨y,hy,(d x hx y hy).mpr ((read _ x (at_l hx) _ y ⟨hy,v.symm⟩).mpr (e _))⟩
    obtain ⟨F,f,h⟩ := select D d total
    exact ⟨F,f,fun x hx y hy xy => (d x hx y hy).mp (h x y xy)⟩

theorem arbitrary_l (I : C.Interpretation M) (z : M.Models ZFC)
    {P : Point.{u,v} A → Point.{u,w} B → Prop} {Q : M.Domain → M.Domain → Prop}
    (read : ∀ p x, AtPoint x p → ∀ q y, AtPoint y q → (Q x y ↔ P p q))
    (rep : Represents I A B Q) :
    (∃ F, M.IsSetFunctionFromTo I F A B ∧
      ∀ x, M.mem x A → ∀ y, M.mem y B → M.PairMember I x y F → Q x y) ↔
      ∃ g : Point.{u,v} A → Point.{u,w} B, ∀ p, P p (g p) :=
  choose_iff_l I read (fun _ _ => ZFC.uniformize_l I z) rep

theorem prefer_iff_l (k : M.Models KP)
    {P : Point.{u,v} A → Point.{u,w} B → Prop} {Q : M.Domain → M.Domain → Prop}
    (read : ∀ p x, AtPoint x p → ∀ q y, AtPoint y q → (Q x y ↔ P p q))
    (one : ∀ p q r, P p q → P p r → q = r ∨ ∀ t, P p t) (rep : Represents (kp_pair_l k) A B Q) :
    (∃ F, M.IsSetFunctionFromTo (kp_pair_l k) F A B ∧ ∀ x, M.mem x A → ∀ y, M.mem y B →
      M.PairMember (kp_pair_l k) x y F → Q x y) ↔ ∃ g : Point.{u,v} A → Point.{u,w} B, ∀ p, P p (g p) := by
  refine choose_iff_l (kp_pair_l k) read (fun D d total => prefer_l k total ?_) rep
  intro x hx y hy z hz xy xz
  have row b (hb : M.mem b B) := (d x hx b hb).trans (read _ x (at_l hx) _ b (at_l hb))
  rcases one _ _ _ ((row y hy).mp xy) ((row z hz).mp xz) with eq | all
  · exact .inl ((pt_eq_l hy hz).mp eq)
  exact .inr fun b hb => (row b hb).mpr (all _)

theorem descend_one_l {α : Type u} {β : Type v} {γ : Type w} (g : α → γ) (f : α → β) :
    ∀ y b c, (∀ x, f x = y → g x = b) → (∀ x, f x = y → g x = c) →
      b = c ∨ ∀ z x, f x = y → g x = z := by
  intro y b c h l
  by_cases e : ∃ x, f x = y
  · obtain ⟨x,hx⟩ := e
    exact .inl ((h x hx).symm.trans (l x hx))
  exact .inr fun _ x hx => (e ⟨x,hx⟩).elim

/-- 逐点规格已经单值时，直接使用该关系，免去选择公理。 -/
theorem single_l (I : C.Interpretation M)
    {P : Point.{u,v} A → Point.{u,w} B → Prop} {Q : M.Domain → M.Domain → Prop}
    (read : ∀ p x, AtPoint x p → ∀ q y, AtPoint y q → (Q x y ↔ P p q))
    (one : ∀ p q r, P p q → P p r → q = r) (rep : Represents I A B Q) :
    (∃ F, M.IsSetFunctionFromTo I F A B ∧
      ∀ x, M.mem x A → ∀ y, M.mem y B → M.PairMember I x y F → Q x y) ↔
      ∃ g : Point.{u,v} A → Point.{u,w} B, ∀ p, P p (g p) := by
  constructor
  · rintro ⟨F,f,e⟩
    refine ⟨act f,fun p => ?_⟩
    obtain ⟨x,hx,rfl⟩ := pt_cases_l p
    obtain ⟨y,hy,h⟩ := f.2.2 x hx
    exact (read _ x (at_l hx) _ y ((map_l.{u,v,w} f).at_l (at_l hx) h)).mp (e x hx y hy h)
  · rintro ⟨g,e⟩
    obtain ⟨F,f,h⟩ := (graph_iff_l I read rep).mpr ⟨g,
      fun p q => ⟨one p _ q (e p), fun eq => eq ▸ e p⟩⟩
    exact ⟨F,f,fun x hx y hy => (h x hx y hy).mpr⟩

theorem unique_l {α : Type u} {β : Type v} {P : α → β → Prop} (h : ∀ p, ∃! q, P p q) :
    ∀ p q r, P p q → P p r → q = r := fun p _ _ => (h p).unique

theorem output_l {f : Point.{u,v} A → Point.{u,w} B} {Q : M.Domain → M.Domain → Prop}
    (_ : ∀ p x, AtPoint x p → ∀ q y, AtPoint y q → (Q x y ↔ q = f p)) :
    ∀ p q r, q = f p → r = f p → q = r := fun _ _ _ a b => a.trans b.symm

theorem input_l {f : Point.{u,v} A → Point.{u,w} B} {Q : M.Domain → M.Domain → Prop}
    (_ : ∀ p x, AtPoint x p → ∀ q y, AtPoint y q → (Q x y ↔ f p = q)) :
    ∀ p q r, f p = q → f p = r → q = r := fun _ _ _ a b => a.symm.trans b

theorem descend_l {α : Type u} {β : Type v} {γ : Type w} (g : α → γ) (f : α → β) :
    (∃ h : β → γ, ∀ y x, f x = y → g x = h y) ↔ ∃ h, g = h ∘ f :=
  ⟨fun ⟨h,e⟩ => ⟨h,funext fun x => e _ x rfl⟩,
    fun ⟨h,e⟩ => ⟨h,by rintro _ x rfl; exact congrFun e x⟩⟩

theorem factor_l {α : Type u} {β : Type v} {γ : Type w} (f : α → γ) (g : β → γ) :
    (∃ h : α → β, ∀ x, f x = g (h x)) ↔ ∃ h, f = g ∘ h :=
  ⟨fun ⟨h,e⟩ => ⟨h,funext e⟩,fun ⟨h,e⟩ => ⟨h,congrFun e⟩⟩

section
variable {α : Type u} {β : Type v} (d r : α → β → Prop)

/-- 同一上界 β 的各个内部纤维允许为空。截面的存在性由原定理给出。 -/
def fiber (x : α) := {y // d x y}
def onFiber (x : α) (y : fiber d x) : Prop := r x y.val

theorem fiber_some_l (x : α) :
    (∃ y, d x y ∧ r x y) ↔ ∃ y, onFiber d r x y :=
  ⟨fun ⟨y,h,e⟩ => ⟨⟨y,h⟩,e⟩,fun ⟨y,e⟩ => ⟨y.val,y.property,e⟩⟩

theorem fiber_all_l (x : α) :
    (∀ y, d x y → r x y) ↔ ∀ y, onFiber d r x y :=
  ⟨fun h y => h y.val y.property,fun h y e => h ⟨y,e⟩⟩

theorem section_l :
    (∃ g : α → β, ∀ x, d x (g x) ∧ r x (g x)) ↔
      ∃ g : (x : α) → fiber d x, ∀ x, onFiber d r x (g x) :=
  ⟨fun ⟨g,h⟩ => ⟨fun x => ⟨g x,(h x).1⟩, fun x => (h x).2⟩,
    fun ⟨g,h⟩ => ⟨fun x => (g x).val,fun x => ⟨(g x).property,h x⟩⟩⟩

end
end YesMetaZFC.SetTheory.Shallow

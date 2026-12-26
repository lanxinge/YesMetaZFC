import YesMetaZFC.SetTheory.Shallow.Order
import YesMetaZFCMathlib.Equiv
import Mathlib.Order.Hom.Basic

/-! # 图解释的原生预序与偏序
实例按证明显式构造并传给原生定理。同一底集上可同时使用多张关系图。
-/
namespace YesMetaZFC.SetTheory.Shallow
open Definitional.Project
universe u uA uB uC
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
variable {A B R a b : M.Domain} {p : Point.{u,uA} A} {q : Point.{u,uB} B}

def relate (I : 𝒞.Interpretation M) (R A B : M.Domain) (p : Point.{u,uA} A) (q : Point.{u,uB} B) : Prop :=
  ∃ x y, p.val x ∧ q.val y ∧ M.PairMember I x y R

structure Relates (I : 𝒞.Interpretation M) (R : M.Domain) (r : Point.{u,uA} A → Point.{u,uB} B → Prop) : Prop where
  graph : Rel_d I R A B
  value : relate I R A B = r

theorem relation_l (h : Rel_d I R A B) : Relates I R (relate.{u,uA,uB} I R A B) := ⟨h, rfl⟩

theorem Relates.edge_l {r : Point.{u,uA} A → Point.{u,uB} B → Prop} (v : Relates I R r)
    (x : AtPoint a p) (y : AtPoint b q) : M.PairMember I a b R ↔ r p q := by
  rw [← v.value, ← x.value, ← y.value]
  change _ ↔ ∃ i j, i = a ∧ j = b ∧ M.PairMember I i j R
  exact ⟨fun e => ⟨a,b,rfl,rfl,e⟩, by rintro ⟨_,_,rfl,rfl,e⟩; exact e⟩

theorem pre_rel_l (h : Pre_d I R A) : Relates I R (relate.{u,uA,uB} I R A A) := relation_l h.1
theorem part_rel_l (h : Part_d I R A) : Relates I R (relate.{u,uA,uB} I R A A) := pre_rel_l h.1

@[instance_reducible] def preOrder (h : Pre_d I R A) : Preorder (Point.{u,uA} A) where
  le := relate I R A A
  lt x y := relate I R A A x y ∧ ¬ relate I R A A y x
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl x := by
    obtain ⟨a, ha, rfl⟩ := pt_cases_l x
    exact ((pre_rel_l h).edge_l (at_l ha) (at_l ha)).mp (h.2.1 a ha)
  le_trans x y z := by
    obtain ⟨a, ha, rfl⟩ := pt_cases_l x
    obtain ⟨b, hb, rfl⟩ := pt_cases_l y
    obtain ⟨c, hc, rfl⟩ := pt_cases_l z
    have r := pre_rel_l h
    exact fun ab bc => (r.edge_l (at_l ha) (at_l hc)).mp <|
      h.2.2 a ha b hb c hc ((r.edge_l (at_l ha) (at_l hb)).mpr ab)
        ((r.edge_l (at_l hb) (at_l hc)).mpr bc)

@[instance_reducible] def partOrder (h : Part_d I R A) : PartialOrder (Point.{u,uA} A) where
  toPreorder := preOrder h.1
  le_antisymm x y := by
    obtain ⟨a, ha, rfl⟩ := pt_cases_l x
    obtain ⟨b, hb, rfl⟩ := pt_cases_l y
    have r := part_rel_l h
    exact fun ab ba => (pt_eq_l ha hb).mpr <| h.2 a ha b hb
      ((r.edge_l (at_l ha) (at_l hb)).mpr ab) ((r.edge_l (at_l hb) (at_l ha)).mpr ba)

/-- 即使只有 LE，关系也只比较指定载体中的点。 -/
@[instance_reducible] def leInst (r : Point.{u,uA} A → Point.{u,uA} A → Prop) : LE (Point.{u,uA} A) := ⟨r⟩

variable {F S : M.Domain} {r : Point.{u,uA} A → Point.{u,uA} A → Prop} {s : Point.{u,uB} B → Point.{u,uB} B → Prop}

private theorem preserve_l (f : M.IsSetFunctionFromTo I F A B) (p : Preserves_d I F R S)
    (u : Relates I R r) (v : Relates I S s) (x y : Point.{u,uA} A) :
    r x y → s (act f x) (act f y) := by
  obtain ⟨a,ha,rfl⟩ := pt_cases_l x
  obtain ⟨b,hb,rfl⟩ := pt_cases_l y
  obtain ⟨c,_,ac⟩ := f.2.2 a ha
  obtain ⟨d,_,bd⟩ := f.2.2 b hb
  exact fun h => (v.edge_l ((map_l f).at_l (at_l ha) ac) ((map_l f).at_l (at_l hb) bd)).mp
    (p a b c d ac bd ((u.edge_l (at_l ha) (at_l hb)).mpr h))

private theorem reflect_l (f : M.IsSetFunctionFromTo I F A B) (p : Reflects_d I F R S)
    (u : Relates I R r) (v : Relates I S s) (x y : Point.{u,uA} A) :
    s (act f x) (act f y) ↔ r x y := by
  obtain ⟨a,ha,rfl⟩ := pt_cases_l x
  obtain ⟨b,hb,rfl⟩ := pt_cases_l y
  obtain ⟨c,_,ac⟩ := f.2.2 a ha
  obtain ⟨d,_,bd⟩ := f.2.2 b hb
  exact (v.edge_l ((map_l f).at_l (at_l ha) ac) ((map_l f).at_l (at_l hb) bd)).symm.trans
    ((p a b c d ac bd).trans (u.edge_l (at_l ha) (at_l hb)))

def orderHom (f : M.IsSetFunctionFromTo I F A B) (p : Preserves_d I F R S)
    (u : Pre_d I R A) (v : Pre_d I S B) :
    @OrderHom (Point.{u,uA} A) (Point.{u,uB} B) (preOrder u) (preOrder v) :=
  @OrderHom.mk _ _ (preOrder u) (preOrder v) (act f)
    (fun {x y} => preserve_l f p (pre_rel_l u) (pre_rel_l v) x y)

def ordEmbedding (f : M.IsSetFunctionFromTo I F A B) (i : M.IsSetInjective I F)
    (p : Reflects_d I F R S) (u : Relates I R r) (v : Relates I S s) :
    @OrderEmbedding (Point.{u,uA} A) (Point.{u,uB} B) ⟨r⟩ ⟨s⟩ :=
  ⟨embedding f i, fun {x y} => reflect_l f p u v x y⟩

def ordIso (f : M.IsSetFunctionFromTo I F A B) (i : M.IsSetInjective I F)
    (t : M.IsSetSurjectiveOnto I F A B) (p : Reflects_d I F R S)
    (u : Relates I R r) (v : Relates I S s) :
    @OrderIso (Point.{u,uA} A) (Point.{u,uB} B) ⟨r⟩ ⟨s⟩ :=
  ⟨equivalence f i t, fun {x y} => reflect_l f p u v x y⟩

end YesMetaZFC.SetTheory.Shallow

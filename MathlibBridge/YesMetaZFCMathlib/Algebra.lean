import YesMetaZFCMathlib.Reading
import YesMetaZFC.SetTheory.Shallow.Algebra
import Mathlib.Algebra.Group.Basic

/-! # 给定二元运算图的代数结构

不在载体上安装全局实例。原生加法和乘法共享同一套图边、结合律和单位元证明。
-/
namespace YesMetaZFC.SetTheory.Shallow
open Definitional.Project
universe u uA uB uC
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
variable {A F G e a b c : M.Domain} {p q : Point.{u,uA} A} (f : Binary_d I F A)

private theorem binary_image_l (f : Binary_d I F A) (r : Eval₂_d I F a b c) :
    (fun z => ∃ x y, x = a ∧ y = b ∧ Eval₂_d I F x y z) = (fun z => z = c) := by
  funext z
  apply propext
  constructor
  · rintro ⟨_, _, rfl, rfl, xy⟩
    exact f.unique_l xy r
  · rintro rfl
    exact ⟨a, b, rfl, rfl, r⟩

def binary (f : Binary_d I F A) (p q : Point.{u,uA} A) : Point.{u,uA} A := by
  refine ⟨fun z => ∃ x y, p.val x ∧ q.val y ∧ Eval₂_d I F x y z, ?_⟩
  obtain ⟨a, ha, rfl⟩ := pt_cases_l p
  obtain ⟨b, hb, rfl⟩ := pt_cases_l q
  obtain ⟨c, hc, r⟩ := f.total_l ha hb
  exact ⟨c, hc, binary_image_l f r⟩

theorem binary_at_l (x : AtPoint a p) (y : AtPoint b q) (r : Eval₂_d I F a b c) :
    AtPoint c (binary f p q) := by
  rw [← x.value, ← y.value]
  exact ⟨f.out_l r, (Point.ext (binary_image_l f r)).symm⟩

include f in
theorem binary_value_l (x : AtPoint a p) (y : AtPoint b q) {P : Prop} {Q : M.Domain → Prop}
    (h : ∀ c, Eval₂_d I F a b c → (Q c ↔ P)) :
    (∃ c, Eval₂_d I F a b c ∧ Q c) ↔ P := by
  constructor
  · rintro ⟨c, r, g⟩
    exact (h c r).mp g
  · intro g
    obtain ⟨c, _, r⟩ := f.total_l x.mem y.mem
    exact ⟨c, r, (h c r).mpr g⟩

private theorem assoc_l (h : Assoc_d I F A) (p q r : Point.{u,uA} A) :
    binary f (binary f p q) r = binary f p (binary f q r) := by
  obtain ⟨x,hx,rfl⟩ := pt_cases_l p
  obtain ⟨y,hy,rfl⟩ := pt_cases_l q
  obtain ⟨z,hz,rfl⟩ := pt_cases_l r
  obtain ⟨a,b,c,xy,yz,az,xb⟩ := h x hx y hy z hz
  have l := binary_at_l f (binary_at_l f (at_l hx) (at_l hy) xy) (at_l hz) az
  have u := binary_at_l f (at_l hx) (binary_at_l f (at_l hy) (at_l hz) yz) xb
  exact (l.eq_l u).mp rfl

private theorem comm_l (h : Comm_d I F A) (p q : Point.{u,uA} A) : binary f p q = binary f q p := by
  obtain ⟨x,hx,rfl⟩ := pt_cases_l p
  obtain ⟨y,hy,rfl⟩ := pt_cases_l q
  obtain ⟨z,xy,yx⟩ := h x hx y hy
  exact ((binary_at_l f (at_l hx) (at_l hy) xy).eq_l
    (binary_at_l f (at_l hy) (at_l hx) yx)).mp rfl

private theorem unit_l (he : M.mem e A) (h : Unit_d I F A e) (p : Point.{u,uA} A) :
    binary f (pt he) p = p ∧ binary f p (pt he) = p := by
  obtain ⟨x,hx,rfl⟩ := pt_cases_l p
  exact ⟨(binary_at_l f (at_l he) (at_l hx) (h x hx).1).value.symm,
    (binary_at_l f (at_l hx) (at_l he) (h x hx).2).value.symm⟩

private theorem left_inv_l (he : M.mem e A) (g : M.IsSetFunctionFromTo I G A A)
    (h : LeftInv_d I F A e G) (p : Point.{u,uA} A) : binary f (act g p) p = pt he := by
  obtain ⟨x,hx,rfl⟩ := pt_cases_l p
  obtain ⟨y,_,xy⟩ := g.2.2 x hx
  exact (binary_at_l f ((map_l g).at_l (at_l hx) xy) (at_l hx) (h x hx y xy)).value.symm

@[to_additive (attr := instance_reducible)] def mulInst (f : Binary_d I F A) : Mul (Point.{u,uA} A) := ⟨binary f⟩

@[to_additive (attr := instance_reducible)] def semigroup (f : Binary_d I F A) (s : Assoc_d I F A) :
    Semigroup (Point.{u,uA} A) where
  mul := binary f
  mul_assoc := assoc_l f s

@[to_additive (attr := instance_reducible)] def commSemigroup (f : Binary_d I F A) (s : Assoc_d I F A) (t : Comm_d I F A) :
    CommSemigroup (Point.{u,uA} A) where
  toSemigroup := semigroup f s
  mul_comm := comm_l f t

@[to_additive (attr := instance_reducible)] def commMagma (f : Binary_d I F A) (t : Comm_d I F A) :
    CommMagma (Point.{u,uA} A) where
  mul := binary f
  mul_comm := comm_l f t

@[to_additive (attr := instance_reducible)] def mulOne (f : Binary_d I F A) (u : Unit_d I F A e) (he : M.mem e A) :
    MulOneClass (Point.{u,uA} A) where
  mul := binary f
  one := pt he
  one_mul x := (unit_l f he u x).1
  mul_one x := (unit_l f he u x).2

@[to_additive (attr := instance_reducible)] def monoid (f : Binary_d I F A) (s : Assoc_d I F A) (u : Unit_d I F A e)
    (he : M.mem e A) : Monoid (Point.{u,uA} A) where
  toMulOneClass := mulOne f u he
  mul_assoc := assoc_l f s

@[to_additive (attr := instance_reducible)] def commMonoid (f : Binary_d I F A) (s : Assoc_d I F A)
    (t : Comm_d I F A) (u : Unit_d I F A e) (he : M.mem e A) : CommMonoid (Point.{u,uA} A) where
  toMonoid := monoid f s u he
  mul_comm := comm_l f t

@[to_additive (attr := instance_reducible)] def groupInst (f : Binary_d I F A) (s : Assoc_d I F A)
    (u : Unit_d I F A e) (v : LeftInv_d I F A e G) (he : M.mem e A)
    (g : M.IsSetFunctionFromTo I G A A) : Group (Point.{u,uA} A) where
  toMonoid := monoid f s u he
  inv := act g
  inv_mul_cancel := left_inv_l f he g v

@[to_additive (attr := instance_reducible)] def commGroup (f : Binary_d I F A) (s : Assoc_d I F A)
    (t : Comm_d I F A) (u : Unit_d I F A e) (v : LeftInv_d I F A e G) (he : M.mem e A)
    (g : M.IsSetFunctionFromTo I G A A) : CommGroup (Point.{u,uA} A) where
  toGroup := groupInst f s u v he g
  mul_comm := comm_l f t

end YesMetaZFC.SetTheory.Shallow

import YesMetaZFC.SetTheory.Ideal.WeakWellFounded
import YesMetaZFC.Model.Forcing.Check.NamedPower
import YesMetaZFC.Model.Forcing.Extension.WeakOperations

/-! # 同一准备滤子下的共同幂集和有界值域函数 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Ideal Model.Forcing Model.Forcing.Internal
universe u v

/-- 弱地面的实际名称解释对任意迫后元素都构造出完整的内部幂集。 -/
theorem co_weak_extension_power_l {M : Structure.{u}} (kp : M.Models KP) (sep : Sep_schema_d M)
    (power : ∀ X, ∃ P, M.IsPowerSetOf P X) (wf : _root_.WellFounded M.mem)
    {Q R z b : M.Domain} (O : Cond_order_d M Q R z) {G : M.Domain → Prop}
    (g : Generic_d M Q R z G) (bg : G b) :
    let E := ext_structure_l (il_weak_names_l kp wf Q) G
    ∀ a : E.Domain, ∃ P, E.IsPowerSetOf P a := by
  let L := il_weak_names_l kp wf Q
  let E := ext_structure_l L G
  have empty : ∃ t, Name_d M Q t := by
    obtain ⟨t,ht⟩ := KP.exists_empty kp
    exact ⟨t,name_empty_l M (KP.exists_pair kp) Q t ht⟩
  let eval := ext_iff_l M wf (ground_setlike_l M) Q empty G
  change ∀ a : E.Domain, ∃ P, E.IsPowerSetOf P a
  intro a
  obtain ⟨s,sa⟩ := (eval a.val).mp a.property
  obtain_dep ⟨t,P,tP,read⟩ := val_powerset_name_l kp sep power wf O g bg sa
  let p : E.Domain := ⟨P,(eval P).mpr ⟨t,tP⟩⟩
  refine ⟨p,fun X => (read X.val).trans ⟨?_,?_⟩⟩
  · exact fun h x hx => h.2 x.val hx
  · intro h
    exact ⟨(eval X.val).mp X.property,fun x hx => h ⟨x,ext_transitive_l L G X.property hx⟩ hx⟩

/-- 只要大扩张的全部小集合子集能拉回，任意实际小幂集的同一个对象也是大幂集。 -/
theorem co_common_power_l {E : Structure.{u}} {F : Structure.{v}}
    (k : E.Domain → F.Domain) (ki : Function.Injective k)
    (kf : ∀ a x, F.mem x (k a) ↔ ∃ b, E.mem b a ∧ k b = x)
    {a p : E.Domain} (pow : E.IsPowerSetOf p a)
    (cover : ∀ X, F.MemberSubset X (k a) → ∃ Y, k Y = X) : F.IsPowerSetOf (k p) (k a) := by
  intro X
  constructor
  · intro h
    obtain ⟨Y,hY,rfl⟩ := (kf p X).mp h
    exact (image_subset_iff_l k ki kf).mpr ((pow Y).mp hY)
  · intro h
    obtain ⟨Y,rfl⟩ := cover X h
    exact (image_member_l k ki kf).mpr ((pow Y).mpr ((image_subset_iff_l k ki kf).mp h))

/-- 代表函数只要定义域和值域各落在一个小壳集合中，其图就受同一份双幂集界控制。 -/
theorem co_bounded_representatives_l {E : Structure.{u}} {F : Structure.{v}}
    (k : E.Domain → F.Domain) (ki : Function.Injective k)
    (kf : ∀ a x, F.mem x (k a) ↔ ∃ b, E.mem b a ∧ k b = x)
    (cover : ∀ a X, F.MemberSubset X (k a) → ∃ Y, k Y = X)
    (pair : ∀ x y, ∃ A, Pair_d E A x y)
    (union : ∀ A, ∃ B, E.IsUnionOf B A) (power : ∀ A, ∃ P, E.IsPowerSetOf P A)
    (a b : E.Domain) (f : F.Domain) (fn : Fn0_d (k a) (k b) f) :
    ∃ g, k g = f := by
  obtain ⟨T,tT⟩ := pair a b
  obtain ⟨U,uU⟩ := union T
  obtain ⟨P,pP⟩ := power U
  obtain ⟨V,vV⟩ := power P
  have pF := co_common_power_l k ki kf pP (cover U)
  have vF := co_common_power_l k ki kf vV (cover P)
  have bound {x : F.Domain} {A : E.Domain} (h : A = a ∨ A = b) (hx : F.mem x (k A)) : F.mem x (k U) := by
    obtain ⟨y,hy,rfl⟩ := (kf A x).mp hx
    exact (image_member_l k ki kf).mpr ((uU y).mpr ⟨A,(tT A).mpr h,hy⟩)
  apply cover V f
  intro t tf
  obtain_dep ⟨x,xa,y,yb,s,r,sx,rxy,trs⟩ := fn.1 t tf
  have xU := bound (.inl rfl) xa
  have yU := bound (.inr rfl) yb
  have sP := (pF s).mpr (fun z hz => ((sx z).mp hz).symm ▸ xU)
  have rP := (pF r).mpr (fun z hz => ((rxy z).mp hz).elim (fun e => e.symm ▸ xU) (fun e => e.symm ▸ yU))
  exact (vF t).mpr (fun z hz => ((trs z).mp hz).elim (fun e => e.symm ▸ sP) (fun e => e.symm ▸ rP))

end YesMetaZFC.SetTheory.Pmax

import YesMetaZFC.SetTheory.Collapse.RelationExistence
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition

/-! # 传递集合上的实际成员递归识别

内部图若把每个集合送到其全部前驱值之集，则由模型内部的递归唯一性等于
恒等图。这里量化的是实际函数图，绝不把内部基础公理提升成外部良基归纳。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
universe u
variable {E : Structure.{u}}

theorem fe_recursion_identity_l (hE : E.Models ZF) {X U K : E.Domain}
    (trans : E.TransitiveSet X) (fn : Fn0_d X U K)
    (equation : ∀ a x, Rd_entry_d a x K → ∀ y,
      E.mem y x ↔ ∃ b, E.mem b a ∧ Rd_entry_d b y K) :
    ∀ a x, Rd_entry_d a x K → x = a := by
  obtain_dep ⟨S,wf,read⟩ := wf_membership_l hE X
  obtain_dep ⟨D,fd,id⟩ := fn0_identity_l (ZF.modelsKP hE) X
  have graph : Wc_graph_d X S K := by
    refine ⟨(fn0_function_l (ZF.modelsKP hE) fn).1.1,fun a x ax => ⟨(fn.bound_l ax).1,?_,?_⟩⟩
    · exact fun b hb _ => (fn.2.1 b hb).imp fun _ hy => hy.2
    · intro y
      apply (equation a x ax y).trans
      constructor
      · rintro ⟨b,ba,by'⟩
        exact ⟨b,(fn.bound_l by').1,(read b a).mpr ⟨(fn.bound_l by').1,(fn.bound_l ax).1,ba⟩,by'⟩
      · rintro ⟨b,_,ba,by'⟩
        exact ⟨b,((read b a).mp ba).2.2,by'⟩
  have identity : Wc_graph_d X S D := by
    refine ⟨(fn0_function_l (ZF.modelsKP hE) fd).1.1,fun a x ax => ?_⟩
    obtain ⟨ha,rfl⟩ := (id a x).mp ax
    refine ⟨ha,fun b hb _ => ⟨b,(id b b).mpr ⟨hb,rfl⟩⟩,fun y => ?_⟩
    constructor
    · intro ya
      have hy := trans a ha y ya
      exact ⟨y,hy,(read y a).mpr ⟨hy,ha,ya⟩,(id y y).mpr ⟨hy,rfl⟩⟩
    · rintro ⟨b,_,ba,by'⟩
      exact ((id b y).mp by').2 ▸ ((read b a).mp ba).2.2
  intro a x ax
  exact wc_value_unique_l hE.1 (ZF.separates_l hE) wf ⟨K,graph,ax⟩ ⟨D,identity,(id a a).mpr ⟨(fn.bound_l ax).1,rfl⟩⟩

end YesMetaZFC.SetTheory.Stationary


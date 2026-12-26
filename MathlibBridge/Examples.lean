import YesMetaZFCMathlib

/-! # 下游应用

在 MathlibBridge 目录依次执行 lake build 和 lake env lean Examples.lean。
原生定理照常使用 mathlib，反射命令负责给出模型解释。
-/

namespace ShallowExamples

-- 不需要给出模型、载体、图的读法或理论。
shallowₛ Set.image_inter
shallowₛ Monotone.comp as monotone_comp within KP
shallowₛ Set.powerset_inter within ZF
shallowₛ div_mul_cancel within Pair

universe u v

/-- 下游可以标记自己的定义，说明反射时应沿哪个正文展开。 -/
@[shallow_unfold] def FaithfulOn {α : Type u} {β : Type v} (f : α → β) (w : Set α) :=
  Set.InjOn f w

/-- 只要求 f 在同一段 w 上单射。包含、相等、不交三条结论共用一对像集。 -/
theorem compare_images {α : Type u} {β : Type v} {f : α → β} {s t w : Set α}
    (hf : FaithfulOn f w) (hs : s ⊆ w) (ht : t ⊆ w) :
    (f '' s ⊆ f '' t ↔ s ⊆ t) ∧ (f '' s = f '' t ↔ s = t) ∧
      (Disjoint (f '' s) (f '' t) ↔ Disjoint s t) := by
  have inj : Set.InjOn f w := hf
  exact ⟨inj.image_subset_image_iff hs ht, inj.image_eq_image_iff hs ht,
    Disjoint.of_image, fun h => h.image inj hs ht⟩

shallowₛ compare_images within KP

/-- 这三个宿主载体不能实例化到同一个宇宙层，底层仍是同一模型。 -/
theorem mixed {α : Type} {β : Type 1} {γ : Type 2}
    (f : α → β) (g : β → γ) (s : Set α) :
    (g ∘ f) '' s = g '' (f '' s) := Set.image_comp g f s

shallowₛ mixed within KP

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Shallow

/-- 更强背景消费较弱背景下编译的结果。 -/
theorem compare_images_zfc_m : Derives ZFC compare_images_m :=
  Basis.lift_m .kp .zfc (by decide) compare_images_l

/-- 在已有模型中，可直接使用任意有序对约定和局部给出的对象。 -/
theorem intersect_l {M : YesMetaZFC.SetTheory.Structure.{u}} {C : OrderedPairConvention}
    {I : C.Interpretation M} {A B F X Y D U V W R : M.Domain}
    (e : Extensional M) (f : M.IsSetInjectionFromTo I F A B)
    (x : M.MemberSubset X A) (y : M.MemberSubset Y A)
    (d : Inter_d D X Y) (u : Image_d I U F X) (v : Image_d I V F Y)
    (w : Image_d I W F D) (r : Inter_d R U V) : W = R := by
  reflectₛ Set.image_inter

namespace Witness

-- 逐点唯一、限制图、沿像分解，以及真正需要选择的原像代表。
shallowₛ forall_existsUnique_iff within Pair
shallowₛ Set.surjOn_iff_exists_map_subtype within KP
shallowₛ Function.factorsThrough_iff within KP
shallowₛ Set.range_subset_range_iff_exists_comp
shallowₛ Set.exists_subset_bijOn
shallowₛ Classical.skolem
shallowₛ Set.mem_seq_iff within KP

/-- 读取原证明显式给出的两个见证，第二个见证的值处于第一个见证中。 -/
theorem constant_into {α : Type u} {β : Type v} (s : Set α) (b : β) :
    ∃ t : Set β, ∃ g : α → β, Set.MapsTo g s t :=
  ⟨{b},fun _ => b,fun _ _ => rfl⟩

shallowₛ constant_into within KP

/-- 宿主证明用了选择，模型中可直接复用已知唯一的关系图。 -/
theorem unique_section {α : Type u} {β : Type v} (r : α → β → Prop) (h : ∀ x, ∃! y, r x y) :
    ∃ g : α → β, ∀ x, r x (g x) :=
  Classical.axiomOfChoice fun x => (h x).exists

shallowₛ unique_section within Pair

open YesMetaZFC.SetTheory.InnerModel
variable {M : YesMetaZFC.SetTheory.Structure.{u}} {A B F S T : M.Domain}
variable (k : M.Models KP) (z : M.Models ZFC)

/-- 从编译结果中取出一个陪域和一张限制图，供下一步证明使用。 -/
theorem restrict_onto_l (f : M.IsSetFunctionFromTo (kp_pair_l k) F A B)
    (s : M.MemberSubset S A) (t : M.MemberSubset T B)
    (cover : ∀ y, M.mem y T → ∃ x, M.mem x S ∧ M.PairMember (kp_pair_l k) x y F) :
    ∃ U, M.MemberSubset T U ∧ ∃ G, M.IsSetFunctionFromTo (kp_pair_l k) G S U ∧
      M.IsSetSurjectiveOnto (kp_pair_l k) G S U ∧
      ∀ x y, M.PairMember (kp_pair_l k) x y G → M.PairMember (kp_pair_l k) x y F := by
  obtain ⟨_,image,h⟩ := surjOn_iff_exists_map_subtype_model_l k A B S T F s t f
  obtain ⟨U,sub,G,g,onto,edge⟩ := h.mp fun y hy => (image y).mpr (cover y hy)
  exact ⟨U,sub,G,g,onto,edge⟩

local notation "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))

/-- 局部目标里可以同时构造像集和代表集。 -/
theorem representatives_l (f : M.IsSetFunctionFromTo J F A B) (s : M.MemberSubset S A) :
    ∃ Y, Image_d J Y F S ∧ ∃ U, M.MemberSubset U S ∧ Image_d J Y F U ∧ InjOn_d J F U := by
  reflectₛ Set.exists_subset_bijOn

end Witness
end ShallowExamples

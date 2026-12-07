import YesMetaZFC.Model.SetTheory.Embedding.SubstructureImage
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence

/-! # 传递目标中回收实际初等子结构

两个载体属于目标后，在目标内重新构造它们的规范成员结构码。外延性
识别背景中的同一代码，再由完整内部初等性的绝对性读回目标中的初等证书。
不预设背景选出的代码或 Skolem 图属于目标。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF) {N : M.Domain}
  (trans : M.TransitiveSet N) (nn : Nonempty {x // M.mem x N})
  (native : (rt_model_l N nn).Models ZF)
local_alias "𝒩" => rt_model_l N nn
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
local_alias "J" => kp_pair_l (ZF.modelsKP native)
include trans native

theorem rt_selem_recover_l {ω U Y c d R S : M.Domain} (hω : M.IsOmega ω)
    (hw : M.mem ω N) (hU : M.mem U N) (hY : M.mem Y N)
    (model : Smem_d I c U R) (sub : Ssub_d I c d U R Y S) (elem : Selem_d I ω c d) :
    ∃ a Q b T : (𝒩).Domain,
      Smem_d J a ⟨U,hU⟩ Q ∧ Ssub_d J a b ⟨U,hU⟩ Q ⟨Y,hY⟩ T ∧
      Selem_d J ⟨ω,hw⟩ a b ∧ a.val = c ∧ b.val = d := by
  have full (a : (𝒩).Domain) x : M.mem x a.val ↔ ∃ b : (𝒩).Domain, (𝒩).mem b a ∧ b.val = x :=
    ⟨fun h => ⟨⟨x,trans a.val a.property x h⟩,h,rfl⟩,fun ⟨b,h,eq⟩ => eq ▸ h⟩
  obtain_dep ⟨u,hu⟩ := model.1.2.1
  obtain_dep ⟨a,Q,ma,read⟩ := smdl_membership_l J native (X := (⟨U,hU⟩ : (𝒩).Domain))
    ⟨⟨u,trans U hU u hu⟩,hu⟩
  have ma : Smem_d J a ⟨U,hU⟩ Q := ⟨ma,read⟩
  obtain_dep ⟨y,hy⟩ := sub.target.2.1
  obtain_dep ⟨b,T,low⟩ := smdl_substructure_l J native (N := (⟨Y,hY⟩ : (𝒩).Domain)) ma.1
    (fun (x : (𝒩).Domain) hx => sub.subset x.val hx) ⟨⟨y,trans Y hY y hy⟩,hy⟩
  have injective : Function.Injective (fun a : (𝒩).Domain => a.val) := fun _ _ h => Subtype.ext h
  have imageA := image_smem_l (M := 𝒩) (N := M) Subtype.val injective full (ZF.modelsKP native) (ZF.modelsKP hZF) ma
  have imageSub := image_ssub_l (M := 𝒩) (N := M) Subtype.val injective full
    (ZF.modelsKP native) (ZF.modelsKP hZF) low
  have child : Smem_d I d Y S := by
    refine ⟨sub.target,fun x y => (sub.relation x y).trans ?_⟩
    exact ⟨fun h => ⟨h.1,h.2.1,((model.2 x y).mp h.2.2).2.2⟩,
      fun h => ⟨h.1,h.2.1,(model.2 x y).mpr ⟨sub.subset x h.1,sub.subset y h.2.1,h.2.2⟩⟩⟩
  have imageB : Smem_d I b.val Y T.val := by
    refine ⟨imageSub.target,fun x y => (imageSub.relation x y).trans ?_⟩
    exact ⟨fun h => ⟨h.1,h.2.1,((imageA.2 x y).mp h.2.2).2.2⟩,
      fun h => ⟨h.1,h.2.1,(imageA.2 x y).mpr ⟨sub.subset x h.1,sub.subset y h.2.1,h.2.2⟩⟩⟩
  have eqA := (smem_unique_l I hZF.1 imageA model).1
  have eqB := (smem_unique_l I hZF.1 imageB child).1
  have hwN := rt_omega_l trans nn hZF.1 ⟨ω,hw⟩ hω
  exact_pack ⟨a,Q,b,T,ma,low,
    (image_selem_iff_l (M := 𝒩) (N := M) Subtype.val injective full native hZF hwN hω low).mpr
      (eqA.symm ▸ eqB.symm ▸ elem),eqA,eqB⟩

end YesMetaZFC.SetTheory.Internal

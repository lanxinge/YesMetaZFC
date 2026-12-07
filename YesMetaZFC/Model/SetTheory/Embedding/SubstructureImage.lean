import YesMetaZFC.Model.SetTheory.Embedding.Reflect
import YesMetaZFC.Model.SetTheory.Internal.Isomorphism

/-! # 成员满包含下完整内部初等子结构的绝对性

把包含关系实现为实际恒等图，直接复用完整内部初等图的运输与反射。
因此目标可以有新的完整 ω 赋值；有限支撑的回拉已由同一图定理处理。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

/-- 逐点恒等的初等图恰给出指定实际子结构的内部初等性。 -/
theorem Smap_d.inclusion_selem_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {ω c d X R Y S j : M.Domain} (sub : Ssub_d I c d X R Y S)
    (map : Smap_d I ω d c Y X j) (fixed : ∀ x y, M.PairMember I x y j → x = y) :
    Selem_d I ω c d := by
  obtain_dep ⟨_,C,codes,truth⟩ := map
  refine_pack ⟨X,R,Y,S,C,sub,codes,fun a f ha hf => ?_⟩
  exact (truth a f f ha hf (hf.mono_target_l I sub.subset)
    (fun _ _ x y edge image => fixed x y image ▸ edge)).symm

variable (e : M.Domain → N.Domain) (inj : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
include inj full

theorem image_ssub_l (hM : M.Models KP) (hN : N.Models KP) {c d X R Y S : M.Domain}
    (sub : Ssub_d (kp_pair_l hM) c d X R Y S) :
    Ssub_d (kp_pair_l hN) (e c) (e d) (e X) (e R) (e Y) (e S) := by
  have entry := image_entry_iff_l e inj full (KP.exists_pair hM) hN.1
  refine ⟨image_smdl_l e inj full hM hN sub.source,image_smdl_l e inj full hM hN sub.target,
    (image_subset_iff_l e inj full).mpr sub.subset,fun a b => ?_⟩
  constructor
  · intro edge
    obtain_dep ⟨x,y,xy,rfl,rfl⟩ := (image_entries_l e full sub.target.2.2.1 a b).mp edge
    obtain_dep ⟨hx,hy,rel⟩ := (sub.relation x y).mp xy
    exact ⟨(image_member_l e inj full).mpr hx,(image_member_l e inj full).mpr hy,(entry x y R).mp rel⟩
  · rintro ⟨ha,hb,rel⟩
    obtain ⟨x,hx,rfl⟩ := (full Y a).mp ha
    obtain ⟨y,hy,rfl⟩ := (full Y b).mp hb
    exact (entry x y S).mp ((sub.relation x y).mpr ⟨hx,hy,(entry x y R).mpr rel⟩)

variable (hM : M.Models ZF) (hN : N.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hM)
local_alias "J" => kp_pair_l (ZF.modelsKP hN)
include hM hN

/-- 两个实际集合结构间的全部内部初等性，由成员满包含双向保持。 -/
theorem image_selem_iff_l {ω c d X R Y S : M.Domain}
    (hω : M.IsOmega ω) (hω' : N.IsOmega (e ω)) (sub : Ssub_d I c d X R Y S) :
    Selem_d I ω c d ↔ Selem_d J (e ω) (e c) (e d) := by
  obtain_dep ⟨j,id,read⟩ := smap_identity_l I hM (X := Y) (c := d) hω
  have sub' := image_ssub_l e inj full (ZF.modelsKP hM) (ZF.modelsKP hN) sub
  have fixed x y (xy : M.PairMember I x y j) : x = y := ((read x y).mp xy).2
  have fixed' x y (xy : N.PairMember J x y (e j)) : x = y := by
    obtain_dep ⟨a,b,ab,rfl,rfl⟩ := (image_entries_l e full id.1.1.1.1 x y).mp xy
    exact congrArg e (fixed a b ab)
  constructor
  · intro elem
    have map := id.target_sub_l I hM.1 sub elem
    exact (image_smap_l e inj full hM hN hω hω' sub.target sub.source map).inclusion_selem_l J sub' fixed'
  · intro elem
    have map := (image_smap_l e inj full hM hN hω hω' sub.target sub.target id).target_sub_l J hN.1 sub' elem
    exact (reflect_smap_l e inj full hM hN hω hω' sub.target sub.source map).inclusion_selem_l I sub fixed

end YesMetaZFC.SetTheory.Internal

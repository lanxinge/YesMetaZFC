import YesMetaZFC.Model.SetTheory.Images.DecoderTransfer
open scoped YesMetaZFC.Tactic.Slim

/-! # Moschovakis 编码与同实数模型的幂集下传

两个模型之间只用成员满单射。大模型中的 AD 用于从小模型给出的表中选取
一个实数码。原表和这个实数足以在小模型中分离出给定的序数子集。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (hM : M.Models ZF) (hN : N.Models ZF)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (ef : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
local_alias "I" => kp_pair_l (ZF.modelsKP hM)
local_alias "J" => kp_pair_l (ZF.modelsKP hN)
include hM hN ei ef

theoremₛ Ao_onto_d.image_l {B γ p} (onto : Ao_onto_d I B γ p) : Ao_onto_d J (e B) (e γ) (e p) := by
  refine ⟨image_function_l e ei ef onto.1,?_⟩
  intro a ha
  obtain ⟨i,hi,rfl⟩ := (ef γ a).mp ha
  obtain ⟨x,hx,ix⟩ := onto.2 i hi
  exact ⟨e x,(image_member_l e ei ef).mpr hx,(image_entry_iff_l e ei ef
    (KP.exists_pair (ZF.modelsKP hM)) hN.1 x i p).mp ix⟩

/-- 小模型中给定的标签 z、o 用于区分否、是。 -/
theoremₛ mc_binary_code_l {ω B F E V L R γ H}
    (frame : Alt_base_d I ω B F E V L R) (ord : M.IsOrdinal γ)
    (rules : Mc_rules_d I ω B F E V L R γ H)
    (space : Baire_d J (e ω) (e B)) (ad : AD_d J)
    {z o} (hz : M.mem z B) (ho : M.mem o B) (ne : z ≠ o)
    (X : N.Domain) :
    ∃ c, M.mem c B ∧ ∀ i, M.mem i γ → (Mc_hit_d H c i o ↔ N.mem (e i) X) := by
  have frame' := frame.image_l hM hN e ei ef space
  have rules' := rules.image_l hM hN e ei ef
  have ord' := (image_ordinal_kp_iff_l e ei ef (ZF.modelsKP hM) (ZF.modelsKP hN)).mp ord
  let A := e γ
  let C := e B
  let pos := e o
  let neg := e z
  letₛ D := ⟪w ∈ (A × C as P) | ∃ i ∈ A,
    ((i ∈ X ∧ KPair_d(w,i,pos)) ∨ (i ∉ X ∧ KPair_d(w,i,neg)))⟫ using J
  have ez := (image_member_l e ei ef).mpr hz
  have eo := (image_member_l e ei ef).mpr ho
  have bit i y (hi : N.mem i (e γ)) : Rd_entry_d i y D ↔
      (N.mem i X ∧ y = e o) ∨ (¬ N.mem i X ∧ y = e z) := by
    constructor
    · rintro ⟨w,pair,hw⟩
      obtain ⟨_,a,_,h⟩ := (hD w).mp hw
      rcases h with ⟨hx,p⟩ | ⟨hx,p⟩
      · obtain ⟨rfl,eq⟩ := kpair_injective_l N pair p
        exact Or.inl ⟨hx,eq⟩
      · obtain ⟨rfl,eq⟩ := kpair_injective_l N pair p
        exact Or.inr ⟨hx,eq⟩
    · obtain ⟨w,p⟩ := (J).total i y
      rintro (⟨hx,rfl⟩ | ⟨hx,rfl⟩)
      · exact ⟨w,p,(hD w).mpr ⟨(hP w).mpr ⟨i,hi,_,eo,p⟩,i,hi,Or.inl ⟨hx,p⟩⟩⟩
      · exact ⟨w,p,(hD w).mpr ⟨(hP w).mpr ⟨i,hi,_,ez,p⟩,i,hi,Or.inr ⟨hx,p⟩⟩⟩
  have total i (hi : N.mem i (e γ)) : ∃ y, N.mem y (e B) ∧ Rd_entry_d i y D := by
    by_cases h : N.mem i X
    · exact ⟨e o,eo,(bit i _ hi).mpr (Or.inl ⟨h,rfl⟩)⟩
    · exact ⟨e z,ez,(bit i _ hi).mpr (Or.inr ⟨h,rfl⟩)⟩
  obtain ⟨d,hd,ok,cover⟩ := rules'.code_l hN frame' ord' ad total
  obtain ⟨c,hc,rfl⟩ := (ef B d).mp hd
  refine ⟨c,hc,fun i hi => (mc_hit_image_l hM hN e ei ef).trans ?_⟩
  have hi' := (image_member_l e ei ef).mpr hi
  constructor
  · intro hit
    exact ((bit _ _ hi').mp (ok _ hi' _ eo hit)).elim And.left (fun h => (ne (ei h.2.symm)).elim)
  · intro hx
    obtain ⟨y,hy,hit⟩ := cover _ hi'
    rcases (bit _ _ hi').mp (ok _ hi' _ hy hit) with ⟨_,rfl⟩ | ⟨h,_⟩
    · exact hit
    · exact (h hx).elim

/-- 同实数的 AD 上方模型没有新增小模型中实数满射序数的子集。 -/
theoremₛ ad_ordinal_subset_l {ω B γ p} (base : Baire_d I ω B) (space : Baire_d J (e ω) (e B))
    (ad : AD_d J) (ord : M.IsOrdinal γ) (onto : Ao_onto_d I B γ p)
    {X} (sub : N.MemberSubset X (e γ)) : ∃ A, e A = X := by
  obtain ⟨F,E,V,L,R,H,frame,rules⟩ := mc_rules_l hM base ord onto
  obtain ⟨z,o,hz,ho,ne⟩ := baire_distinct_l hM base
  obtain ⟨c,_,read⟩ := mc_binary_code_l hM hN e ei ef frame ord rules space ad hz ho ne X
  letₛ A := ⟪i ∈ γ | Mc_hit_d(H,c,i,o)⟫
  refine ⟨A,hN.1.eq_of_same_members _ _ fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain ⟨i,hi,rfl⟩ := (ef A x).mp hx
    obtain ⟨hi',hit⟩ := (hA i).mp hi
    exact (read i hi').mp hit
  · intro hx
    obtain ⟨i,hi,rfl⟩ := (ef γ x).mp (sub x hx)
    exact (ef A _).mpr ⟨i,(hA i).mpr ⟨hi,(read i hi).mpr hx⟩,rfl⟩

end YesMetaZFC.SetTheory.Descriptive

import YesMetaZFC.SetTheory.Shallow.Operations
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition
import YesMetaZFC.Tactic.Witness

/-! # 集合运算的内部实现

使用显式给出的界进行分离。只在需要生成见证时使用 Kuratowski 对；已有图的读法允许任意解释。
-/
namespace YesMetaZFC.SetTheory.Shallow
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (k : M.Models KP) {A B C F G : M.Domain}

include k in
theorem inter_exists_l (X Y : M.Domain) : ∃ Z, Inter_d Z X Y :=
  KP.intersection_exists_d k X Y

include k in
theorem diff_exists_l (X Y : M.Domain) : ∃ Z, Diff_d Z X Y :=
  KP.difference_exists_d k Y X

include k in
theorem empty_exists_l : ∃ X : M.Domain, Empty_d X := KP.exists_empty k

theorem image_exists_l (f : M.IsSetFunctionFromTo (kp_pair_l k) F A B) (X : M.Domain) :
    ∃ U, Image_d (kp_pair_l k) U F X := by
  obtainₛ U, hU := ⟪y ∈ B | ∃ x ∈ X, rd_entry0_sat_l(x, y, F)⟫ via₀ k
  refine ⟨U, fun y => (hU y).trans ⟨And.right, fun h => ⟨?_, h⟩⟩⟩
  obtain ⟨x, _, e⟩ := h
  exact f.output_mem_of_pairMember e

theorem preimage_exists_l (f : M.IsSetFunctionFromTo (kp_pair_l k) F A B) (Y : M.Domain) :
    ∃ U, Preimage_d (kp_pair_l k) U F Y := by
  obtainₛ U, hU := ⟪x ∈ A | ∃ y ∈ Y, rd_entry0_sat_l(x, y, F)⟫ via₀ k
  refine ⟨U, fun x => (hU x).trans ⟨And.right, fun h => ⟨?_, h⟩⟩⟩
  obtain ⟨y, _, e⟩ := h
  exact f.input_mem_of_pairMember e

/-- 提供函数值时同时保留到达陪域的证据。 -/
theorem value_exists_l {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
    (f : M.IsSetFunctionFromTo I F A B) {x} (hx : M.mem x A) :
    ∃ y, M.mem y B ∧ M.PairMember I x y F := f.2.2 x hx

/-- 既有的有界复合图精确给出这里需要的逐点读法。 -/
theorem comp_exists_l (f : M.IsSetFunctionFromTo (kp_pair_l k) F A B)
    (g : M.IsSetFunctionFromTo (kp_pair_l k) G B C) :
    ∃ H, M.IsSetFunctionFromTo (kp_pair_l k) H A C ∧ Comp_d (kp_pair_l k) H G F A := by
  have u := fn0_of_function_l k f
  have v := fn0_of_function_l k g
  obtain ⟨H, h⟩ := cp0_exists_l k u v
  have w := fn0_function_l k h.1
  exact ⟨H, w, fun _ _ => ⟨fun e => ⟨w.input_mem_of_pairMember e, (h.entry_l u v).mp e⟩,
    fun e => (h.entry_l u v).mpr e.2⟩⟩

theorem identity_exists_l (A : M.Domain) :
    ∃ F, M.IsSetFunctionFromTo (kp_pair_l k) F A A ∧ Identity_d (kp_pair_l k) F A := by
  obtain ⟨F, f, e⟩ := fn0_identity_l k A
  exact ⟨F, fn0_function_l k f, e⟩

theorem constant_exists_l (A : M.Domain) {c} (hc : M.mem c B) :
    ∃ F, M.IsSetFunctionFromTo (kp_pair_l k) F A B ∧ Constant_d (kp_pair_l k) F A c := by
  obtain ⟨F, f, e⟩ := fn0_constant_l k (A := A) hc
  exact ⟨F, fn0_function_l k f, e⟩

/-- 直接分离反向图。单射保证单值，满射保证全定义。 -/
theorem reverse_exists_l (f : M.IsSetFunctionFromTo (kp_pair_l k) F A B)
    (i : M.IsSetInjective (kp_pair_l k) F) (s : M.IsSetSurjectiveOnto (kp_pair_l k) F A B) :
    ∃ H, M.IsSetFunctionFromTo (kp_pair_l k) H B A ∧ Reverse_d (kp_pair_l k) H F := by
  obtain ⟨D, hD⟩ := KP.kprod_exists_l k B A
  obtainₛ H, hH := ⟪p ∈ D | ∃ y ∈ B, ∃ x ∈ A, kpair0_sat_l(p, y, x) ∧ rd_entry0_sat_l(x, y, F)⟫ via₀ k
  have edge : Reverse_d (kp_pair_l k) H F := by
    intro x y
    constructor
    · rintro ⟨p, hp, h⟩
      obtain ⟨_, y', _, x', _, eq, xy⟩ := (hH p).mp h
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp eq
      exact xy
    · intro xy
      have hx := f.input_mem_of_pairMember xy
      have hy := f.output_mem_of_pairMember xy
      obtain ⟨p, hp⟩ := (kp_pair_l k).total y x
      exact ⟨p, hp, (hH p).mpr ⟨(hD p).mpr ⟨y, hy, x, hx, hp⟩, y, hy, x, hx, hp, xy⟩⟩
  refine ⟨H, fn0_function_l k ⟨?_, ?_, ?_⟩, edge⟩
  · exact fun p hp => (hD p).mp ((hH p).mp hp).1
  · intro y hy
    obtain ⟨x, hx, xy⟩ := s y hy
    exact ⟨x, hx, (edge x y).mpr xy⟩
  · exact fun y _ x _ z _ yx yz => i x z y ((edge x y).mp yx) ((edge z y).mp yz)

end YesMetaZFC.SetTheory.Shallow

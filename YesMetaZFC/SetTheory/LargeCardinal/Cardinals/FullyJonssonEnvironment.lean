import YesMetaZFC.SetTheory.HereditaryCover
import YesMetaZFC.SetTheory.Card.CountablePair
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph

/-! # 完全 Jónsson 长链的实际参数环境

四个固定参数组成真实可数种子，再将种子及指定大载体放入一个由 ZFC 构造的
正则 Hχ。这里不要求调用者预先提供足够大的初等环境或参数集合。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

theorem fj_environment_l {ω : M.Domain} (hω : M.IsOmega ω) (κ U W F L : M.Domain) :
    ∃ χ H B, M.IsRegularCardinal I χ ∧ M.mem ω χ ∧ H_d I χ H ∧
      M.MemberSubset B H ∧ M.CardinalLessOrEqual I B ω ∧
      M.mem κ B ∧ M.mem U B ∧ M.mem W B ∧ M.mem F B ∧ M.mem L H := by
  obtain_dep ⟨o, _, ho⟩ := hω.1.1
  have singleton (a : M.Domain) : ∃ S, M.IsSingletonOf S a ∧ M.CardinalLessOrEqual I S ω := by
    obtain_dep ⟨S, hs⟩ := KP.exists_singleton (ZF.modelsKP Z) a
    obtain_dep ⟨f, hf, _⟩ := ZF.exists_constantFunction Z I (source := S) ho
    exact ⟨S, hs, f, hf, fun x y _ hx hy =>
      ((hs x).mp (hf.input_mem_of_pairMember hx)).trans ((hs y).mp (hf.input_mem_of_pairMember hy)).symm⟩
  have pair_count (a b S : M.Domain) (pair : Pair_d M S a b) : M.CardinalLessOrEqual I S ω := by
    obtain_dep ⟨A, ha, sizeA⟩ := singleton a
    obtain_dep ⟨B, hb, sizeB⟩ := singleton b
    exact ZF.countable_union_two_l I Z hω sizeA sizeB
      (fun x => (pair x).trans (or_congr (ha x).symm (hb x).symm))
  obtain_dep ⟨A, hA⟩ := KP.exists_pair (ZF.modelsKP Z) κ U
  obtain_dep ⟨D, hD⟩ := KP.exists_pair (ZF.modelsKP Z) W F
  obtain_dep ⟨B, hB⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) A D
  have size := ZF.countable_union_two_l I Z hω (pair_count κ U A hA) (pair_count W F D hD) hB
  obtain_dep ⟨P, hP⟩ := KP.exists_pair (ZF.modelsKP Z) B L
  obtain_dep ⟨χ, H, regular, above, rank, hPH⟩ := ZFC.h_cover_l I hZFC hω P
  have trans := ZF.h_transitive_l I Z rank
  have hBH := trans P hPH B ((hP B).mpr (.inl rfl))
  exact_pack ⟨χ, H, B, regular, above, rank, trans B hBH, size,
    (hB κ).mpr (.inl ((hA κ).mpr (.inl rfl))),
    (hB U).mpr (.inl ((hA U).mpr (.inr rfl))),
    (hB W).mpr (.inr ((hD W).mpr (.inl rfl))),
    (hB F).mpr (.inr ((hD F).mpr (.inr rfl))),
    trans P hPH L ((hP L).mpr (.inr rfl))⟩

end YesMetaZFC.SetTheory.LargeCardinal

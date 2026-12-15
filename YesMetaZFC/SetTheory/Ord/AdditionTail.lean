import YesMetaZFC.SetTheory.Ord.Arithmetic.Comparison
import YesMetaZFC.SetTheory.Ord.TailReindex
import YesMetaZFC.Tactic.Witness.Let

/-! # 序数加法的尾段

编号 (i \mapsto \delta+i) 给出加法尾段的实际图，使尾段长度可以预先指定。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention}

theoremₛ ot_addition_tail_l (Z : M.Models ZF) (I : 𝒞.Interpretation M)
    {α δ β} (od : M.IsOrdinal δ) (ob : M.IsOrdinal β)
    (sum : M.IsOrdinalAddition I α δ β) : ∃ f, Ot_reindex_d I α δ β f := by
  letₛ (point) f := ⟪i ∈ β ↦ x ∈ α | ordAdd(x, δ, i)⟫ using I with fn, read
  case value =>
    intro i hi
    obtain_dep ⟨x, hx, uniq⟩ := ZF.ordinalAddition_existsUnique Z I δ (ob.mem hi)
    exact ⟨x, (ZF.ordinalAddition_mem_iff Z I ob sum).mpr (.inr ⟨i, hi, hx⟩), hx, fun y hy => (uniq y hy).symm⟩
  refine ⟨f, ob, ⟨fn, ?_⟩, ?_, ?_⟩
  · intro i j x hi hj
    exact ZF.ordinalAddition_right_injective Z I od (ob.mem ((read i x).mp hi).1)
      (ob.mem ((read j x).mp hj).1) ((read i x).mp hi).2 ((read j x).mp hj).2
  · intro x
    refine ⟨fun ⟨i, ix⟩ => ?_, fun ⟨hx, δx⟩ => ?_⟩
    · obtain_dep ⟨hi, sx⟩ := (read i x).mp ix
      exact ⟨(ZF.ordinalAddition_mem_iff Z I ob sum).mpr (.inr ⟨i, hi, sx⟩),
        ZF.ordinalAddition_left_eq_or_mem Z I (ob.mem hi) sx⟩
    · rcases (ZF.ordinalAddition_mem_iff Z I ob sum).mp hx with xd | ⟨i, hi, sx⟩
      · exact (δx.elim (fun e => KP.mem_irrefl_d (ZF.modelsKP Z) δ (e ▸ xd))
          (fun dx => KP.mem_irrefl_d (ZF.modelsKP Z) δ (od.transitive x xd δ dx))).elim
      · exact ⟨i, (read i x).mpr ⟨hi, sx⟩⟩
  · intro i j x y ix jy
    obtain_dep ⟨hi, sx⟩ := (read i x).mp ix
    obtain_dep ⟨hj, sy⟩ := (read j y).mp jy
    exact (ZF.ordinalAddition_values_mem_iff Z I od (ob.mem hi) (ob.mem hj) sx sy).symm

end YesMetaZFC.SetTheory

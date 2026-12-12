import YesMetaZFC.SetTheory.Ord.Arithmetic.Comparison
import YesMetaZFC.SetTheory.Ord.TailReindex

/-! # 序数加法的尾段

编号 (i \mapsto \delta+i) 给出加法尾段的实际图，使尾段长度可以预先指定。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention}

theorem ot_addition_tail_l (Z : M.Models ZF) (I : 𝒞.Interpretation M)
    {α δ β : M.Domain} (od : M.IsOrdinal δ) (ob : M.IsOrdinal β)
    (sum : M.IsOrdinalAddition I α δ β) : ∃ f, Ot_reindex_d I α δ β f := by
  let ρ : Env M 1 := ⟨fun _ => δ, fun _ => δ⟩
  have sat i x := BinarySchema.denote_ordinalAddition_iff I Z.1 ρ i x
  have small {i x} (hi : M.mem i β) (s : M.IsOrdinalAddition I x δ i) : M.mem x α :=
    (ZF.ordinalAddition_mem_iff Z I ob sum).mpr (.inr ⟨i, hi, s⟩)
  obtain_dep ⟨f, fn, graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I
    (BinarySchema.ordinalAddition 𝒞) ρ (source := β) (target := α)
    (fun i hi => (ZF.ordinalAddition_existsUnique Z I δ (ob.mem hi)).imp fun x h => (sat i x).mpr h.1)
    (fun i hi x y sx sy => by
      obtain_dep ⟨z, _, uniq⟩ := ZF.ordinalAddition_existsUnique Z I δ (ob.mem hi)
      exact (uniq x ((sat i x).mp sx)).trans (uniq y ((sat i y).mp sy)).symm)
    (fun i x hi hx => small hi ((sat i x).mp hx))
  have read i x := (graph i x).trans (and_congr_right fun _ => sat i x)
  refine ⟨f, ob, ⟨fn, ?_⟩, ?_, ?_⟩
  · intro i j x hi hj
    obtain ⟨mi, si⟩ := (read i x).mp hi
    obtain ⟨mj, sj⟩ := (read j x).mp hj
    exact ZF.ordinalAddition_right_injective Z I od (ob.mem mi) (ob.mem mj) si sj
  · intro x
    constructor
    · rintro ⟨i, ix⟩
      obtain ⟨hi, sx⟩ := (read i x).mp ix
      exact ⟨small hi sx, ZF.ordinalAddition_left_eq_or_mem Z I (ob.mem hi) sx⟩
    · rintro ⟨hx, δx⟩
      rcases (ZF.ordinalAddition_mem_iff Z I ob sum).mp hx with xd | ⟨i, hi, sx⟩
      · rcases δx with rfl | dx
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ xd).elim
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (od.transitive x xd δ dx)).elim
      · exact ⟨i, (read i x).mpr ⟨hi, sx⟩⟩
  · intro i j x y ix jy
    obtain ⟨hi, sx⟩ := (read i x).mp ix
    obtain ⟨hj, sy⟩ := (read j y).mp jy
    exact (ZF.ordinalAddition_values_mem_iff Z I od (ob.mem hi) (ob.mem hj) sx sy).symm

end YesMetaZFC.SetTheory

import YesMetaZFC.SetTheory.LargeCardinal.Extender.WeakTrace
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedCoherence

/-! # 用供体的测度图读回低关系
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {R γ i a V t F u η E B U W G N K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 测度图属于供体时，给定一列 a，同时读出关系 R 的全部命中纤维。
用测度图的值域界定量词，无须收集整层的子集。 -/
theoremₛ eg_column_set_l (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d B γ N)
    (en : M.mem E N) (rn : M.mem R N) (fn : M.mem F N) (an : M.mem a N) :
    ∃ V, M.mem V N ∧ ∀ i U, Rd_fiber_d R i U → (M.mem i V ↔ M.mem i E ∧ Eg_hit_d F a U) := by
  haveₛ⟨G,gn,ran⟩ := (ja_value_closed_l K og ln).1.exists_l k .range fn fn fn
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ set! (i a F G R) ⟪∃ W ∈ G, ⌜rd_entry0_m⌝ₚ(a,W,F) ∧
      ∃ U ∈ W, ⌜rd_fiber0_m⌝ₚ(R,i,U)⟫
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (.existsMem _ (rd_fiber0_delta_l ..))) }
  let η := envₛ[a,F,G,R]
  have sat i : φ.toUnarySchema.denote η i ↔
      ∃ W, M.mem W G ∧ Rd_entry_d a W F ∧ ∃ U, M.mem U W ∧ Rd_fiber_d R i U := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1,rd_fiber0_sat_l Z.1]
    rfl
  haveₛ⟨V,vn,read⟩ := ja_separation_l Z og ln en φ η (by rowₛ)
  refine ⟨V,vn,fun i U fib => (read _).trans (and_congr Iff.rfl ((sat i).trans ?_))⟩
  constructor
  · rintro ⟨W,_,aw,u,uw,line⟩
    exact ⟨W,aw,Z.1.eq_of_same_members u U (fun t => (line t).trans (fib t).symm) ▸ uw⟩
  rintro ⟨W,aw,uw⟩
  exact ⟨W,(ran _).mpr ⟨a,aw⟩,aw,U,uw,fib⟩

end YesMetaZFC.SetTheory.LargeCardinal

import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeChoice

/-! # 单表查询选择唯一的低理论
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R i x n z t h D p v w m B σ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 在允许单表查询的语言中，要求第三个对象正好是前两个对象的完整理论
是一条正关系。其唯一性来自低级理论自身。 -/
theoremₛ Rth_level_d.table_test_l (hs : Spred_d I c X B R)
    (tr : M.TransitiveSet X) (lev : Rth_level_d k ω c X θ m D σ) :
    let Φ := fun v : Fin 3 → M.Domain => M.mem (v 1) σ ∧ Rth_at_d D (v 1) (v 2) (v 0)
    Rg_def_d hs D σ Φ ∧ Rdf_select_d X Φ Φ := by
  haveₛ⟨p,px⟩ := hs.1.2.1
  have tag : Rs_def_d hs (n := 4) (fun v => Rd_triple_d (v 0) (v 2) (v 3) (v 1)) :=
    rs_delta_l Z hs (n := 4) tr envₛ[p] (by rowₛ)
      (set! (w t i x _) ⟪⌜rd_triple0_m⌝ₚ(w,i,x,t)⟫)
      (rd_triple0_delta_l ..) (by closedₛ) (fun _ => rd_triple0_sat_l Z.1 ..)
  constructor
  · refine ⟨_,tag,fun v inside => ⟨?_,?_⟩⟩
    · rintro ⟨low,hit⟩
      haveₛ⟨w,key⟩ := pc_triple_exists_l k (v 1) (v 2) (v 0)
      exact ⟨w,⟨v 1,low,v 2,inside 2,v 0,inside 0,hit,key⟩,key⟩
    rintro ⟨w,⟨i,low,x,_,t,_,hit,key⟩,tag'⟩
    have eq : Rd_triple_d w (v 1) (v 2) (v 0) := tag'
    obtain ⟨rfl,rfl,rfl⟩ := eq.unique_l key
    exact ⟨low,hit⟩
  rintro v _ ⟨t,tx,low,hit⟩
  refine ⟨t,tx,⟨low,hit⟩,fun z _ => ⟨fun h => ?_,fun eq => ?_⟩⟩
  · exact lev.single_l h.2 hit
  · subst z
    exact ⟨low,hit⟩

end YesMetaZFC.SetTheory.InnerModel

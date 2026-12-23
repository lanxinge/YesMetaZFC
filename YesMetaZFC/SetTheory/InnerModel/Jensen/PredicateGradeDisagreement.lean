import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeFirstDifference
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeTable

/-! # 第一次差异的单表定义
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R i x y a n t h D v w B Q T ρ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 第一次差异可由一次低级查询核准。矩阵只读取界 i 上的表 Q，
较小截面的相符性也由 Q 核验，因此不需要把外部整表 T 作为参数。 -/
theoremₛ Rth_level_d.diff_test_l (hw : M.IsOmega ω) (ot : M.IsOrdinal θ)
    (hs : Spred_d I c X B R) (tr : M.TransitiveSet X) (wx : M.mem ω X)
    (lev : Rth_level_d k ω c X θ n D ρ) (xx : M.mem x X)
    (hi : Rth_table_d k ω c X θ n ρ x T) :
    let Φ := fun v : Fin 2 → M.Domain => M.mem (v 0) ρ ∧ Rth_diff_d ω (v 0) (v 1) T
    Rg_def_d hs D ρ Φ ∧ Rdf_select_d X Φ Φ := by
  have ord := lev.unfold_l.2.1.ordinal_l ot
  have matrix : Rs_def_d hs (n := 4) (fun v => Rd_triple_d (v 1) (v 2) x (v 0) ∧
      Rth_diff_d ω (v 2) (v 3) (v 0)) :=
    rs_delta_l Z hs (n := 4) tr envₛ[x,ω] (by rowₛ)
      (set! (Q w i t x ω) ⟪⌜rd_triple0_m⌝ₚ(w,i,x,Q) ∧ ⌜rth_diff_m⌝ₚ(ω,i,t,Q)⟫)
      (.conj (rd_triple0_delta_l ..) (rth_diff_delta_l ..)) (by closedₛ)
      (fun _ => (Formula.satisfies_conj_iff ..).trans
        (and_congr (rd_triple0_sat_l Z.1 ..) (rth_diff_sat_l Z.1 ..)))
  have test {i Q t} (ir : M.mem i ρ) (hit : Rth_at_d D i x Q) :
      Rth_diff_d ω i t Q ↔ Rth_diff_d ω i t T :=
    ((lev.entry_l Z hw ot).mp hit).2.2.2.diff_l Z hw ot (ord.mem ir) (ord.transitive i ir) hi
  constructor
  · refine ⟨_,matrix.exists_l,fun v _ => ⟨?_,?_⟩⟩
    · rintro ⟨ir,bad⟩
      haveₛ⟨Q,qx,hit⟩ := lev.unfold_l.2.1.2 _ ir _ xx
      haveₛ⟨w,key⟩ := pc_triple_exists_l k (v 0) x Q
      exact ⟨w,⟨v 0,ir,x,xx,Q,qx,hit,key⟩,Q,qx,key,(test ir hit).mpr bad⟩
    rintro ⟨w,⟨i,ir,y,_,t,_,hit,key⟩,Q,_,tag,bad⟩
    have pair : Rd_triple_d w (v 0) x Q := tag
    obtain ⟨rfl,rfl,rfl⟩ := pair.unique_l key
    exact ⟨ir,(test ir hit).mp bad⟩
  rintro v _ ⟨i,ix,ir,bad⟩
  refine ⟨i,ix,⟨ir,bad⟩,fun a _ => ⟨fun h => ?_,fun e => ?_⟩⟩
  · exact h.2.unique_l k (ord.mem h.1) (ord.mem ir) bad
  · subst a
    exact ⟨ir,bad⟩

end YesMetaZFC.SetTheory.InnerModel

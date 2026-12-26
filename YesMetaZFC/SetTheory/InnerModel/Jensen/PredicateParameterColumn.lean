import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelFormula
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureQuery

/-! # 只用一个自然数指定理论查询列
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X Y c e R S j i x y a b A z t h q u v w η B s : M.Domain}
variable {K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ Rth_label_d.unique_l (a : Rth_label_d X j x) (b : Rth_label_d X j y) : x = y := by
  haveₛ⟨s,_,z,_,hz,tag,⟨w,key,ws⟩,all⟩ := a
  haveₛ⟨t,_,u,_,hu,tag',⟨q,cell,qt⟩,more⟩ := b
  obtain rfl := num_unique_l Z.1 hz hu
  have eq := Z.1.eq_of_same_members s t fun i =>
    ⟨fun h => (I.unique cell (all _ h)) ▸ qt,fun h => (I.unique key (more _ h)) ▸ ws⟩
  exact I.unique (eq ▸ tag) tag'

variable (hs : Spred_d I c X B R) (tr : M.TransitiveSet X)
include hs tr

/-- 由序数编号恢复统一查询列。只用等式、有界检查和两个存在量词。 -/
theoremₛ rj_label_l (ht : Spred_d I e Y A S) (ty : M.TransitiveSet Y) :
    Rj_form_d hs ht (l := 2) (fun v => Rth_label_d X (v 0) (v 1))
      (fun v => Rth_label_d Y (v 0) (v 1)) := by
  let Φ := fun v : Fin 4 → M.Domain => Num_d 0 (v 0) ∧ KPair_d M (v 3) (v 2) (v 1) ∧
    Rd_entry_d (v 0) (v 0) (v 1) ∧ ∀ w, M.mem w (v 1) → KPair_d M w (v 0) (v 0)
  have part : Rj_form_d hs ht Φ Φ := by
    refine rj_delta_l Z hs ht tr ty
      (set! (z s j t) ⟪⌜num0_m 0⌝ₚ(z) ∧ ⌜kpair0_m⌝ₚ(t,j,s) ∧ ⌜rd_entry0_m⌝ₚ(z,z,s) ∧
        ∀ w ∈ s, ⌜kpair0_m⌝ₚ(w,z,z)⟫)
      (.conj (num0_delta_l ..) (.conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..)
        (.forallMem _ (kpair0_delta_l ..))))) (by closedₛ) ?_
    intro η
    simp only [Formula.satisfies_conj_iff,Formula.satisfies_forallMem_iff,num0_sat_l Z.1,
      kpair0_sat_l Z.1,rd_entry0_sat_l Z.1]
    rfl
  exact part.ex_l.ex_l

theoremₛ rp_label_l : Rp_form_d hs (l := 2) (fun v => Rth_label_d X (v 0) (v 1)) :=
  (rj_label_l Z hs tr hs tr).left_l

end YesMetaZFC.SetTheory.InnerModel

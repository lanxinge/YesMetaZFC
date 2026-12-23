import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Witness
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportCollapse

/-! # 正次数代表区分商中不同的元素
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R d P i x y r A n z t h H F q p u v α : M.Domain}
variable {B L K : M.Domain}

variable {kind : Ru_kind M}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

variable (src : Eu_base_d k ω c X B R d H P kind)
include Z src
variable (base : Ew_source_d k ω d L H F)
    (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (old : Rs_def_d src.model (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)))
include base oa lx old

/-- 在坍塌之前，任一真的差集已有同级名字作为区分见证。 -/
theoremₛ Eu_base_d.separates_l : Ew_separates_d ω d L P X F := by
  intro p q np nq imp
  let ps : Fin 2 → M.Domain := Fin.cases p (fun _ => q)
  let Φ := fun v : Fin 3 → M.Domain => M.mem (v 0) (v 1) ∧ ¬ M.mem (v 0) (v 2)
  have nodes : ∀ i, Eg_word_d ω P d L X (ps i) := by rowₛ
  have tr := ja_value_trans_l K lx
  haveₛ⟨z,zx⟩ := src.model.1.2.1
  have test : Rs_def_d src.model Φ := by
    apply rs_delta_l Z src.model tr envₛ[z] (by rowₛ) (set! (x p q _) ⟪x ∈ p ∧ x ∉ q⟫)
      (.conj (.mem ..) (.neg (.mem ..))) (by closedₛ)
    intro v
    simp only [Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,Formula.satisfies_neg_iff]
    rfl
  rcases src.decide_l Z base nodes (src.first_l Z test.exists_l) with yes | no
  · haveₛ⟨r,nr,hit⟩ := src.witness_l Z base nodes oa lx old test yes
    have rp : Ew_cmp_d false ω d L F r p := by
      apply (ew_cmp_iff_l false).mpr
      refine Ew_big_d.mono_l hit (fun e fe h u x ru px => ?_)
      haveₛ⟨y,_,qy,_⟩ := nq.value_l k fe
      exact (h (Fin.cases u (Fin.cases x (fun _ => y))) (Fin.cases ru (Fin.cases px fun _ => qy))).1
    haveₛ⟨e,fe,h,edge⟩ := Ew_big_d.compatible_l Z base src.omega hit ((ew_cmp_iff_l false).mp (imp r nr rp))
    haveₛ⟨x,_,px,_⟩ := np.value_l k fe
    haveₛ⟨y,_,qy,_⟩ := nq.value_l k fe
    haveₛ⟨u,_,ru,_⟩ := nr.value_l k fe
    let v : Fin 3 → M.Domain := Fin.cases u (Fin.cases x (fun _ => y))
    have ok : Φ v := h v (by rowₛ)
    exact (ok.2 (edge u y ru qy)).elim
  refine Ew_big_d.mono_l no (fun e fe h x y px qy t tx => Classical.byContradiction fun miss => ?_)
  haveₛ⟨u,ux,_,same⟩ := np.value_l k fe
  have xx : M.mem x X := same _ px ▸ ux
  let v : Fin 2 → M.Domain := Fin.cases x fun _ => y
  exact h v (by rowₛ) ⟨t,tr _ xx _ tx,tx,miss⟩

end YesMetaZFC.SetTheory.LargeCardinal

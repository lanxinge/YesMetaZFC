import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformPrevious
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeBlock

/-! # 整表中单个条目的复杂度
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R i a A n z t h D p v α η E B T N τ θ : M.Domain}
variable {K : M.Domain}

/-- 未截到投射的条目真值。无论整表是否属于载体，真值都可在背景中询问。 -/
abbrev Rk_line_d (l : M.Models KP) (ω c X : M.Domain) (g : Ru_kind M) (a p z : M.Domain) : Prop :=
  match g with
  | .one => Ra_mc_row_d l ω c X a p z
  | .step _ _ E τ => ∃ t, Rth_positive_d l ω c X E τ a p t ∧ M.mem z t

variable {g : Ru_kind M}

theoremₛ Rk_prev_d.read_l {l : M.Models KP} (prior : Rk_prev_d l ω c X θ D g)
    (hit : Rth_at_d D a p T) : M.mem z T ↔ Rk_line_d l ω c X g a p z := by
  cases g with
  | one => exact ((Rth_base_d.read_l prior.row).mp hit).2.2.2 z
  | step _ _ E τ =>
    have tab := ((Rth_next_d.read_l prior.row).mp hit).2.2.2
    exact ⟨fun h => ⟨T,tab,h⟩,fun ⟨_,other,h⟩ => (Rth_positive_d.unique_l other tab) ▸ h⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl
variable (prior : Rk_prev_d k ω c X θ D g)
include prior

/-- 低级条目仍是本级的正问题，因此可以与名字的定义合并。
这里不要求能够在同一级检验整张表的正确性。 -/
theoremₛ Rk_prev_d.line_l :
    Ru_def_d hs g (n := 3) (fun v => Rk_line_d k ω c X g (v 1) (v 2) (v 0)) := by
  cases g with
  | one =>
    haveₛ⟨φ,s1,hc,read⟩ := ra_mc_formula_l Z hw
    refine (rs_sat_def_l hs s1 hc).congr_l fun v inside => ?_
    let N := smdl_structure_l I (R := R) hs.1.2.1
    let η : Env N 3 := ⟨fun i => ⟨v i,inside i⟩,fun _ => ⟨v 0,inside 0⟩⟩
    exact (rs_sat_iff_l hs hc η).trans (read oa lx hs cl η)
  | step _ _ E τ =>
    haveₛ⟨⟨_,stage⟩,_⟩ := prior
    haveₛ⟨_,_,_,_,_,height,sub⟩ := stage.layer.initial
    have low : M.MemberSubset τ X := fun _ h => sub _ ((height _).mp h).1
    haveₛ⟨φ,s1,hc,read⟩ := rg_block_formula_l Z hw
    have test := stage.layer.theory.case_l Z hs (ja_value_trans_l K lx) s1 hc
    refine test.exists_l.exists_l.exists_l.congr_l fun v inside => ?_
    haveₛ⟨T,tab⟩ := rth_positive_exists_l Z hw c X E τ (v 1) (v 2)
    have row := read oa lx hs cl low (inside 1) (inside 2) tab (v 0) (inside 0)
    have eq : (fun i : Fin 3 => [v 0,v 1,v 2].get i) = v := by rowₛ
    rw [eq] at row
    refine row.symm.trans ⟨fun h => ⟨T,tab,h⟩,?_⟩
    rintro ⟨_,other,h⟩
    exact Rth_positive_d.unique_l other tab ▸ h

end YesMetaZFC.SetTheory.InnerModel

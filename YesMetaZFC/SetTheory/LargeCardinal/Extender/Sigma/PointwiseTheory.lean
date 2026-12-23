import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Witness
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeTable
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradePromotion

/-! # 高次代表的逐点完整理论
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R d P i x r A n z t h H D F q p v w m : M.Domain}
variable {B L T σ τ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 在尚未坍塌的高次商中，只要输入界在一个正条件上低于所查级的投射，
便有同次数的名字逐点给出相应的低级整表。 -/
theoremₛ Eu_base_d.pointwise_l (src : Eu_base_d k ω c X B R d H P (.step θ m D σ))
    (lev : Rth_level_d k ω c X θ n A τ) (nm : M.MemberSubset n m)
    (base : Ew_source_d k ω d L H F)
    (np : Eg_word_d ω P d L X p) (nq : Eg_word_d ω P d L X q)
    (bound : Ew_big_d ω d L F (fun e => ∀ i, Ew_value_d d L p e i → M.mem i τ)) :
    ∃ r, Eg_word_d ω P d L X r ∧ Ew_big_d ω d L F (fun e => ∀ i x t,
      Ew_value_d d L p e i → Ew_value_d d L q e x → Ew_value_d d L r e t →
        M.mem i τ ∧ Rth_at_d A i x t) := by
  haveₛ⟨ht,stage⟩ := src.ready
  haveₛ⟨_,_,_,_,_,_,_,_,cut⟩ := src.levels
  haveₛ⟨z,zx⟩ := src.model.1.2.1
  have ot := (ht.nonempty_limit_l Z cut.ordinal cut.level zx).1
  haveₛ⟨query,sel⟩ := lev.table_test_l Z src.model (ja_value_trans_l K cut.level)
  have test := query.raise_l Z src.omega cut.ordinal cut.level src.model src.amenable ot
    (fun _ h => ((ht _).mp h).1) stage.layer.theory stage.previous stage.layer.wide lev nm
  let ps : Fin 2 → M.Domain := Fin.cases p (fun _ => q)
  have nodes : ∀ i, Eg_word_d ω P d L X (ps i) := by rowₛ
  let Φ := fun v : Fin 3 → M.Domain => M.mem (v 1) τ ∧ Rth_at_d A (v 1) (v 2) (v 0)
  have yes : Eu_true_d ω d L F ps (fun v => ∃ t, M.mem t X ∧ Φ (Fin.cases t v)) := by
    refine bound.mono_l fun e fe h v eval => ?_
    have lo : M.mem (v 0) τ := h _ (eval 0)
    haveₛ⟨x,xx,_,unit⟩ := nq.value_l k fe
    have vx : M.mem (v 1) X := unit _ (eval 1) ▸ xx
    haveₛ⟨T,tx,hit⟩ := lev.unfold_l.2.1.2 _ lo _ vx
    exact ⟨T,tx,lo,hit⟩
  haveₛ⟨r,nr,read⟩ := src.select_l Z base nodes (Φ := Φ) (Ψ := Φ) test sel yes
  refine ⟨r,nr,Ew_big_d.mono_l read fun e fe h i x t pi qx rt => ?_⟩
  let w : Fin 3 → M.Domain := Fin.cases t (Fin.cases i (fun _ => x))
  exact h w (by rowₛ)

end YesMetaZFC.SetTheory.LargeCardinal

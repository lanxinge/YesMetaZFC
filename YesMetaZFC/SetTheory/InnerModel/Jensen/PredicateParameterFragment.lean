import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterColumn
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeProjection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterDefault

/-! # 两份默认值共用一个低级理论输入
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j i x y a b z t p v η B K l : M.Domain}

/-- 给定列号 j，将共同默认值 v 拆成带相同参数 p 的两份默认值。
额外的集合只作存在见证，列号本身可放进低序数支持。 -/
def Rp_parts_d (X : M.Domain) (o : Bool) (j v p x y : M.Domain) : Prop :=
  if o then
    ∃ ω, M.mem ω X ∧ ∃ t, M.mem t X ∧ ∃ a, M.mem a X ∧ ∃ b, M.mem b X ∧ ∃ c, M.mem c X ∧
      (Omega0_d ω ∧ KPair_d M v p a ∧ KPair_d M x p b ∧ KPair_d M y p c) ∧
      Rth_label_d X j t ∧ Rg_part_d ω X t a b ∧ Rg_part_d ω X t a c
  else v = p ∧ x = p ∧ y = p

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ rp_parts_l (hs : Spred_d I c X B R) (tr : M.TransitiveSet X) (o : Bool) :
    Rp_form_d hs (l := 5) (fun z => Rp_parts_d X o (z 0) (z 1) (z 2) (z 3) (z 4)) := by
  cases o
  · refine rp_delta_l Z hs tr (set! (_ v p x y) ⟪v = p ∧ x = p ∧ y = p⟫)
      (.conj (.atom ..) (.conj (.atom ..) (.atom ..))) (by closedₛ) ?_
    intro η
    simp only [Formula.satisfies_conj_iff,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  have rules := rp_closed_l hs
  have key : Rp_form_d hs (l := 10) (fun z => Omega0_d (z 4) ∧ KPair_d M (z 6) (z 7) (z 2) ∧
      KPair_d M (z 8) (z 7) (z 1) ∧ KPair_d M (z 9) (z 7) (z 0)) := by
    refine rp_delta_l Z hs tr
      (set! (c b a _ ω _ v p x y) ⟪⌜omega0_m⌝ₚ(ω) ∧ ⌜kpair0_m⌝ₚ(v,p,a) ∧
        ⌜kpair0_m⌝ₚ(x,p,b) ∧ ⌜kpair0_m⌝ₚ(y,p,c)⟫)
      (.conj (omega0_delta_l ..) (.conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..)
        (kpair0_delta_l ..)))) (by closedₛ) ?_
    intro η
    simp only [Formula.satisfies_conj_iff,omega0_sat_l Z.1,kpair0_sat_l Z.1]
    rfl
  have label := rules.rename (rp_label_l Z hs tr) (fun i => ([5,3] : List (Fin 10)).get i)
  have part := rg_part_formula_l Z hs tr
  let slots (l : Fin 10) (i : Fin 4) := [2,l,4,3].get i
  have both := rules.conj (rules.rename part (slots 1)) (rules.rename part (slots 0))
  exact rules.ex (rules.ex (rules.ex (rules.ex (rules.ex (rules.conj key (rules.conj label both))))))

end YesMetaZFC.SetTheory.InnerModel

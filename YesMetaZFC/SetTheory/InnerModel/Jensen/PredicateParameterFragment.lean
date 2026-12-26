import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterColumn
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeProjection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterDefault

/-! # 两份默认值共用一个低级理论输入
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j i x y a b A z t p v η B K l : M.Domain}

/-- 两次查询分用独立的理论见证。一级不读低理论。 -/
def Rj_split_d (X : M.Domain) (o : Bool) (j a b c : M.Domain) : Prop :=
  if o then
    ∃ ω, M.mem ω X ∧ ∃ t, M.mem t X ∧ Omega0_d ω ∧
      Rth_label_d X j t ∧ Rg_part_d ω X t a b ∧ Rg_part_d ω X t a c
  else True

/-- 默认值还要携带同一个参数 p。 -/
def Rp_parts_d (X : M.Domain) (o : Bool) (j v p x y : M.Domain) : Prop :=
  if o then
    ∃ a, M.mem a X ∧ ∃ b, M.mem b X ∧ ∃ c, M.mem c X ∧
      (KPair_d M v p a ∧ KPair_d M x p b ∧ KPair_d M y p c) ∧ Rj_split_d X true j a b c
  else v = p ∧ x = p ∧ y = p

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ rj_split_l (hs : Spred_d I c X B R) (tr : M.TransitiveSet X)
    (ht : Spred_d I e Y A S) (ty : M.TransitiveSet Y) (o : Bool) :
    Rj_form_d hs ht (l := 4) (fun z => Rj_split_d X o (z 0) (z 1) (z 2) (z 3))
      (fun z => Rj_split_d Y o (z 0) (z 1) (z 2) (z 3)) := by
  cases o
  · refine rj_delta_l Z hs ht tr ty (set! (j _ _ _) ⟪j = j⟫) (.atom ..) (by closedₛ) ?_
    intro η
    exact (Formula.satisfies_extensionalEq_iff_eq Z.1 ..).trans (iff_true_intro rfl)
  have key : Rj_form_d hs ht (l := 6) (fun z => Omega0_d (z 1)) (fun z => Omega0_d (z 1)) :=
    rj_delta_l Z hs ht tr ty (set! (_ ω _ _ _ _) ⟪⌜omega0_m⌝ₚ(ω)⟫)
      (omega0_delta_l ..) (by closedₛ) (fun _ => omega0_sat_l Z.1 ..)
  have label := (rj_label_l Z hs tr ht ty).rename_l (fun i => ([2,0] : List (Fin 6)).get i)
  have part := rj_part_l Z hs tr ht ty
  let slots (l : Fin 6) (i : Fin 4) := [3,l,1,0].get i
  have both := (part.rename_l (slots 4)).and_l (part.rename_l (slots 5))
  exact (key.and_l (label.and_l both)).ex_l.ex_l

theoremₛ rp_parts_l (hs : Spred_d I c X B R) (tr : M.TransitiveSet X) (o : Bool) :
    Rp_form_d hs (l := 5) (fun z => Rp_parts_d X o (z 0) (z 1) (z 2) (z 3) (z 4)) := by
  cases o
  · refine rp_delta_l Z hs tr (set! (_ v p x y) ⟪v = p ∧ x = p ∧ y = p⟫)
      (.conj (.atom ..) (.conj (.atom ..) (.atom ..))) (by closedₛ) ?_
    intro η
    simp only [Formula.satisfies_conj_iff,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  have key : Rp_form_d hs (l := 8) (fun z => KPair_d M (z 4) (z 5) (z 2) ∧
      KPair_d M (z 6) (z 5) (z 1) ∧ KPair_d M (z 7) (z 5) (z 0)) := by
    refine rp_delta_l Z hs tr
      (set! (c b a _ v p x y) ⟪⌜kpair0_m⌝ₚ(v,p,a) ∧ ⌜kpair0_m⌝ₚ(x,p,b) ∧ ⌜kpair0_m⌝ₚ(y,p,c)⟫)
      (.conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (kpair0_delta_l ..))) (by closedₛ) ?_
    intro η
    simp only [Formula.satisfies_conj_iff,kpair0_sat_l Z.1]
    rfl
  have rules := rp_closed_l hs
  have split := (rj_split_l Z hs tr hs tr true).rename_l (fun i => ([3,2,1,0] : List (Fin 8)).get i)
  exact rules.ex (rules.ex (rules.ex (rules.conj key split.left_l)))

end YesMetaZFC.SetTheory.InnerModel

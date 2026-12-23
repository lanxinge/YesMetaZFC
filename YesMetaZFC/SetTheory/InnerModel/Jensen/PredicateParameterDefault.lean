import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterFormula
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCompositeName
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeLanguage

/-! # 固定标准参数包的纯公式生成
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R P i x y a z D p u v w η B s W ρ σ K : M.Domain}
variable {l : M.Domain}

/-- 允许的默认值。第一级直接读标准参数包 p，后继则另配一份实际低级整表。 -/
abbrev Rp_default_d (X : M.Domain) (g : Ru_kind M) (p v : M.Domain) : Prop :=
  match g with
  | .one => v = p
  | .step _ _ D σ => ∃ w, Rg_input_d X D σ w ∧ KPair_d M v p w

/-- y 有一份只用 p 和低序数的本级单值定义。 -/
def Rp_term_d {I : kpair_convention_l.Interpretation M} (ω ρ : M.Domain)
    (hs : Spred_d I c X B R) (g : Ru_kind M) (p y : M.Domain) : Prop :=
  ∃ P, M.mem P X ∧ Finite_d I ω P ∧ M.MemberSubset P ρ ∧
    ∃ Φ : M.Domain → M.Domain → M.Domain → Prop, Rp_form_d hs (l := 3) (fun v => Φ (v 0) (v 1) (v 2)) ∧
      ∀ z, M.mem z X → ((∃ u, M.mem u X ∧ Rp_default_d X g p u ∧ Φ z P u) ↔ z = y)

/-- 每个元素都能由 p、投射以下的一个内部有限序数集和本级的一条纯公式
唯一指定。公式可以随元素改变，不能再附加集合参数。 -/
def Rp_gen_d {I : kpair_convention_l.Interpretation M} (ω ρ : M.Domain)
    (hs : Spred_d I c X B R) (g : Ru_kind M) (p : M.Domain) : Prop :=
  ∀ y, M.mem y X → Rp_term_d ω ρ hs g p y

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ rp_run_l (hs : Spred_d I c X B R) :
    Rp_form_d hs (l := 5) (fun v => Rs_run_d hs (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  refine ⟨pr_swt_m,pr_swt_sigma1_l,pr_swt_closed_l,fun η =>
    (rs_sat_iff_l hs pr_swt_closed_l η).symm.trans (iff_of_eq ?_)⟩
  unfold Rs_run_d
  apply congrArg (Rs_sat_d hs pr_swt_m)
  rowₛ

/-- 一个有限序数集可以完整编码内部程序、槽号和有限实参列。
在层内只要求给出一个有界解码证书。 -/
def Rp_eval_d (l : M.Models KP) (hs : Spred_d (kp_pair_l l) c X B R) (x P p : M.Domain) : Prop :=
  ∃ a, M.mem a X ∧ ∃ i, M.mem i X ∧ ∃ s, M.mem s X ∧ ∃ W, M.mem W X ∧
    Ra_ns_d l W P a i s ∧ Rs_run_d hs x p a i s

theoremₛ rp_eval_l (hs : Spred_d I c X B R) (tr : M.TransitiveSet X) :
    Rp_form_d hs (l := 3) (fun v => Rp_eval_d k hs (v 0) (v 1) (v 2)) := by
  have rules := rp_closed_l hs
  have guard' : Rp_form_d hs (l := 7) (fun v => Ra_ns_d k (v 0) (v 5) (v 3) (v 2) (v 1)) :=
    rp_delta_l Z hs tr (set! (W s i a _ P _) ⟪⌜ra_ns_m⌝ₚ(W,P,a,i,s)⟫)
      (ra_ns_delta_l ..) (by closedₛ) (fun _ => ra_ns_sat_l k ..)
  let arg : Fin 5 → Fin 7 := fun i => [4,6,3,2,1].get i
  have test := rules.conj guard' (rules.rename (rp_run_l Z hs) arg)
  exact rules.ex (rules.ex (rules.ex (rules.ex test)))

end YesMetaZFC.SetTheory.InnerModel

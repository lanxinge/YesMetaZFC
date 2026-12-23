import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterJointInput
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterCode

/-! # 只带有限序数和固定参数的复合程序
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X c R S j P i x y a V z h p v w B Q s T U W K : M.Domain}
variable {l : M.Domain}

section
variable {I : kpair_convention_l.Interpretation M} (hs : Spred_d I c X B R)

/-- 代表求值的两种输入格式。一级直接用支撑串 s 作默认值。
更高次数从 v 中拆出原参数 p 和理论输入 w，在图的有序对上核验程序。 -/
def Rp_call_d (o : Bool) (y p h v a i s : M.Domain) : Prop :=
  ∃ w, M.mem w X ∧ ∃ z, M.mem z X ∧
    (if o then KPair_d M v p w ∧ KPair_d M z s y else v = p ∧ w = s ∧ z = y) ∧
    Rs_run_d hs z w a i h
end

section
variable (l : M.Models KP) (hs : Spred_d (kp_pair_l l) c X B R)

def Rp_last_d (o : Bool) (y p h v Q : M.Domain) : Prop :=
  ∃ a, M.mem a X ∧ ∃ i, M.mem i X ∧ ∃ s, M.mem s X ∧ ∃ W, M.mem W X ∧
    Ra_ns_d l W Q a i s ∧ Rp_call_d hs o y p h v a i s

/-- 两次求值共享参数 p。第一次由纯公式 Φ 算出 h，第二次读出支撑程序的值。
两次低级查询各有自己的默认值 x 和 w。 -/
def Rp_chain_d (o : Bool) (Φ : M.Domain → M.Domain → M.Domain → Prop) (y j P Q v : M.Domain) : Prop :=
  ∃ p, M.mem p X ∧ ∃ h, M.mem h X ∧ ∃ x, M.mem x X ∧ ∃ w, M.mem w X ∧
    Rp_parts_d X o j v p x w ∧ Φ h P x ∧ Rp_last_d l hs o y p h w Q

/-- 低序数支持 S 依次记下查询列号与两次求值的支持。 -/
def Rp_merge_d (o : Bool) (Φ : M.Domain → M.Domain → M.Domain → Prop) (y S v : M.Domain) : Prop :=
  ∃ U, M.mem U X ∧ ∃ j, M.mem j X ∧ ∃ T, M.mem T X ∧
  ∃ V, M.mem V X ∧ ∃ P, M.mem P X ∧ ∃ Q, M.mem Q X ∧
    (Ra_np_d U j T S ∧ Ra_np_d V P Q T) ∧ Rp_chain_d l hs o Φ y j P Q v
end

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hs : Spred_d I c X B R) (tr : M.TransitiveSet X)
include Z hs tr

theoremₛ rp_call_l (o : Bool) :
    Rp_form_d hs (l := 7) (fun v => Rp_call_d hs o (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  have rules := rp_closed_l hs
  let arg : Fin 5 → Fin 9 := fun i => [0,1,6,7,4].get i
  have run := rules.rename (rp_run_l Z hs) arg
  have guard' : Rp_form_d hs (l := 9) (fun v => if o then
      KPair_d M (v 5) (v 3) (v 1) ∧ KPair_d M (v 0) (v 8) (v 2)
      else v 5 = v 3 ∧ v 1 = v 8 ∧ v 0 = v 2) := by
    cases o
    · refine rp_delta_l Z hs tr (set! (z w y p _ v _ _ s) ⟪v = p ∧ w = s ∧ z = y⟫)
        (.conj (.atom ..) (.conj (.atom ..) (.atom ..))) (by closedₛ) ?_
      intro v
      simp only [Formula.satisfies_conj_iff,Formula.satisfies_extensionalEq_iff_eq Z.1]
      rfl
    exact rp_delta_l Z hs tr (set! (z w y p _ v _ _ s) ⟪⌜kpair0_m⌝ₚ(v,p,w) ∧ ⌜kpair0_m⌝ₚ(z,s,y)⟫)
      (.conj (kpair0_delta_l ..) (kpair0_delta_l ..)) (by closedₛ)
      (fun _ => (Formula.satisfies_conj_iff ..).trans (and_congr (kpair0_sat_l Z.1 ..) (kpair0_sat_l Z.1 ..)))
  exact rules.ex (rules.ex (rules.conj guard' run))

theoremₛ rp_last_l (o : Bool) :
    Rp_form_d hs (l := 5) (fun v => Rp_last_d k hs o (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  have rules := rp_closed_l hs
  have name : Rp_form_d hs (l := 9) (fun v => Ra_ns_d k (v 0) (v 8) (v 3) (v 2) (v 1)) :=
    rp_delta_l Z hs tr (set! (W s i a _ _ _ _ Q) ⟪⌜ra_ns_m⌝ₚ(W,Q,a,i,s)⟫)
      (ra_ns_delta_l ..) (by closedₛ) (fun _ => ra_ns_sat_l k ..)
  let arg : Fin 7 → Fin 9 := fun i => [4,5,6,7,3,2,1].get i
  have call := rules.rename (rp_call_l Z hs tr o) arg
  exact rules.ex (rules.ex (rules.ex (rules.ex (rules.conj name call))))

variable {Φ : M.Domain → M.Domain → M.Domain → Prop}
    (first : Rp_form_d hs (l := 3) (fun z => Φ (z 0) (z 1) (z 2)))
include first

theoremₛ rp_chain_l (o : Bool) :
    Rp_form_d hs (l := 5) (fun z => Rp_chain_d k hs o Φ (z 0) (z 1) (z 2) (z 3) (z 4)) := by
  have rules := rp_closed_l hs
  let parts : Fin 5 → Fin 9 := fun i => [5,8,3,1,0].get i
  let left : Fin 3 → Fin 9 := fun i => [2,6,1].get i
  let right : Fin 5 → Fin 9 := fun i => [4,3,2,0,7].get i
  have both := rules.conj (rules.rename first left) (rules.rename (rp_last_l Z hs tr o) right)
  exact rules.ex (rules.ex (rules.ex (rules.ex (rules.conj (rules.rename (rp_parts_l Z hs tr o) parts) both))))

theoremₛ rp_merge_l (o : Bool) :
    Rp_form_d hs (l := 3) (fun z => Rp_merge_d k hs o Φ (z 0) (z 1) (z 2)) := by
  have rules := rp_closed_l hs
  have pack : Rp_form_d hs (l := 9) (fun z => Ra_np_d (z 5) (z 4) (z 3) (z 7) ∧
      Ra_np_d (z 2) (z 1) (z 0) (z 3)) :=
    rp_delta_l Z hs tr
      (set! (Q P V T j U _ S _) ⟪⌜ra_np_m⌝ₚ(U,j,T,S) ∧ ⌜ra_np_m⌝ₚ(V,P,Q,T)⟫)
      (.conj (ra_np_delta_l ..) (ra_np_delta_l ..)) (by closedₛ)
      (fun _ => (Formula.satisfies_conj_iff ..).trans (and_congr (ra_np_sat_l k ..) (ra_np_sat_l k ..)))
  let arg : Fin 5 → Fin 9 := fun i => [6,4,1,0,8].get i
  have test := rules.conj pack (rules.rename (rp_chain_l Z hs tr first o) arg)
  exact rules.ex (rules.ex (rules.ex (rules.ex (rules.ex (rules.ex test)))))

end YesMetaZFC.SetTheory.InnerModel

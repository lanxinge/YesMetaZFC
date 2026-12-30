import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterFormula
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTaggedRelations
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAmenablePair

/-! # 无集合参数地核验构造谓词的截面 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X c e R j P x A t h D B Q T G z v n w l : M.Domain}
variable {η : M.Domain}

variable (e : Extensional M) in
/-- 构造谓词本身、原始拆行的第零列或反复归约时预留的第三列。
第 1、2 列留给主码和当前的理论真值。 -/
set_predicate Rwc_marker_d / rwc_marker_m (X A B) in M using e :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(A,B) ∨
    (∀ t ∈ X, ∀ w ∈ X, ra_tag_sat_l[0] (X,w,t) → (w ∈ B ↔ t ∈ A)) ∨
    (∀ t ∈ X, ∀ w ∈ X, ra_tag_sat_l[3] (X,w,t) → (w ∈ B ↔ t ∈ A))⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Ra_pair_pred_d.marker_l (k : M.Models KP) (pair : Ra_pair_pred_d X A P B) : Rwc_marker_d X A B := by
  refine .inr (.inl ?_)
  intro t tx w wx tag
  refine ⟨fun wb => ?_,fun ta => (pair w).mpr ⟨wx,.inl ⟨t,tx,tag,ta⟩⟩⟩
  rcases ((pair w).mp wb).2 with ⟨_,_,other,yes⟩ | ⟨_,_,other,_⟩
  · exact (other.unique_l k tag).2 ▸ yes
  exact (Nat.one_ne_zero (other.unique_l k tag).1).elim

variable (hs : Spred_d I c X B R) (tr : M.TransitiveSet X)
include Z hs tr

theoremₛ rp_cut_l : Rp_form_d hs (l := 2) (fun v => Ra_cut_d B (v 0) (v 1)) :=
  ⟨pr_cut_m (.bound 0) (.bound 1),.bounded (.cut ..),pr_cut_closed_l _ _ rfl rfl,
    fun η => pr_cut_term_sat_l I k hs tr η _ _⟩

private set_predicate Rs_box_d / rs_box_m (Q G T D z) in M :=
  ⟪D ⊆ T ∧ ∀ x ∈ T, ∃ w ∈ Q, kpair0_sat_l(w,z,x) ∧ (x ∈ D ↔ w ∈ G)⟫

omit Z hs tr in
private theoremₛ rs_box_delta_l {n} (Q G T D z : Term n) : (rs_box_m Q G T D z).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.iff (.mem ..) (.mem ..)))))

/-- 先取 {j} × T 上的混合谓词截面，然后逐项读取。把 j 写成固定的自然数式，
整个选值程序无需增加集合参数。 -/
theoremₛ Rnm_tagged_d.cut_pure_l {j : Nat} (cl : Ra_closed_d B X)
    (col : Rnm_tagged_d j X A B) :
    Rp_form_d hs (l := 2) (fun v => Ra_cut_d A (v 0) (v 1)) := by
  have rules := rp_closed_l hs
  have box : Rp_form_d hs (l := 5) (fun v => Num_d j (v 2) ∧ Rs_box_d (v 0) (v 1) (v 3) (v 4) (v 2)) :=
    rp_delta_l Z hs tr (set! (Q G z T D) ⟪⌜num0_m j⌝ₚ(z) ∧ ⌜rs_box_m⌝ₚ(Q,G,T,D,z)⟫)
      (.conj (num0_delta_l ..) (rs_box_delta_l ..)) (by closedₛ) (fun _ =>
        (Formula.satisfies_conj_iff ..).trans (and_congr (num0_sat_l Z.1 j ..) (rs_box_sat_l Z.1 ..)))
  have cap := rules.rename (rp_cut_l Z hs tr) (Fin.cases (0 : Fin 5) (fun _ => 1))
  refine rules.congr (rules.ex (rules.ex (rules.ex (rules.conj cap box)))) fun v inside => ?_
  constructor
  · rintro ⟨z,zx,G,_,Q,qx,cut,zero,sub,read⟩
    have key t (tt : M.mem t (v 0)) : M.mem t (v 1) ↔ M.mem t A := by
      haveₛ⟨w,wq,wt,eq⟩ := read _ tt
      exact eq.trans (((ra_cut_iff_l.mp cut _).trans (and_iff_right wq)).trans
        (col t (tr _ (inside 0) _ tt) w (tr _ qx _ wq) ⟨z,zx,zero,wt⟩))
    exact ra_cut_iff_l.mpr fun t => (and_iff_right_of_imp (sub t)).symm.trans (and_congr_right (key t))
  intro old
  haveₛ⟨z,zx,num⟩ := cl.1.numeral_l k (inside 0) j
  haveₛ⟨D,dx,one⟩ := cl.1.exists_l k .pair zx zx zx
  haveₛ⟨Q,qx,prod⟩ := ja_prod_l k cl.1 dx (inside 0)
  haveₛ⟨G,cut⟩ := ra_cut_exists_l k B Q
  refine ⟨z,zx,G,cl.2 _ qx _ cut,Q,qx,cut,num,fun _ h => (old.1 _ h).1,?_⟩
  intro t tt
  haveₛ⟨w,wt⟩ := I.total z t
  have wq := (prod w).mpr ⟨z,(one z).mpr (.inl rfl),t,tt,wt⟩
  have mark := col t (tr _ (inside 0) _ tt) w (tr _ qx _ wq) ⟨z,zx,num,wt⟩
  exact ⟨w,wq,wt,((ra_cut_iff_l.mp old _).trans (and_iff_right tt)).trans
    (mark.symm.trans ((ra_cut_iff_l.mp cut _).trans (and_iff_right wq)).symm)⟩

theoremₛ Rwc_marker_d.form_l (cl : Ra_closed_d B X) (marker : Rwc_marker_d X A B) :
    Rp_form_d hs (l := 2) (fun v => Ra_cut_d A (v 0) (v 1)) := by
  rcases marker with rfl | zero | three
  · exact rp_cut_l Z hs tr
  · exact Rnm_tagged_d.cut_pure_l Z hs tr cl (j := 0) zero
  exact Rnm_tagged_d.cut_pure_l Z hs tr cl (j := 3) three

end YesMetaZFC.SetTheory.InnerModel

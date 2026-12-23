import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaGraph
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAmenablePair

/-! # 混合语言中的谓词截面
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X c R P x A n z t h D v w B Q T G : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hs : Spred_d I c X B R) (tr : M.TransitiveSet X)
include Z hs tr

/-- 在带谓词结构中，截取当前谓词是有界操作。 -/
theoremₛ rs_cut_l : Rs_def_d hs (n := 2) (fun v => Ra_cut_d B (v 0) (v 1)) := by
  haveₛ⟨x,xx⟩ := hs.1.2.1
  exact ⟨0,⟨Fin.elim0,fun _ => ⟨x,xx⟩⟩,pr_cut_m (.bound 0) (.bound 1),
    .bounded (.cut ..),pr_cut_closed_l _ _ rfl rfl,fun _ => pr_cut_term_sat_l I k hs tr ..⟩

private set_predicate Rs_box_d / rs_box_m (Q G T D z) in M :=
  ⟪D ⊆ T ∧ ∀ x ∈ T, ∃ w ∈ Q, kpair0_sat_l(w,z,x) ∧ (x ∈ D ↔ w ∈ G)⟫

omit Z hs tr in
private theoremₛ rs_box_delta_l {n} (Q G T D z : Term n) : (rs_box_m Q G T D z).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.iff (.mem ..) (.mem ..)))))

/-- 在混合语言里恢复构造谓词的迹。只为给定 T 形成 {0} × T，
在这一个集合上截取混合谓词即可验证所有旧标号。 -/
theoremₛ Ra_pair_pred_d.cut_formula_l (cl : Ra_closed_d B X) (pair : Ra_pair_pred_d X A P B) :
    Rs_def_d hs (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)) := by
  haveₛ⟨x,xx⟩ := hs.1.2.1
  haveₛ⟨z,zx,zero⟩ := cl.1.numeral_l k xx 0
  have mark {w t} (wx : M.mem w X) (tx : M.mem t X) (wt : KPair_d M w z t) :
      M.mem t A ↔ M.mem w B := by
    have tag : Ra_tag_d 0 X w t := ⟨z,zx,zero,wt⟩
    refine ⟨fun ta => (pair _).mpr ⟨wx,.inl ⟨t,tx,tag,ta⟩⟩,fun wb => ?_⟩
    rcases ((pair w).mp wb).2 with ⟨_,_,other,yes⟩ | ⟨_,_,other,_⟩
    · exact (other.unique_l k tag).2 ▸ yes
    exact (Nat.one_ne_zero (other.unique_l k tag).1).elim
  have box : Rs_def_d hs (n := 4) (fun v => Rs_box_d (v 0) (v 1) (v 2) (v 3) z) :=
    rs_delta_l Z hs tr envₛ[z] (by rowₛ) (set! (Q G T D z) ⟪⌜rs_box_m⌝ₚ(Q,G,T,D,z)⟫)
      (rs_box_delta_l ..) (by closedₛ) (fun _ => rs_box_sat_l Z.1 ..)
  have cap := (rs_cut_l Z hs tr).reindex_l (Fin.cases (0 : Fin 4) (fun _ => 1))
  refine (cap.and_l box).exists_l.exists_l.congr_l fun v inside => ?_
  change (∃ G, M.mem G X ∧ ∃ Q, M.mem Q X ∧ Ra_cut_d B Q G ∧ Rs_box_d Q G (v 0) (v 1) z) ↔ _
  constructor
  · rintro ⟨G,_,Q,qx,cut,sub,read⟩
    have key t (tt : M.mem t (v 0)) : M.mem t (v 1) ↔ M.mem t A := by
      haveₛ⟨w,wq,wt,eq⟩ := read _ tt
      exact eq.trans (((ra_cut_iff_l.mp cut _).trans (and_iff_right wq)).trans
        (mark (tr _ qx _ wq) (tr _ (inside 0) _ tt) wt).symm)
    exact ra_cut_iff_l.mpr fun t => (and_iff_right_of_imp (sub t)).symm.trans (and_congr_right (key t))
  intro old
  haveₛ⟨D,dx,one⟩ := cl.1.exists_l k .pair zx zx zx
  haveₛ⟨Q,qx,prod⟩ := ja_prod_l k cl.1 dx (inside 0)
  haveₛ⟨G,cut⟩ := ra_cut_exists_l k B Q
  refine ⟨G,cl.2 _ qx _ cut,Q,qx,cut,(fun _ h => (old.1 _ h).1),fun t tt => ?_⟩
  haveₛ⟨w,wt⟩ := I.total z t
  have wq := (prod w).mpr ⟨z,(one z).mpr (.inl rfl),t,tt,wt⟩
  exact ⟨w,wq,wt,((ra_cut_iff_l.mp old _).trans (and_iff_right tt)).trans
    ((mark (tr _ qx _ wq) (tr _ (inside 0) _ tt) wt).trans
      ((ra_cut_iff_l.mp cut _).trans (and_iff_right wq)).symm)⟩

end YesMetaZFC.SetTheory.InnerModel

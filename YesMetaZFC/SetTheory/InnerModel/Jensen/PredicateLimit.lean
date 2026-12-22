import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLimitStep

/-! # 沿定向系统取直极限保持带谓词的 Σ₁ 初等性

向上搬运已有见证只用当前图。反向先把见证与原参数放到同一分量，
在该分量检验正文，再由过渡图反射整个量词。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {X A Y B f g j k' p' x y a b c d R S : M.Domain}
variable {U V P Q e h t : M.Domain} {n : Nat}
variable {L : M.Domain → M.Domain → M.Domain → Prop}

variable (k : M.Models KP)
local_alias "I" => kp_pair_l k
variable (cone : Pl_cone_d k L Y B) (sy : Spred_d I d Y B S)
include cone sy

theoremₛ Pl_cone_d.read_l {p : Formula 1 n} (h : Pr_limit_d p) : p.FreeClosed → Pl_read_d k L sy p := by
  induction h with
  | falsum =>
    intro _ _ _ _ _ _ _ _ _ _ _
    simp only [Formula.satisfies_falsum_iff]
  | truth =>
    intro _ _ _ _ _ _ _ _ _ _ _
    simp only [Formula.satisfies_truth_iff]
  | mem x y => exact fun c => cone.atom_l k sy x y c.1 c.2
  | neg _ ih =>
    intro cp _ _ _ _ _ sx leg ρ η par
    rw [Formula.satisfies_neg_iff,Formula.satisfies_neg_iff]
    exact not_congr (ih cp sx leg ρ η par)
  | conj _ _ ih jh | disj _ _ ih jh | imp _ _ ih jh | iff _ _ ih jh =>
    intro cp _ _ _ _ _ sx leg ρ η par
    have u := ih cp.1 sx leg ρ η par
    have v := jh cp.2 sx leg ρ η par
    first
    | exact (Formula.satisfies_conj_iff ..).trans ((and_congr u v).trans (Formula.satisfies_conj_iff ..).symm)
    | exact (Formula.satisfies_disj_iff ..).trans ((or_congr u v).trans (Formula.satisfies_disj_iff ..).symm)
    | exact (Formula.satisfies_imp_iff ..).trans ((imp_congr u v).trans (Formula.satisfies_imp_iff ..).symm)
    | exact (Formula.satisfies_iff_iff ..).trans ((iff_congr u v).trans (Formula.satisfies_iff_iff ..).symm)
  | all ok _ ih =>
    intro cp X A f c R sx leg ρ η par
    constructor
    · intro all
      apply (Formula.satisfies_forall_iff ..).mpr
      intro y
      obtain_dep ⟨U,P,g,e,Q,su,ξ,u,leg',eq,args⟩ := cone.lift_l k sy cp ok sx leg ρ η par y
      exact (ih cp su leg' (ξ.push u) (η.push y) args).mp ((Formula.satisfies_forall_iff ..).mp (eq.mp all) u)
    · intro all
      apply (Formula.satisfies_forall_iff ..).mpr
      intro x
      obtain_dep ⟨b,by',xb⟩ := (cone.inject leg).1.2.2 _ x.property
      exact (ih cp sx leg (ρ.push x) (η.push ⟨b,by'⟩) (Fin.cases xb par)).mpr
        ((Formula.satisfies_forall_iff ..).mp all ⟨b,by'⟩)
  | ex ok _ ih =>
    intro cp X A f c R sx leg ρ η par
    constructor
    · intro yes
      obtain_dep ⟨x,hx⟩ := (Formula.satisfies_exists_iff ..).mp yes
      obtain_dep ⟨b,by',xb⟩ := (cone.inject leg).1.2.2 _ x.property
      exact (Formula.satisfies_exists_iff ..).mpr
        ⟨⟨b,by'⟩,(ih cp sx leg (ρ.push x) (η.push ⟨b,by'⟩) (Fin.cases xb par)).mp hx⟩
    · intro yes
      obtain_dep ⟨y,hy⟩ := (Formula.satisfies_exists_iff ..).mp yes
      obtain_dep ⟨U,P,g,e,Q,su,ξ,u,leg',eq,args⟩ := cone.lift_l k sy cp ok sx leg ρ η par y
      exact eq.mpr ((Formula.satisfies_exists_iff ..).mpr ⟨u,(ih cp su leg' (ξ.push u) (η.push y) args).mpr hy⟩)

theoremₛ Pl_cone_d.elementary_l (sx : Spred_d I c X A R) (leg : L X A f) :
    Spred_s1map_d I c R d S f sx.1 sy.1 :=
  ⟨cone.inject leg,fun _ cp dp => cone.read_l k sy dp.limit_l cp sx leg⟩

end YesMetaZFC.SetTheory.InnerModel

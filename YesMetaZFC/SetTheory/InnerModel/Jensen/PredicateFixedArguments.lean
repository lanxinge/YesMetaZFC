import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedProjection

/-! # 低级二元问题的显式参数合并
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R P i x y b n z h D q p u v w χ B σ K : M.Domain}
variable {l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 把 p 和可变实参 y 合为 q 后，其余参数仅余有限自然数集。
后继行允许的低表 w 仍在 q 的外面。 -/
theoremₛ rz_default_l (hs : Spred_d I c X B R)
    (tr : M.TransitiveSet X) (cl : Rd_closed_d X) (px : M.mem p X)
    {g : Ru_kind M} (low : g.low X) {Φ : M.Domain → M.Domain → Prop}
    (test : Rz_def_d hs ω p g (n := 2) (fun v => Φ (v 0) (v 1))) :
    ∃ P, M.mem P X ∧ Finite_d I ω P ∧ M.MemberSubset P ω ∧
      ∃ Ψ : M.Domain → M.Domain → M.Domain → Prop,
        Rp_form_d hs (l := 3) (fun v => Ψ (v 0) (v 1) (v 2)) ∧
        ∀ x y q, M.mem x X → M.mem y X → KPair_d M q p y →
          (Φ x y ↔ ∃ u, M.mem u X ∧ Rp_default_d X g q u ∧ Ψ x P u) := by
  have rules := rp_closed_l hs
  cases g with
  | one =>
    haveₛ⟨P,Px,fin,sub,χ,form,read⟩ := test
    let Ψ := fun x P v => ∃ b, M.mem b X ∧ ∃ z, M.mem z X ∧ KPair_d M v b z ∧
      χ (fun i => [P,b,x,z].get i)
    have pair : Rp_form_d hs (l := 5) (fun v => KPair_d M (v 4) (v 1) (v 0)) :=
      rp_delta_l Z hs tr (set! (z b _ _ v) ⟪⌜kpair0_m⌝ₚ(v,b,z)⟫)
        (kpair0_delta_l ..) (by closedₛ) (fun _ => kpair0_sat_l Z.1 ..)
    let arg : Fin 4 → Fin 5 := fun i => [3,1,2,0].get i
    refine ⟨P,Px,fin,sub,Ψ,?_,fun x y q xx yx key => ?_⟩
    · refine rules.congr (rules.ex (rules.ex (rules.conj pair (rules.rename form arg)))) fun v _ =>
        exists_congr fun b => and_congr_right fun _ => exists_congr fun z =>
          and_congr_right fun _ => and_congr Iff.rfl (iff_of_eq (congrArg χ ?_))
      rowₛ
    have val : Φ x y ↔ χ (fun i => [P,p,x,y].get i) := by
      refine (read (fun i => [x,y].get i) (by rowₛ)).trans (iff_of_eq (congrArg χ ?_))
      rowₛ
    have qx := cl .opair p y p px yx px q (rd_opair_value_l Z.1 key)
    refine val.trans ⟨fun h => ⟨q,qx,rfl,p,px,y,yx,key,h⟩,?_⟩
    rintro ⟨u,_,same,b,_,z,_,tag,ok⟩
    change u = q at same
    subst u
    obtain ⟨rfl,rfl⟩ := I.injective key tag
    exact ok
  | step _ _ D σ =>
    haveₛ⟨φ,⟨P,Px,fin,sub,χ,form,read⟩,query⟩ := test
    let Ψ := fun x P v => ∃ q, M.mem q X ∧ ∃ w, M.mem w X ∧ ∃ b, M.mem b X ∧ ∃ z, M.mem z X ∧
      (KPair_d M v q w ∧ KPair_d M q b z) ∧ χ (fun i => [P,b,w,x,z].get i)
    have pair : Rp_form_d hs (l := 7) (fun v =>
        KPair_d M (v 6) (v 3) (v 2) ∧ KPair_d M (v 3) (v 1) (v 0)) :=
      rp_delta_l Z hs tr (set! (z b w q _ _ v) ⟪⌜kpair0_m⌝ₚ(v,q,w) ∧ ⌜kpair0_m⌝ₚ(q,b,z)⟫)
        (.conj (kpair0_delta_l ..) (kpair0_delta_l ..)) (by closedₛ)
        (fun _ => (Formula.satisfies_conj_iff ..).trans (and_congr (kpair0_sat_l Z.1 ..) (kpair0_sat_l Z.1 ..)))
    let arg : Fin 5 → Fin 7 := fun i => [5,1,2,4,0].get i
    refine ⟨P,Px,fin,sub,Ψ,?_,fun x y q xx yx key => ?_⟩
    · have both := rules.conj pair (rules.rename form arg)
      refine rules.congr (rules.ex (rules.ex (rules.ex (rules.ex both)))) fun v _ =>
        exists_congr fun q => and_congr_right fun _ => exists_congr fun w =>
        and_congr_right fun _ => exists_congr fun b => and_congr_right fun _ =>
        exists_congr fun z => and_congr_right fun _ => and_congr Iff.rfl (iff_of_eq (congrArg χ ?_))
      rowₛ
    have qx := cl .opair p y p px yx px q (rd_opair_value_l Z.1 key)
    let v : Fin 2 → M.Domain := fun i => [x,y].get i
    have val w (wx : M.mem w X) : φ (Fin.cases w v) ↔ χ (fun i => [P,p,w,x,y].get i) := by
      refine (read _ (Fin.cases wx (show ∀ i, M.mem (v i) X by rowₛ))).trans (iff_of_eq (congrArg χ ?_))
      rowₛ
    refine (query v (by rowₛ)).trans ⟨?_,?_⟩
    · rintro ⟨w,input,hit⟩
      have wx := input.mem_l Z cl low
      haveₛ⟨u,ux,qw⟩ := cl.pair_l k qx wx
      exact ⟨u,ux,⟨w,input,qw⟩,q,qx,w,wx,p,px,y,yx,⟨qw,key⟩,(val w wx).mp hit⟩
    rintro ⟨u,_,⟨w,input,qw⟩,_,_,_,wx,_,_,_,_,⟨tag,key'⟩,hit⟩
    obtain ⟨rfl,rfl⟩ := I.injective qw tag
    obtain ⟨rfl,rfl⟩ := I.injective key key'
    exact ⟨w,input,(val _ wx).mpr hit⟩

end YesMetaZFC.SetTheory.InnerModel

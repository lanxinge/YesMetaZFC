import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSequenceQueryEntry
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterFormula

/-! # 从组合参数取回条目和尾部
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X c e R j d P i x y a b z t h q p u v w η χ B : M.Domain}
variable {s K l : M.Domain}

theoremₛ Rz_frame_d.injective_l (e : Extensional M) (a : Rz_frame_d x p u) (b : Rz_frame_d y q u) :
    x = y ∧ p = q := by
  haveₛ⟨_,_,_,⟨_,s,t⟩,a⟩ := a
  haveₛ⟨_,_,_,⟨_,v,w⟩,b⟩ := b
  obtain ⟨rfl,rfl,rfl,rfl⟩ := a.unique_l b
  obtain rfl := kpair_unique_l M e s v
  exact ⟨kpair_unique_l M e t w,rfl⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hs : Spred_d I c X B R) (tr : M.TransitiveSet X)
include Z hs tr

/-- 拆出配在参数头部的三项，再复原原条目。所有拆出的分量都在载体内。 -/
theoremₛ rz_frame_l :
    Rp_form_d hs (l := 3) (fun v => Rz_frame_d (v 0) (v 1) (v 2)) := by
  have rules := rp_closed_l hs
  have form : Rp_form_d hs (l := 7) (fun v =>
      Rd_triple_d (v 4) (v 3) (v 2) (v 1) ∧ KPair_d M (v 0) (v 1) (v 5) ∧
      Rd_triple_d (v 6) (v 3) (v 2) (v 0)) := by
    refine rp_delta_l Z hs tr (set! (t s j i x p u)
      ⟪⌜rd_triple0_m⌝ₚ(x,i,j,s) ∧ ⌜kpair0_m⌝ₚ(t,s,p) ∧ ⌜rd_triple0_m⌝ₚ(u,i,j,t)⟫)
      (.conj (rd_triple0_delta_l ..) (.conj (kpair0_delta_l ..) (rd_triple0_delta_l ..)))
      (by closedₛ) ?_
    intro η
    simp only [Formula.satisfies_conj_iff,rd_triple0_sat_l Z.1,kpair0_sat_l Z.1]
    rfl
  refine rules.congr (rules.ex (rules.ex (rules.ex (rules.ex form)))) fun v inside => ⟨?_,?_⟩
  · rintro ⟨i,_,j,_,s,_,t,_,tag,sp,it⟩
    exact ⟨i,j,s,tag,t,sp,it⟩
  rintro ⟨i,j,s,tag,t,sp,w,jt,iw⟩
  haveₛ⟨ix,wx⟩ := iw.mem_l M tr (inside 2)
  haveₛ⟨jx,tx⟩ := jt.mem_l M tr wx
  exact ⟨i,ix,j,jx,s,(sp.mem_l M tr tx).1,t,tx,tag,sp,w,jt,iw⟩

/-- 将两个自由条目移到默认参数的头部，尾部 p 与实际查询 w 不动。 -/
theoremₛ rz_double_frame_l {χ : (Fin 5 → M.Domain) → Prop} (form : Rp_form_d hs χ) :
    ∃ Ψ : M.Domain → M.Domain → M.Domain → Prop,
      Rp_form_d hs (l := 3) (fun z => Ψ (z 0) (z 1) (z 2)) ∧
      ∀ {x y p w u v b}, M.mem x X → M.mem y X → M.mem p X → M.mem w X → M.mem u X →
        M.mem v X → Rz_frame_d y p u → Rz_frame_d x u v → KPair_d M b v w →
        ∀ i P, (Ψ i P b ↔ χ (fun j => [P,p,w,x,y].get j)) := by
  let Ψ := fun (_ : M.Domain) P b =>
    ∃ x, M.mem x X ∧ ∃ y, M.mem y X ∧ ∃ p, M.mem p X ∧
    ∃ w, M.mem w X ∧ ∃ v, M.mem v X ∧ ∃ u, M.mem u X ∧
      KPair_d M b v w ∧ Rz_frame_d y p u ∧ Rz_frame_d x u v ∧ χ (fun j => [P,p,w,x,y].get j)
  have rules := rp_closed_l hs
  have pair : Rp_form_d hs (l := 9) (fun z => KPair_d M (z 8) (z 1) (z 2)) :=
    rp_delta_l Z hs tr (set! (_ v w _ _ _ _ _ b) ⟪⌜kpair0_m⌝ₚ(b,v,w)⟫)
      (kpair0_delta_l ..) (by closedₛ) (fun _ => kpair0_sat_l Z.1 ..)
  have frame := rz_frame_l Z hs tr
  have a := rules.rename frame (fun i => ([4,3,0] : List (Fin 9)).get i)
  have d := rules.rename frame (fun i => ([5,0,1] : List (Fin 9)).get i)
  have body := rules.rename form (fun i => ([7,3,2,5,4] : List (Fin 9)).get i)
  have test := rules.conj pair (rules.conj a (rules.conj d body))
  refine ⟨Ψ,?_,?_⟩
  · refine rules.congr (rules.ex (rules.ex (rules.ex (rules.ex (rules.ex (rules.ex test))))))
      fun z _ => ?_
    refine exists_congr fun x => and_congr_right fun _ => exists_congr fun y => and_congr_right fun _ =>
      exists_congr fun p => and_congr_right fun _ => exists_congr fun w => and_congr_right fun _ =>
      exists_congr fun v => and_congr_right fun _ => exists_congr fun u => and_congr_right fun _ =>
      and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (iff_of_eq (congrArg χ ?_))))
    rowₛ
  intro x y p w u v b xx yx px wx ux vx yp xu vw i P
  refine ⟨?_,fun h => ⟨x,xx,y,yx,p,px,w,wx,v,vx,u,ux,vw,yp,xu,h⟩⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,tag,first,last,hit⟩
  obtain ⟨rfl,rfl⟩ := I.injective vw tag
  obtain ⟨rfl,rfl⟩ := xu.injective_l Z.1 last
  obtain ⟨rfl,rfl⟩ := yp.injective_l Z.1 first
  exact hit

end YesMetaZFC.SetTheory.InnerModel

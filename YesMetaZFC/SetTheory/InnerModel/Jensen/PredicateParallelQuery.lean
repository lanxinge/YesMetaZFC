import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelConjunction

/-! # 同一列读取源与目标的真理论
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S i x a b r A V z t h D F q p v : M.Domain}
variable {w B s T U G σ θ K l : M.Domain}

/-- 把低级理论作为默认值的第二分量，保留第一分量作为真正的集合参数。 -/
def Rj_lookup_d (X : M.Domain) (o : Bool) (F : (Fin 3 → M.Domain) → Prop) (x v : M.Domain) : Prop :=
  ∃ w, M.mem w X ∧ ∃ p, M.mem p X ∧
    (if o then KPair_d M v p w else v = p) ∧ F (Fin.cases p (Fin.cases w (fun _ => x)))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ Rj_form_d.lookup_l {sx : Spred_d I c X A R} {sy : Spred_d I e Y B S}
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (o : Bool)
    {F G : (Fin 3 → M.Domain) → Prop} (test : Rj_form_d sx sy F G) :
    Rj_form_d sx sy (l := 2) (fun v => Rj_lookup_d X o F (v 0) (v 1))
      (fun v => Rj_lookup_d Y o G (v 0) (v 1)) := by
  let Φ := fun v : Fin 4 → M.Domain => if o then KPair_d M (v 3) (v 0) (v 1) else v 3 = v 0
  have tag : Rj_form_d sx sy Φ Φ := by
    unfold Φ
    cases o
    · exact rj_delta_l Z sx sy tx ty (set! (p _ _ v) ⟪v = p⟫)
        (.atom ..) (by closedₛ) (fun _ => Formula.satisfies_extensionalEq_iff_eq Z.1 ..)
    exact rj_delta_l Z sx sy tx ty (set! (p w _ v) ⟪⌜kpair0_m⌝ₚ(v,p,w)⟫)
      (kpair0_delta_l ..) (by closedₛ) (fun _ => kpair0_sat_l Z.1 ..)
  have body := test.rename_l (fun i => ([0,1,2] : List (Fin 4)).get i)
  refine (tag.and_l body).ex_l.ex_l.congr_l (fun v _ => ?_) (fun v _ => ?_)
  all_goals
    refine exists_congr fun w => and_congr_right fun _ => exists_congr fun p => and_congr_right fun _ =>
      and_congr Iff.rfl (iff_of_eq ?_)
    apply congrArg
    rowₛ

/-- 一列对任意序数界都给出正确截面。 -/
theoremₛ Rth_query_d.lookup_l {g : Ru_kind M} (cx : Rd_closed_d X) (low : g.low X)
    (row : Ru_row_d k ω c X θ D g) (px : M.mem p X)
    {F : (Fin 3 → M.Domain) → Prop}
    (query : Rth_query_d k ω c X t (Rj_lookup_d X g.uses_table F))
    (oa : M.IsOrdinal a) (sub : M.MemberSubset a X) (tab : Rth_at_d D a p T) :
    Rd_entry_d x t T ↔ M.mem x a ∧ ∃ w, Rj_arg_d X g w ∧
      F (Fin.cases p (Fin.cases w (fun _ => x))) := by
  cases g with
  | one =>
    refine (query.base_l row tab oa sub).trans (and_congr_right fun _ => ?_)
    refine ⟨?_,fun ⟨w,wx,h⟩ => ⟨w,wx,p,px,rfl,h⟩⟩
    rintro ⟨w,wx,q,_,eq,ok⟩
    change p = q at eq
    exact ⟨w,wx,eq.symm ▸ ok⟩
  | step _ _ V σ =>
    refine (query.next_l cx low row tab oa sub).trans (and_congr_right fun _ => ?_)
    constructor
    · rintro ⟨b,bs,q,qx,U,ux,hit,v,⟨z,qu,r,bz,pr⟩,w,_,s,_,pair,h⟩
      change KPair_d M v s w at pair
      obtain ⟨rfl,rfl⟩ := I.injective pr pair
      exact ⟨r,⟨b,bs,q,qx,U,ux,hit,z,qu,bz⟩,h⟩
    rintro ⟨w,input,h⟩
    have wx := Rg_input_d.mem_l Z cx low input
    obtain ⟨b,bs,q,qx,U,ux,hit,z,qu,bz⟩ := input
    haveₛ⟨v,tag⟩ := I.total p w
    exact ⟨b,bs,q,qx,U,ux,hit,v,⟨z,qu,w,bz,tag⟩,w,wx,p,px,tag,h⟩

end YesMetaZFC.SetTheory.InnerModel

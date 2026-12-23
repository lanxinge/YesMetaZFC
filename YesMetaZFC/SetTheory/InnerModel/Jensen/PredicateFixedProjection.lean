import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedConjunction
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedJoinedQueries
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterColumn
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeKinds

/-! # 指定参数下的单表运算
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j d i A n z h D p u v α m B σ θ K : M.Domain}
variable {ω' l : M.Domain}

abbrev Rz_gate_d {I : kpair_convention_l.Interpretation M} (hs : Spred_d I c X B R)
    (ω p D σ : M.Domain) {n : Nat} (Φ : (Fin n → M.Domain) → Prop) : Prop :=
  Rdf_query_d X D σ (fun {_} => Rz_form_d hs ω p) Φ

abbrev Rz_def_d {I : kpair_convention_l.Interpretation M} (hs : Spred_d I c X B R)
    (ω p : M.Domain) (g : Ru_kind M) {n : Nat} (Φ : (Fin n → M.Domain) → Prop) : Prop :=
  match g with
  | .one => Rz_form_d hs ω p Φ
  | .step _ _ D σ => Rz_gate_d hs ω p D σ Φ

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 在指定参数语言内，查询列只消耗一个自然数，ω 则由有界公式认回。 -/
theoremₛ rz_part_l (hw : M.IsOmega ω) (hs : Spred_d I c X B R) (tr : M.TransitiveSet X)
    (wx : M.mem ω X) (vx : M.mem v X) (jw : M.mem j ω) (label : Rth_label_d X j v) :
    Rz_form_d hs ω p (l := 2) (fun z => Rg_part_d ω X v (z 0) (z 1)) := by
  have rules := rp_closed_l hs
  have omega : Rp_form_d hs (l := 6) (fun z => Omega0_d (z 1)) :=
    rp_delta_l Z hs tr (set! (_ ω _ _ _ _) ⟪⌜omega0_m⌝ₚ(ω)⟫)
      (omega0_delta_l ..) (by closedₛ) (fun _ => omega0_sat_l Z.1 ..)
  have name := rules.rename (rp_label_l Z hs tr) (fun i => ([2,0] : List (Fin 6)).get i)
  have part := rules.rename (rg_part_formula_l Z hs tr) (fun i => ([4,5,1,0] : List (Fin 6)).get i)
  have form := rules.ex (rules.ex (rules.conj omega (rules.conj name part)))
  refine ⟨j,tr _ wx _ jw,⟨j,jw,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩,hw.transitive k _ jw,
    _,form,fun z _ => ⟨fun h => ⟨ω,wx,v,vx,(omega0_iff_l K hw).mpr rfl,label,h⟩,?_⟩⟩
  rintro ⟨ω',_,u,_,other,key,hit⟩
  change Omega0_d ω' at other
  change Rth_label_d X j u at key
  obtain rfl := (omega0_iff_l K hw).mp other
  obtain rfl := label.unique_l Z key
  exact hit

variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include hw oa lx hs cl

theoremₛ Rg_level_d.fixed_rules_l (ht : Ra_height_d θ X)
    (layer : Rg_level_d k ω c X θ n D σ) (p : M.Domain) :
    Rdf_closed_d X (fun {_} => Rz_gate_d hs ω p D σ) := by
  haveₛ⟨_,_,_,_,_,height,sub⟩ := layer.initial
  have wx := sub _ ((height _).mp layer.wide).1
  exact layer.queries_l Z hw oa lx ht hs cl (rz_closed_l Z hw oa lx hs p)
    (fun _ _ => rz_part_l Z hw hs (ja_value_trans_l K lx) wx)

theoremₛ Ru_ready_d.fixed_rules_l {g : Ru_kind M} (ready : Ru_ready_d k ω c X d g)
    (p : M.Domain) :
    Rdf_closed_d X (fun {_} => Rz_def_d hs ω p g) := by
  cases g with
  | one => exact rz_closed_l Z hw oa lx hs p
  | step _ _ _ _ =>
    haveₛ⟨ht,stage⟩ := ready
    exact stage.layer.fixed_rules_l Z hw oa lx hs cl ht p

omit cl in
theoremₛ Ru_ready_d.fixed_first_l {g : Ru_kind M} (ready : Ru_ready_d k ω c X d g)
    {m : Nat} {Φ : (Fin m → M.Domain) → Prop} (test : Rz_form_d hs ω p Φ) :
    Rz_def_d hs ω p g Φ := by
  cases g with
  | one => exact test
  | step _ _ _ _ =>
    haveₛ⟨ht,stage⟩ := ready
    haveₛ⟨z,zx⟩ := hs.1.2.1
    have ot := (ht.nonempty_limit_l Z oa lx zx).1
    haveₛ⟨_,_,input,_⟩ := stage.layer.theory.input_l Z hw ot stage.layer.wide zx
    refine ⟨_,test.reindex_l Fin.succ,fun v _ => ?_⟩
    simp only [Fin.cases_succ]
    exact ⟨fun h => ⟨_,input,h⟩,fun ⟨_,_,h⟩ => h⟩

end YesMetaZFC.SetTheory.InnerModel

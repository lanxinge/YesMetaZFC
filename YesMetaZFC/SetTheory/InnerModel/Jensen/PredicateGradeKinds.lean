import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeStage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSection

/-! # 正次数图的运算
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R d f i y A n z h D u v α m B T U σ θ : M.Domain}
variable {K : M.Domain}

abbrev Ru_def_d {I : kpair_convention_l.Interpretation M} {n : Nat}
    (hs : Spred_d I c X B R) (g : Ru_kind M) (Φ : (Fin n → M.Domain) → Prop) : Prop :=
  match g with
  | .one => Rs_def_d hs Φ
  | .step _ _ D σ => Rg_def_d hs D σ Φ

abbrev Ru_graph_d (l : M.Models KP) (ω c X : M.Domain) (g : Ru_kind M) (f : M.Domain) : Prop :=
  match g with
  | .one => Ra_s1_subset_d (kp_pair_l l) ω c X X f
  | .step _ _ D σ => Rg_set_d l ω c X D σ f

/-- 只有次数自身背后的投射与表信息，不含关于商的假设。 -/
abbrev Ru_ready_d (l : M.Models KP) (ω c X d : M.Domain) (g : Ru_kind M) : Prop :=
  match g with
  | .one => ∃ σ, Ra_pr1_d l ω c X σ ∧ M.mem d σ
  | .step θ m D σ => Ra_height_d θ X ∧ Rg_stage_d l ω c X θ m D σ d

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl
variable {g : Ru_kind M} (support : Ru_ready_d k ω c X d g)
include support

theoremₛ Ru_ready_d.rules_l : Rdf_closed_d X (fun {_} => Ru_def_d hs g) := by
  cases g with
  | one => exact rs_closed_l hs
  | step θ m D σ =>
    obtain ⟨ht,stage⟩ := support
    exact stage.layer.rules_l Z hw oa lx ht hs cl

omit cl in
/-- 一级关系可以在任意允许的高次名字上使用。 -/
theoremₛ Ru_ready_d.first_l {m : Nat} {Φ : (Fin m → M.Domain) → Prop}
    (h : Rs_def_d hs Φ) : Ru_def_d hs g Φ := by
  cases g with
  | one => exact h
  | step θ n D σ =>
    obtain ⟨ht,stage⟩ := support
    haveₛ⟨z,zx⟩ := hs.1.2.1
    have ot := (ht.nonempty_limit_l Z oa lx zx).1
    haveₛ⟨_,_,input,_⟩ := stage.layer.theory.input_l Z hw ot stage.layer.wide zx
    exact h.raise_l input

theoremₛ Ru_ready_d.entry_l (graph : Ru_graph_d k ω c X g f) :
    Ru_def_d hs g (n := 2) (fun v => Rd_entry_d (v 0) (v 1) f) := by
  cases g with
  | one => exact Ra_s1_subset_d.entry_l Z hs hw oa lx cl graph
  | step θ n D σ =>
    obtain ⟨_,stage⟩ := support
    haveₛ⟨_,_,_,_,_,ht,sub⟩ := stage.layer.initial
    exact Rg_set_d.entry_l Z hw oa lx hs cl (fun i h => sub _ ((ht i).mp h).1) graph

theoremₛ Ru_ready_d.internal_l (fx : M.mem f X) : Ru_graph_d k ω c X g f := by
  have tr := ja_value_trans_l K lx
  have base := rs_internal_l Z hs hw tr fx
  cases g with
  | one => exact base
  | step θ n D σ =>
    have test := Ru_ready_d.first_l Z hw oa lx hs support (base.form_l Z hs hw oa lx cl)
    obtain ⟨_,stage⟩ := support
    haveₛ⟨_,_,_,_,_,ht,sub⟩ := stage.layer.initial
    exact Rg_def_d.code_l Z hw hs (fun i h => sub _ ((ht i).mp h).1) tr cl.1 test (tr _ fx)

theoremₛ Ru_ready_d.comp_l (ux : M.MemberSubset U X) (tx : M.MemberSubset T X)
    (ff : Fn0_d U T f) (fh : Fn0_d T X h) (fx : M.mem f X) (graph : Ru_graph_d k ω c X g h) :
    ∃ y, Cp0_d U T X f h y ∧ Ru_graph_d k ω c X g y := by
  cases g with
  | one =>
    have def' := rs_internal_l Z hs hw (ja_value_trans_l K lx) fx
    exact def'.comp_l Z hs hw oa lx cl ux tx ff fh graph
  | step θ n D σ =>
    obtain ⟨_,stage⟩ := support
    haveₛ⟨_,_,_,_,_,ht,sub⟩ := stage.layer.initial
    exact Rg_set_d.comp_l Z hw oa lx hs cl (fun i h => sub _ ((ht i).mp h).1) ux tx ff fh fx graph

end YesMetaZFC.SetTheory.InnerModel

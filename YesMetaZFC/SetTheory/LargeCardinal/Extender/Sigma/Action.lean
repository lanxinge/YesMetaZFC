import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Diagonal
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportExtension

/-! # 正次数商作用与低层的一致性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d f P x b δ A V H D F p α B J L : M.Domain}
variable {Q T U W G σ π θ K : M.Domain}

/-- 正次数商的作用保留低层的测度、临界点和各个有限支撑。
其中对角图对带谓词的一阶存在块初等。 -/
structure Eu_action_d (l : M.Models KP) (ω c X B R d H P L F G Q Y J b U S j : M.Domain) (kind : Ru_kind M) : Prop where
  quot : Eu_quot_d l ω c X B R d H P L F G Q Y J b U S kind
  diagonal : Ew_diag_d d L J j
  elementary : Spred_s1map_d (kp_pair_l l) c R b S j quot.source.model.1 quot.target.1
  seeds : Ew_seeds_d ω d L J
  critical : ∃ δ, Wd_crit_d (kp_pair_l l) X j d δ ∧ M.MemberSubset L δ
  trace : Eg_trace_d ω d L X j F

variable {kind : Ru_kind M}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 投射高于 d，故所有正次数代表与任意低层集合的交都在低层。 -/
theoremₛ Eu_base_d.sections_l (src : Eu_base_d k ω c X B R d H P kind)
    (f : M.Domain) (fp : M.mem f P) : Ra_closed_d f H := by
  haveₛ⟨_,_,_,lt,lh,_,_,_,cut⟩ := src.levels
  have def' : Ru_def_d src.model kind (n := 1) (fun v => M.mem (v 0) f) := by
    cases kind with
    | one =>
      exact Ra_s1_subset_d.form_l Z src.model src.omega cut.ordinal cut.level src.amenable
        ((src.pool f).mp fp)
    | step _ _ _ _ =>
      haveₛ⟨_,stage⟩ := src.ready
      haveₛ⟨_,_,_,_,_,ht,sub⟩ := stage.layer.initial
      exact Rg_set_d.form_l Z src.omega cut.ordinal cut.level src.model src.amenable
        (fun i h => sub _ ((ht i).mp h).1) ((src.pool _).mp fp)
  refine ⟨(ja_value_closed_l K lt.1 lh).1,fun D dh T part => ?_⟩
  haveₛ⟨V,vh,read⟩ := src.cut_l Z dh def' (Ψ := fun p => M.mem p f)
  exact ra_cut_unique_l Z.1 (ra_cut_iff_l.mpr read) part ▸ vh

/-- 在给定的低层实际边上认出正次数商的对角图及其低层限制。 -/
theoremₛ Eu_quot_d.action_l (u1 : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S kind)
    (edge : Eg_edge_d k ω H W π d L F) :
    ∃ j, Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind ∧
      M.IsRestrictionOf I π j H ∧ M.MemberSubset W Y ∧
      ∀ p x, Eg_denote_d ω H π d L H p x → Rd_entry_d p x J := by
  haveₛ⟨_,_,_,lt,lh,_,_,_,cut⟩ := u1.source.levels
  haveₛ⟨_,_,oa,lx,old⟩ := u1.order
  have sep := u1.source.separates_l Z u1.measures oa lx old
  have sub := ja_value_mono_l K cut.above lh cut.level
  have hw := u1.source.omega
  haveₛ⟨j,diag,elem⟩ := u1.diagonal_l Z
  haveₛ⟨seeds,res,wy,crit,trace,read⟩ := u1.raw.lift_l Z hw lt.1 lh sub (u1.source.internal_l Z)
    (u1.source.sections_l Z) edge u1.measures sep u1.collapse diag elem.inject.1
  exact ⟨j,⟨u1,diag,elem,seeds,crit,trace⟩,res,wy,read⟩

end YesMetaZFC.SetTheory.LargeCardinal

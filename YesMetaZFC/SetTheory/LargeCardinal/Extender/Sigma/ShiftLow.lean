import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.TopRow
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Theory

/-! # 实际作用行的识别与理论保真
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j d g P A V n H D F v α η μ m E J L c' : M.Domain}
variable {U G A' ρ σ θ R' K C l : M.Domain}

/-- 一级代表没有低表输入要命名。后继代表需要给本次作用的前一行提供低名字。 -/
abbrev Ej_low_d (l : M.Models KP) (ω : M.Domain) (sx : Spred_d (kp_pair_l l) c X A R)
    (g : Ru_kind M) : Prop :=
  match g with
  | .one => True
  | .step θ _ D σ => Eu_named_d l ω θ D σ sx

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {g : Ru_kind M} (src : Eu_action_d k ω c X A R d H P L F G V U J c' A' R' j g)
include Z

/-- 在坍塌以前从实际作用段和输入界认回代表行。
这里用临界点的唯一性质是它包含所有自然数。 -/
theoremₛ Eu_base_d.top_row_l (base : Eu_base_d k ω c X A R d H P g)
    (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d C α X)
    (old : Rs_def_d base.model (n := 2) (fun v => Ra_cut_d C (v 0) (v 1)))
    (hx : Ra_height_d θ X) (wd : M.MemberSubset ω d)
    (tag : Ru_at_d k ω c X θ n g) (lev : Rth_level_d k ω c X θ n E ρ) :
    Ru_top_d k ω c X θ d n E ρ g := by
  have hw := base.omega
  haveₛ⟨_,_,_,lim,lh,ht,dt,_,cut⟩ := base.levels
  have dx := ja_value_mono_l K cut.above lh cut.level _ ((ht _).mp dt).1
  have od := lim.1.mem dt
  have ot := (hx.nonempty_limit_l Z oa lx dx).1
  cases g with
  | one =>
    haveₛ⟨_,pr,dr⟩ := base.ready
    have wr := KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) od wd pr.1.transitive dr
    haveₛ⟨_,_,zero,top⟩ := pr.top_l Z hw oa lx base.model base.amenable hx old wr dr
    obtain rfl := num_unique_l Z.1 (show Num_d 0 n from tag) zero
    obtain ⟨rfl,rfl⟩ := lev.unique_l Z hw ot top.layer.theory
    exact top
  | step η m D σ =>
    obtain ⟨rfl,su,_⟩ := tag
    haveₛ⟨_,_,_,su',top⟩ := base.ready.2.top_l Z hw oa lx base.model base.amenable hx old
      ((hx _).mpr ⟨dx,od⟩) wd
    obtain rfl := Structure.SuccessorOf.eq Z.1 su su'
    obtain ⟨rfl,rfl⟩ := lev.unique_l Z hw ot top.layer.theory
    exact top

include src

theoremₛ Eu_action_d.shift_row_l (hx : Ra_height_d θ X)
    (tag : Ru_at_d k ω c X θ n g) (lev : Rth_level_d k ω c X θ n E ρ) :
    Ru_top_d k ω c X θ d n E ρ g := by
  haveₛ⟨_,_,oa,lx,old⟩ := src.quot.order
  haveₛ⟨_,crit,_⟩ := src.critical
  exact src.quot.source.top_row_l Z oa lx old hx
    (src.quot.source.omega.subset_limitOrdinal k (crit.limit_l Z (src.bounded_l Z))) tag lev

theoremₛ Eu_action_d.shift_keep_l (tag : Ru_at_d k ω c X θ n g)
    (top : Ru_top_d k ω c X θ d n E ρ g) (ht : Ra_height_d α U)
    (out : Rth_level_d k ω c' U α n D μ) (names : Ej_low_d k ω src.quot.source.model g) :
    Eu_preserve_d ω d L F J E θ D := by
  cases g with
  | one => exact src.quot.preserve_zero_l Z ht top.height top.prior.row (out.zero_l tag)
  | step _ _ _ _ =>
    obtain ⟨rfl,su,_⟩ := tag
    exact src.high_preserve_l Z su top ht out names

end YesMetaZFC.SetTheory.LargeCardinal

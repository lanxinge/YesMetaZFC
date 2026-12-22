import YesMetaZFC.SetTheory.LargeCardinal.Extender.DescentBound
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedQuotient
import YesMetaZFC.SetTheory.Collapse.RelationSequence

/-! # 下降列逃离每一张源内小表

不假设逆坍塌的源对可数列闭合。固定一张以 d 中元素为编号的部分函数表，
所有代表函数出现在表中的名字组成良基子关系。于是任何实际下降列都必须逃离该表。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

variable (hw : M.IsOmega ω) (ld : M.IsLimitOrdinal d) (lb : M.IsLimitOrdinal b)
    (lv : InnerModel.Ja_value_d A b V) (ht : Ra_height_d b V) (db : M.mem d b)
    (num : Ra_local_size_d d b V) (cut : Ra_power_cut_d A b V d β X)
    (map : Ra_delta_map_d k V W π) (dz : Rd_entry_d d ζ π) (seq : Fseq_space_d I ω ζ S)
    (fam : Es_family_d I π d ζ S F) (raw : Ew_raw_d ω d ζ X F G R)
include hw ld lb lv ht db num cut map dz seq fam raw

theoremₛ Ew_raw_d.indexed_wf_l (hx : M.mem h X) (fn : M.IsSetFunction I h)
    (ug : M.MemberSubset U G) (idx : ∀ p, M.mem p U → Ew_indexed_d d h p) : Wf_rel_d U R := by
  have agree := cut.agree_l Z hw lb lv ht db num
  obtain_dep ⟨G₀,R',Y,J,base,low,_,col,_,diag,im,_⟩ :=
    eg_derived_low_l Z hw lb.1 lv map dz ld.2.1 agree.small seq fam
  by_cases eq : V = X
  · subst X
    obtain_dep ⟨_,_,_,c,_⟩ := raw.interpret_l Z hw lb.1 lv map dz agree.small base (fam.trace_l Z seq V)
    exact fun B s => c.well_founded_l k B (fun x h => ug x (s x h))
  have vx : M.mem V X := by
    rcases KP.ordinal_trichotomy_l k lb.1 cut.ordinal with same | lt | gt
    · exact (eq (ja_value_unique_l K (same ▸ lv) cut.level)).elim
    · exact ja_value_mem_l K lt lv cut.level
    · exact (KP.mem_irrefl_d k β (cut.above _ gt)).elim
  have wb := KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) ld.1
    (hw.subset_limitOrdinal k ld) lb.1.transitive db
  obtain_dep ⟨Q,qv,space⟩ := ja_fseq_space_l Z hw lb lv ((ht ω).mp wb).1 agree.index
  obtain_dep ⟨D,dv,prod⟩ := ja_prod_l k (ja_value_closed_l K lb.1 lv).1 agree.index qv
  obtain_dep ⟨T,tx,tr,hh⟩ := ja_transitive_enclosure_l Z cut.level hx
  obtain_dep ⟨L,ll,rel⟩ := ew_links_l Z lb.1 lv cut.ordinal cut.level agree qv dv tx hx
  obtain_dep ⟨D',_,dd⟩ := im.inject.1.2.2 D dv
  obtain_dep ⟨L',_,out⟩ := im.inject.1.2.2 L ll
  have wf := cut.well_founded_l Z hw ld lb lv ht db num vx im dd out (rel.well_founded_l Z fn)
  intro B bu ne
  have node p (pb : M.mem p B) := (raw.node p).mp (ug p (bu p pb))
  obtain_dep ⟨p,pb,min⟩ := rel.minimal_l Z hw lb.1 lv agree.index base low col diag
    space prod tr hh dv dd out wf ne node (fun p h => idx p (bu p h))
  exact ⟨p,pb,fun q qb qp => min q qb ((raw.edge q p).mp qp).2.2⟩

theoremₛ Ew_raw_d.escape_l (fl : Fn0_d ω G L) (desc : Wf_desc_d R L)
    (hx : M.mem h X) (fn : M.IsSetFunction I h) :
    ∃ i p, Rd_entry_d i p L ∧ ¬ Ew_indexed_d d h p := by
  obtainₛ U,ran := ⟪ranₛ(L)⟫ via (fn0_function_l k fl)
  have ug : M.MemberSubset U G := fun p h => ((ran p).mp h).elim fun _ e => (fl.bound_l e).2
  apply Classical.byContradiction
  intro bad
  have idx p (pu : M.mem p U) : Ew_indexed_d d h p := by
    obtain_dep ⟨i,ip⟩ := (ran p).mp pu
    exact Classical.byContradiction fun no => bad ⟨i,p,ip,no⟩
  have wf := raw.indexed_wf_l Z hw ld lb lv ht db num cut map dz seq fam hx fn ug idx
  exact wf_no_desc_l Z hw wf (fl.retarget_l (fun i p ip => (ran p).mpr ⟨i,ip⟩)) desc

end YesMetaZFC.SetTheory.LargeCardinal

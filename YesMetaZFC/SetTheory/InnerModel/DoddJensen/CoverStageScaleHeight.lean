import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageScaleLimit

/-! # 对每个内部指标集的共尾度转移

相对 Jensen 层的高度 a 与临界点 κ 在任意内部指标集 J 上同时
有或同时没有无界函数。尤其不能以模型外可数性替代内部共尾数。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {κ v H a R ω : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

variable (p : M.Models KP) in
private set_predicate Dj_inj_level_d / dj_inj_level_m (v R F i b) in M
    using p,(kp_pair_l p),p.1 :=
  ⟪∃ D ξ, Ja_value_d(R,b,D) ∧ rd_entry0_sat_l(i,ξ,F) ∧
    ∃ f ∈ D, Formula.satisfies_isInjectionFromTo_iff(f,ξ,v)⟫

variable (p : M.Models KP) in
private set_predicate Dj_level_image_d / dj_level_image_m (R F i D) in M using p,p.1 :=
  ⟪∃ b, rd_entry0_sat_l(i,b,F) ∧ Ja_value_d(R,b,D)⟫

namespace Dj_scale_cut_d
variable (cut : Dj_scale_cut_d k κ v H) (la : M.IsLimitOrdinal a)
  (lh : Ja_value_d R a H)
include cut la lh

theoremₛ height_iff_l (lk : M.IsLimitOrdinal κ) (J : M.Domain) :
    Lr_wide_d J a ↔ Lr_wide_d J κ := by
  constructor
  · intro high F fn
    let ρ : Env M 3 := ⟨fun i => [v,R,F].get i,fun _ => F⟩
    let φ : BinarySchema 3 :=
      ⟨closedₛ dj_inj_level_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
    have read i b : φ.denote ρ i b ↔ Dj_inj_level_d k v R F i b :=
      readₛ dj_inj_level_sat_l k ..
    obtain_dep ⟨G,fg,val⟩ := ZFC.uniformize_formula_l I C φ ρ (X := J) (Y := a) (by
      intro i ij
      obtain_dep ⟨ξ,xk,ix⟩ := fn.2.1 i ij
      obtain_dep ⟨f,fh,inj⟩ := cut.1 ξ xk
      obtain_dep ⟨b,ba,D,ld,fd⟩ := (ja_limit_l K la lh f).mp fh
      exact ⟨b,ba,(read i b).mpr ⟨D,ξ,ld,ix,f,fd,inj⟩⟩)
    obtain_dep ⟨c,ca,top⟩ := high G (fn0_of_function_l k fg)
    obtain_dep ⟨E,le⟩ := ja_value_exists_l K R c
    obtain_dep ⟨p,pk,ceil⟩ := cut.2 E (ja_value_mem_l K ca le lh)
    obtain_dep ⟨q,qk,pq⟩ := lk.2.2 p pk
    refine ⟨q,qk,?_⟩
    intro i ξ ix
    obtain_dep ⟨b,_,ib⟩ := fg.2.2 i (fn.bound_l ix).1
    obtain_dep ⟨D,ξ',ld,ix',f,fd,inj⟩ := (read i b).mp (val i b ib)
    have eq := (fn0_function_l k fn).1.2 i ξ' ξ ix' ix
    subst ξ'
    have xk := (fn.bound_l ix).2
    rcases KP.ordinal_trichotomy_l k (lk.1.mem xk) (lk.1.mem pk) with eq | xp | px
    · exact eq.symm ▸ pq
    · exact (lk.1.mem qk).transitive p pq ξ xp
    have de := ja_value_mono_l K ((la.1.mem ca).transitive b (top i b ib)) ld le
    exact (ceil ξ xk px f (de f fd) inj).elim
  intro high F fn
  let ρ : Env M 2 := ⟨Fin.cases R (fun _ => F),fun _ => F⟩
  let φ : BinarySchema 2 := ⟨closedₛ dj_level_image_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  have read i D : φ.denote ρ i D ↔ Dj_level_image_d R F i D :=
    readₛ dj_level_image_sat_l k ..
  obtain_dep ⟨G,fg,val⟩ := ZFC.uniformize_formula_l I C φ ρ (X := J) (Y := H) (by
    intro i ij
    obtain_dep ⟨b,ba,ib⟩ := fn.2.1 i ij
    obtain_dep ⟨D,ld⟩ := ja_value_exists_l K R b
    exact ⟨D,ja_value_mem_l K ba ld lh,(read i D).mpr ⟨b,ib,ld⟩⟩)
  apply Classical.byContradiction
  intro none
  have cover f (fh : M.mem f H) : ∃ i D, Rd_entry_d i D G ∧ M.mem f D := by
    obtain_dep ⟨b,ba,E,le,fe⟩ := (ja_limit_l K la lh f).mp fh
    apply Classical.byContradiction
    intro missing
    apply none
    refine ⟨b,ba,?_⟩
    intro i c ic
    obtain_dep ⟨D,_,id'⟩ := fg.2.2 i (fn.bound_l ic).1
    obtain_dep ⟨c',ic',ld⟩ := (read i D).mp (val i D id')
    have eq := (fn0_function_l k fn).1.2 i c' c ic' ic
    subst c'
    have oc := la.1.mem (fn.bound_l ic).2
    rcases KP.ordinal_trichotomy_l k oc (la.1.mem ba) with eq | cb | bc
    · exact (missing ⟨i,D,id',(ja_value_unique_l K (eq.symm ▸ le) ld) ▸ fe⟩).elim
    · exact cb
    exact (missing ⟨i,D,id',ja_value_mono_l K (oc.transitive b bc) le ld f fe⟩).elim
  obtain_dep ⟨p,fp,miss⟩ := cut.spread_l C (fn0_of_function_l k fg) cover
  exact miss (high p fp)

end Dj_scale_cut_d
end YesMetaZFC.SetTheory.InnerModel

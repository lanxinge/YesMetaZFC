import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageUnbounded

/-! # 源层短单射把高度的共尾性精确转移到 κ

一份由内部集合 I 指标的层内元素族若在并集中收齐各 ξ 的短单射，
则 I 上可给出无界于 κ 的函数。后继 Jensen 层有 ω 个内部微步，
故 κ 的宽度排除后继层，余下极限情形给出两向的共尾性。 -/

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
private set_predicate Dj_inj_ceiling_d / dj_inj_ceiling_m (κ v F i b) in M
    using (kp_pair_l p),p.1 :=
  ⟪∃ D, rd_entry0_sat_l(i,D,F) ∧ ∀ ξ ∈ κ, b ∈ ξ →
    ∀ f ∈ D, ¬ Formula.satisfies_isInjectionFromTo_iff(f,ξ,v)⟫

namespace Dj_scale_cut_d
variable (cut : Dj_scale_cut_d k κ v H)
include cut

theoremₛ spread_l {J F}
    (fn : Fn0_d J H F) (cover : ∀ f, M.mem f H → ∃ i D, Rd_entry_d i D F ∧ M.mem f D) :
    ∃ G, Fn0_d J κ G ∧ ¬ ∃ γ, M.mem γ κ ∧ ∀ i y, Rd_entry_d i y G → M.mem y γ := by
  let ρ : Env M 3 := ⟨fun i => [κ,v,F].get i,fun _ => F⟩
  let φ : BinarySchema 3 :=
    ⟨closedₛ dj_inj_ceiling_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  have read i b : φ.denote ρ i b ↔ Dj_inj_ceiling_d k κ v F i b :=
    readₛ dj_inj_ceiling_sat_l k ..
  obtain_dep ⟨G,fg,val⟩ := ZFC.uniformize_formula_l I C φ ρ (X := J) (Y := κ) (by
    intro i ij
    obtain_dep ⟨D,dh,id'⟩ := fn.2.1 i ij
    obtain_dep ⟨b,bk,top⟩ := cut.2 D dh
    exact ⟨b,bk,(read i b).mpr ⟨D,id',top⟩⟩)
  refine ⟨G,fn0_of_function_l k fg,?_⟩
  rintro ⟨γ,gk,bd⟩
  obtain_dep ⟨f,fh,inj⟩ := cut.1 γ gk
  obtain_dep ⟨i,D,id',fd⟩ := cover f fh
  obtain_dep ⟨b,_,ib⟩ := fg.2.2 i (fn.bound_l id').1
  obtain_dep ⟨D',id'',ceil⟩ := (read i b).mp (val i b ib)
  exact ceil γ gk (bd i b ib) f ((fn0_function_l k fn).1.2 i D D' id' id'' ▸ fd) inj

theoremₛ limit_l (hw : M.IsOmega ω) (wk : Lr_wide_d ω κ)
    (oa : M.IsOrdinal a) (lh : Ja_value_d R a H) (ne : ∃ x, M.mem x H) :
    M.IsLimitOrdinal a := by
  rcases oa.classify Z.1 with zero | ⟨b,ob,succ⟩ | lim
  · obtain_dep ⟨x,xh⟩ := ne
    obtain_dep ⟨l,la,_⟩ := (ja_value_equation_l K lh x).mp xh
    exact (zero l la).elim
  · obtain_dep ⟨X,lx⟩ := ja_value_exists_l K R b
    have step := ja_successor_l K ob succ lx lh
    obtain_dep ⟨_,F,fn,_,_,inside,_,all⟩ :=
      ja_step_finite_l Z hw (ja_value_trans_l K lx) step
    have ff := (fn0_of_function_l k fn).retarget_l (fun i D id' => (inside i D id').1)
    obtain_dep ⟨G,fg,miss⟩ := cut.spread_l C ff (fun f h => (all f).mp h)
    exact (miss (wk G fg)).elim
  exact lim

end Dj_scale_cut_d
end YesMetaZFC.SetTheory.InnerModel

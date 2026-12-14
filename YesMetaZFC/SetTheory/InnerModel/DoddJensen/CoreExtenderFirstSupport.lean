import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderWellFounded
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderPull
import YesMetaZFC.SetTheory.Ord.DefinableMinimum

/-! # 首次不良基的坐标截断

从未搬动的坐标开始，直接在内部代表值集合中取极小元。反过来若有实际
下降，则在内部按坐标上界最小化。首个坏截断严格超过临界点，其中每条
内部下降列的坐标都不能有真初段界；这与最小值域序数是两个不同的极小化。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ δ β θ j X Y : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
variable (hw : M.IsOmega ω) (ck : Dj_core_d k ω κ)
  (r : Dj_frame_d k κ X θ Y j) (fix : ∀ u, M.mem u κ → Rd_entry_d u u j)
include hw ck r fix

theoremₛ Dj_frame_d.fixed_wf_l : Dj_long_wf_d k ω κ j κ := by
  apply (dj_long_wf_iff_l C hw ck).mpr
  rintro α _ ⟨G,T,tn,⟨L,gn⟩,rows,less⟩
  obtainₛ W,read := ⟪x ∈ α | ∃ i ∈ ω, ∃ g ∈ L, ∃ u ∈ κ, rd_entry0_sat_l(i,g,G) ∧
    rd_entry0_sat_l(i,u,T) ∧ rd_entry0_sat_l(u,x,g)⟫
  have val i (iw : M.mem i ω) : ∃ x g u, M.mem x W ∧ Rd_entry_d i g G ∧
      Rd_entry_d i u T ∧ Rd_entry_d u x g := by
    obtain_dep ⟨g,gl,ig⟩ := gn.2.1 i iw
    obtain_dep ⟨u,uk,iu⟩ := tn.2.1 i iw
    obtain_dep ⟨x,xa,ux⟩ := (rows i g ig).2.2.1 u uk
    exact ⟨x,g,u,(read x).mpr ⟨xa,i,iw,g,gl,u,uk,ig,iu,ux⟩,ig,iu,ux⟩
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  obtain_dep ⟨z,_,_,zw,_⟩ := val o ow
  obtain_dep ⟨x,xw,min⟩ := KP.mem_minimal_exists_d k (show ∃ y, M.mem y W from ⟨z,zw⟩)
  obtain_dep ⟨_,i,iw,f,_,u,_,if',iu,ux⟩ := (read x).mp xw
  obtain_dep ⟨l,step,lw⟩ := hw.1.2 i iw
  obtain_dep ⟨y,g,v,yw,lg,lv,vy⟩ := val l lw
  exact min y yw ((less i l f g u v step if' lg iu lv).fixed_l Z r fix
    (rows l g lg).2 (rows i f if').2 vy ux)

variable (p : M.Models KP) in
private set_predicate Dj_bad_support_d / dj_bad_support_m (ω κ j β) in M using p, p.1 :=
  ⟪∃ α, Formula.satisfies_isOrdinal_iff(α) ∧ Dj_long_desc_d(ω,κ,j,β,α)⟫

omit r fix in
/-- 一个内部下降反例给出最小坏截断及全部更短截断的实际良基性。 -/
theoremₛ dj_least_bad_support_l (od : M.IsOrdinal δ) (bad : ¬ Dj_long_wf_d k ω κ j δ) :
    ∃ b, M.IsOrdinal b ∧ M.MemberSubset b δ ∧ (∃ α, M.IsOrdinal α ∧ Dj_long_desc_d k ω κ j b α) ∧
      ∀ u, M.mem u b → Dj_long_wf_d k ω κ j u := by
  let φ : UnarySchema 3 := ⟨closedₛ dj_bad_support_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨fun i => [ω,κ,j].get i,fun _ => ω⟩
  have read i : φ.denote ρ i ↔ Dj_bad_support_d k ω κ j i := readₛ dj_bad_support_sat_l k ..
  have some' : Dj_bad_support_d k ω κ j δ := by
    apply Classical.byContradiction
    intro none
    exact bad ((dj_long_wf_iff_l C hw ck).mpr fun α oa desc => none ⟨α,oa,desc⟩)
  obtain_dep ⟨b,ob,h,min⟩ := ZF.ordinal_min_l Z φ ρ od ((read δ).mpr some')
  have sub : M.MemberSubset b δ := by
    rcases KP.ordinal_trichotomy_l k ob od with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact od.transitive b lt
    · exact (min δ gt ((read δ).mpr some')).elim
  exact ⟨b,ob,sub,(read b).mp h,fun u ub =>
    (dj_long_wf_iff_l C hw ck).mpr fun α oa d => min u ub ((read u).mpr ⟨α,oa,d⟩)⟩

/-- 每条下降列都穷尽最小坏截断。后继情形必须触及最后一个坐标。 -/
theoremₛ Dj_frame_d.bad_support_l (ok : M.IsOrdinal κ) (od : M.IsOrdinal δ)
    (bad : ¬ Dj_long_wf_d k ω κ j δ) :
    ∃ b, M.IsOrdinal b ∧ M.MemberSubset b δ ∧ M.mem κ b ∧ ¬ Lr_wide_d ω b ∧
      (∃ α, M.IsOrdinal α ∧ Dj_long_desc_d k ω κ j b α) ∧
      (∀ u, M.mem u b → Dj_long_wf_d k ω κ j u) ∧
      ∀ α F T, M.IsOrdinal α → Dj_long_chain_d k ω κ j b α F T →
        ∀ u, M.mem u b → ¬ Fn0_d ω u T := by
  obtain_dep ⟨b,ob,sub,⟨α,oa,F,T,chain⟩,min⟩ := dj_least_bad_support_l C hw ck od bad
  have far : ∀ β G S, M.IsOrdinal β → Dj_long_chain_d k ω κ j b β G S →
      ∀ u, M.mem u b → ¬ Fn0_d ω u S := by
    intro β G S ob' d u ub su
    exact (min u ub).no_chain_l C hw ck (F := G) (T := S) ob' ⟨su,d.2⟩
  have kb : M.mem κ b := by
    have low := r.fixed_wf_l C hw ck fix
    rcases KP.ordinal_trichotomy_l k ok ob with eq | lt | gt
    · exact ((show Dj_long_wf_d k ω κ j b from eq ▸ low).no_chain_l C hw ck oa chain).elim
    · exact lt
    · exact ((low.restrict_l C (ok.transitive b gt)).no_chain_l C hw ck oa chain).elim
  refine ⟨b,ob,sub,kb,?_,⟨α,oa,F,T,chain⟩,min,far⟩
  intro wide
  obtain_dep ⟨u,ub,bound⟩ := wide T chain.1
  exact far α F T oa chain u ub (chain.1.retarget_l bound)

end YesMetaZFC.SetTheory.InnerModel

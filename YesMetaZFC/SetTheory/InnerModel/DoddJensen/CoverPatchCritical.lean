import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPatchIndex

/-! # 在 K 后继分支找到同一次 κ² 测试的断点 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ τ κ η B j A Q U S P E F T H Y R a : M.Domain}
  {Φ : List Lr_formula}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
include Z

theoremₛ Dj_local_square_d.critical_l (p : Dj_local_square_d E H P)
    (cl : Rd_closed_d H) (ke : M.mem κ E)
    {f} (fh : M.mem f H) (fn : Fn0_d κ H f) :
    ∃ A, M.mem A E ∧ Dj_read_square_d κ f A (fun u v => Rd_entry_d u v P) := by
  obtain_dep ⟨V,vh,ran⟩ := cl.exists_l k .range fh fh fh
  refine p κ V f ke vh fh (fn.retarget_l fun i v iv => (ran v).mpr ⟨i,iv⟩) ?_
  intro u uv
  obtain_dep ⟨i,iu⟩ := (ran u).mp uv
  exact ⟨i,(fn.bound_l iu).1,iu⟩

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
  (bad : Dj_failure_d k ω μ τ T)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
local_alias "t" => (⟨τ,dj_core_ordinal_l Z τ bad.ordinal⟩ : D.Domain)
local_alias "d" => (⟨δ,dj_core_ordinal_l Z _ hd.1⟩ : D.Domain)
variable (next : D.IsHartogsNumber J t d)
  (gap : Ra_first_gap_d R η E a H Y) (eh : M.MemberSubset E H)
include hw inf hd bad g next gap eh

/-- 两个关系对 H 的全部旧代表函数均可在 E 中测量，而合成至少在
一个旧代表函数上给出 κ² 上的新关系。未假定这个合成代表属于 H。 -/
theoremₛ Dj_reduction_d.critical_matrix_l (rh : M.mem R H) :
    ∃ P Q₀ f A, M.mem P Y ∧ M.mem Q₀ Y ∧
      Dj_local_square_d E H P ∧ Dj_local_square_d E H Q₀ ∧
      M.mem f H ∧ Fn0_d κ H f ∧ M.mem A Y ∧ ¬ M.mem A H ∧
      ¬ M.mem A E ∧ M.MemberSubset A Q ∧
      Dj_read_square_d κ f A (Dj_middle_d H P Q₀) := by
  have kh := eh κ g.critical
  have h : Dj_host_d κ H := ⟨kh,R,a,gap.ordinal,gap.level⟩
  obtain_dep ⟨P,Q,W₀,D₀,f,A,py,qy,p,q,wh,de,fh,fn,onto,_,new,tab⟩ :=
    g.first_matrix_l C hw inf hd bad gap eh rh
  have missing := tab.no_local_l Z h (eh D₀ de) wh fh fn new
  have ne : ∃ x, M.mem x W₀ := Classical.byContradiction fun empty =>
    missing ⟨κ,kh,fun x xw => (empty ⟨x,xw⟩).elim⟩
  obtain_dep ⟨e,ee,inj⟩ :=
    g.index_l Z hw hd.1 bad.ordinal ((hd.2 ω (hw.isOrdinal k)).mpr inf.2) next de
  obtain_dep ⟨f',fh',fn',onto'⟩ := h.reindex_onto_l Z (eh D₀ de) wh fh fn onto ne (eh e ee) inj
  have host : Dj_host_d H Y := by
    obtain_dep ⟨b,ob,ab⟩ := KP.ordinal_successor_l k gap.ordinal
    obtain_dep ⟨J,lj⟩ := ja_value_exists_l (ZF.models_kpi_l Z) R b
    have eq := ja_step_unique_l (ZF.models_kpi_l Z) gap.step
      (ja_successor_l (ZF.models_kpi_l Z) gap.ordinal ab gap.level lj)
    exact ⟨(ja_step_spec_l (ZF.models_kpi_l Z) gap.step).2.2,R,b,ob,eq.symm ▸ lj⟩
  have hy := (ja_step_spec_l (ZF.models_kpi_l Z) gap.step).2.1
  obtain_dep ⟨S,sy,read⟩ := dj_patch_middle_l Z host py qy
  have tr := h.trans_l Z W₀ wh
  obtain_dep ⟨A',ay',tab'⟩ := host.pull_square_l Z (hy κ kh) (hy W₀ wh) (hy f' fh')
    fn' sy (fun u uw v vw => read u (tr u uw) v (tr v vw))
  have out : ¬ M.mem A' H := fun ah => missing (h.push_square_l Z kh wh fh' onto' ah tab')
  exact ⟨P,Q,f',A',py,qy,p,q,fh',fn'.retarget_l (fun _ v iv => tr v (fn'.bound_l iv).2),
    ay',out,fun ae => out (eh A' ae),fun z za => (g.square z).mpr (tab'.1 z za),tab'⟩

end YesMetaZFC.SetTheory.InnerModel

import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPatchMatrix

/-! # 壳的首缺口给出一张真实外逸的合成矩阵

同一对后继关系在任一 H 内满射（指标域在 E）上都有 E 内的矩阵，
它们的关系合成却至少在一张这样的满射上没有 H 内矩阵。
合成的中间量遍历整个 H；不是两张小矩阵之间的有限运算。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ τ κ η B j A Q U S P E F T H Y R a : M.Domain}
  {Φ : List Lr_formula}

/-- 所有以 E 为指标的 H 内满射上的实际矩阵，允许所测关系在 H 之外。 -/
def Dj_local_square_d (E H P : M.Domain) : Prop :=
  ∀ D W f, M.mem D E → M.mem W H → M.mem f H → Fn0_d D W f →
    (∀ x, M.mem x W → ∃ i, M.mem i D ∧ Rd_entry_d i x f) →
    ∃ A, M.mem A E ∧ Dj_read_square_d D f A (fun u v => Rd_entry_d u v P)

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ dj_patch_middle_l (t : Dj_host_d H Y) (py : M.mem P Y) (qy : M.mem Q Y) :
    ∃ A, M.mem A Y ∧ Dj_on_d H A (Dj_middle_d H P Q) := by
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ dj_middle_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ dj_middle_delta_l .. }
  let ρ : Env M 3 := ⟨Fin.cases H (Fin.cases P (fun _ => Q)), fun _ => H⟩
  apply t.make_on_l Z t.1 φ ρ (Fin.cases t.1 (Fin.cases py (fun _ => qy)))
  intro x y
  exact readₛ dj_middle_sat_l Z.1 ..

theoremₛ dj_patch_gap_l (hw : M.IsOmega ω) (gap : Ra_first_gap_d R η E a H Y)
    (kh : M.mem κ H) (ne : ∃ i, M.mem i κ) (rh : M.mem R H)
    (eh : M.MemberSubset E H) (cl : Rd_closed_d E)
    (base : ∀ z, M.mem z H → Dj_local_trace_d E z)
    {D X} (de : M.mem D E) (xy : M.mem X Y) (xd : M.MemberSubset X D) (new : ¬ M.mem X H) :
    ∃ P Q W B f A, M.mem P Y ∧ M.mem Q Y ∧
      Dj_local_square_d E H P ∧ Dj_local_square_d E H Q ∧
      M.mem W H ∧ M.mem B E ∧ M.mem f H ∧ Fn0_d B W f ∧
      (∀ x, M.mem x W → ∃ i, M.mem i B ∧ Rd_entry_d i x f) ∧
      M.mem A Y ∧ ¬ M.mem A H ∧ Dj_read_square_d B f A (Dj_middle_d H P Q) := by
  have h : Dj_host_d κ H := ⟨kh,R,a,gap.ordinal,gap.level⟩
  obtain_dep ⟨Ω,win⟩ := dj_patch_windows_l Z E H
  have sub : M.MemberSubset Ω H := fun W w => ((win W).mp w).1
  have joint r (rh : M.mem r H) : ∃ W, M.mem W Ω ∧ M.MemberSubset D W ∧ M.mem r W := by
    obtain_dep ⟨W,wh,dw,rw,code⟩ := h.patch_adjoin_l Z eh cl de rh
    exact ⟨W,(win W).mpr ⟨wh,code⟩,dw,rw⟩
  obtain_dep ⟨P,Q,W,p,q,w,missing⟩ := dj_patch_obstruction_l Z hw gap.ordinal gap.level
    kh ne rh gap.step (eh D de) sub joint xy xd new
  have all L (l : Dj_patch_d H Y Ω L) : Dj_local_square_d E H L := by
    intro D W f de wh fh fn onto
    obtain_dep ⟨T,th,tab⟩ := l.2 W ((win W).mpr ⟨wh,D,de,f,fh,fn,onto⟩)
    obtain_dep ⟨A,ah,read⟩ := h.pull_square_l Z (eh D de) wh fh fn th tab
    obtain_dep ⟨B,be,sq⟩ := ja_prod_l k cl de de
    exact ⟨A,base A ah B be A ⟨fun z za => ⟨(sq z).mpr (read.1 z za),za⟩,fun _ _ za => za⟩,read⟩
  obtain_dep ⟨wh,B,be,f,fh,fn,onto⟩ := (win W).mp w
  have t : Dj_host_d H Y := by
    obtain_dep ⟨b,ob,ab⟩ := KP.ordinal_successor_l k gap.ordinal
    obtain_dep ⟨J,lj⟩ := ja_value_exists_l K R b
    have eq := ja_step_unique_l K gap.step (ja_successor_l K gap.ordinal ab gap.level lj)
    exact ⟨(ja_step_spec_l K gap.step).2.2,R,b,ob,eq.symm ▸ lj⟩
  have hy := (ja_step_spec_l K gap.step).2.1
  obtain_dep ⟨S,sy,read⟩ := dj_patch_middle_l Z t p.1 q.1
  obtain_dep ⟨A,ay,tab⟩ := t.pull_square_l Z (hy B (eh B be)) (hy W wh) (hy f fh)
    fn sy (fun u uw v vw => read u (h.trans_l Z W wh u uw) v (h.trans_l Z W wh v vw))
  exact ⟨P,Q,W,B,f,A,p.1,q.1,all P p,all Q q,wh,be,fh,fn,onto,ay,
    fun ah => missing (h.push_square_l Z (eh B be) wh fh onto ah tab),tab⟩

end

section
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
  (bad : Dj_failure_d k ω μ τ T)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
  (gap : Ra_first_gap_d R η E a H Y) (eh : M.MemberSubset E H)
include hw inf hd bad g gap eh

theoremₛ Dj_reduction_d.first_matrix_l (rh : M.mem R H) :
    ∃ P Q W D f A, M.mem P Y ∧ M.mem Q Y ∧
      Dj_local_square_d E H P ∧ Dj_local_square_d E H Q ∧
      M.mem W H ∧ M.mem D E ∧ M.mem f H ∧ Fn0_d D W f ∧
      (∀ x, M.mem x W → ∃ i, M.mem i D ∧ Rd_entry_d i x f) ∧
      M.mem A Y ∧ ¬ M.mem A H ∧ Dj_read_square_d D f A (Dj_middle_d H P Q) := by
  have cl := g.part_closed_l C hw inf hd bad
  obtain_dep ⟨b,be,x,xy,low,new⟩ := gap.new
  have bx := ((g.part_height_l C hw inf hd bad b).mp be).1
  obtain_dep ⟨D,de,sq⟩ := ja_prod_l k cl bx bx
  have dh : ∃ D, M.mem D E ∧ M.MemberSubset x D :=
    ((ra_bounded_iff_l sq).mp low).elim (fun xb => ⟨b,bx,xb⟩) (fun xd => ⟨D,de,xd⟩)
  obtain_dep ⟨V,ve,xv⟩ := dh
  exact dj_patch_gap_l Z hw gap (eh κ g.critical) g.limit.2.1 rh eh cl
    (g.trace_start_l C hw inf hd bad gap eh) ve xy xv (fun xh => new (gap.old be xh low))

end
end YesMetaZFC.SetTheory.InnerModel

import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderWellFounded
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCountable
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.DerivedPredicate

/-! # 单种子交性质排除任意高的 K 代表下降

并不需要每一对代表的比较矩阵在源层。只用下降给出的正检验集，
把它在对角线上拉回，然后在背景模型中同时选出可数多个这样的集合。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ δ j X Y z U P F T α : M.Domain}
variable (a : Extensional M) in
private set_predicate Dj_drop_at_d / dj_drop_at_m (F i D) in M using a :=
  ⟪∃ n f g, KP.succ0_sat_l(n,i) ∧ rd_entry0_sat_l(i,f,F) ∧ rd_entry0_sat_l(n,g,F) ∧
    ∀ u ∈ D, ∃ x y, rd_entry0_sat_l(u,x,f) ∧ rd_entry0_sat_l(u,y,g) ∧ y ∈ x⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (r : Dj_frame_d k κ X δ Y j)
  (zd : M.mem z δ) (u : Ed_filter_d I j z κ U)
include r zd u

private theoremₛ Dj_frame_d.diagonal_l {f g}
    (step : Dj_term_lt_d κ j g z f z) :
    ∃ D, M.mem D U ∧ ∀ i, M.mem i D → ∃ x y, Rd_entry_d i x f ∧ Rd_entry_d i y g ∧ M.mem y x := by
  obtain_dep ⟨p,pr,id⟩ := r.identity_l Z zd
  obtain_dep ⟨D,S,ds,zs,read⟩ := r.inter_l Z (r.principal_l Z zd)
    (r.pull_two_l Z zd pr pr (P := Dj_apply_d g f M.mem) step)
  refine ⟨D,(u D).mpr ⟨fun i di => (read i di).1,S,ds,zs⟩,?_⟩
  intro i di
  obtain_dep ⟨ik,a,b,ia,ib,y,x,ay,bx,yx⟩ := read i di
  have fn := (fn0_function_l k pr.1).1.2
  exact ⟨x,y,fn i b i ib (id i ik) ▸ bx,fn i a i ia (id i ik) ▸ ay,yx⟩

include hw in
/-- 每次的检验集都从实际比较见证取得，并非由代表在源层这一额外假设取得。 -/
theoremₛ Dj_frame_d.singleton_wf_l (ck : Dj_core_d k ω κ)
    (one : ∀ x, M.mem x P ↔ x = z) (cc : Dj_cc_d ω κ U) :
    Dj_long_wf_d k ω κ j P := by
  apply (dj_long_wf_iff_l C hw ck).mpr
  rintro α _ ⟨F,T,tn,⟨L,fn⟩,rows,less⟩
  have seed i (iw : M.mem i ω) : Rd_entry_d i z T := by
    obtain_dep ⟨x,xp,ix⟩ := tn.2.1 i iw
    exact (one x).mp xp ▸ ix
  let φ : BinarySchema 1 := ⟨closedₛ dj_drop_at_m (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  have read i D : φ.denote ρ i D ↔ Dj_drop_at_d F i D := readₛ dj_drop_at_sat_l Z.1 ..
  obtain_dep ⟨G,gn,pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := ω) (Y := U) (by
    intro i iw
    obtain_dep ⟨n,ni,nw⟩ := hw.1.2 i iw
    obtain_dep ⟨f,_,if'⟩ := fn.2.1 i iw
    obtain_dep ⟨g,_,ng⟩ := fn.2.1 n nw
    obtain_dep ⟨D,du,lt⟩ := r.diagonal_l C zd u
      (less i n f g z z ni if' ng (seed i iw) (seed n nw))
    exact ⟨D,du,(read i D).mpr ⟨n,f,g,ni,if',ng,lt⟩⟩)
  obtain_dep ⟨v,vk,all⟩ := cc G (fn0_of_function_l k gn)
  obtainₛ W,cut := ⟪x ∈ α | ∃ i ∈ ω, ∃ g ∈ L, rd_entry0_sat_l(i,g,F) ∧ rd_entry0_sat_l(v,x,g)⟫
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  obtain_dep ⟨f,fl,of'⟩ := fn.2.1 o ow
  obtain_dep ⟨x,xa,vx⟩ := (rows o f of').2.2.1 v vk
  obtain_dep ⟨w,ww,min⟩ := KP.mem_minimal_exists_d k
    (show ∃ y, M.mem y W from ⟨x,(cut x).mpr ⟨xa,o,ow,f,fl,of',vx⟩⟩)
  obtain_dep ⟨_,i,iw,f,_,if',vw⟩ := (cut w).mp ww
  obtain_dep ⟨D,_,id⟩ := gn.2.2 i iw
  obtain_dep ⟨n,h,g,_,ih,ng,drop⟩ := (read i D).mp (pick i D id)
  obtain rfl := (fn0_function_l k fn).1.2 _ _ _ if' ih
  obtain_dep ⟨t,y,vt,vy,yt⟩ := drop v (all i D id)
  have same := (fn0_function_l k (rows i f if').2).1.2 _ _ _ vt vw
  exact min y ((cut y).mpr ⟨((rows n g ng).2.bound_l vy).2,n,(fn.bound_l ng).1,g,
    (fn.bound_l ng).2,ng,vy⟩) (same ▸ yt)

end YesMetaZFC.SetTheory.InnerModel

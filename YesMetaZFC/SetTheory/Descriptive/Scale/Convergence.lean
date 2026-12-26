import YesMetaZFC.SetTheory.Descriptive.Scale.LeastPrefix
open scoped YesMetaZFC.Tactic.Slim

/-! # 最小前缀比较表的半尺度性质 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

set_predicate Sm_stable_d / sm_stable_m (ω θ Y F T B Q n t) in M :=
  ⟪∃ i ∈ ω, n ∈ i ∧ ∃ x ∈ B, Rd_entry_d(i,x,Q) ∧ Sm_first_d(ω,θ,Y,F,T,n,x,t)⟫

variable {ω θ Y F T B Q x X P H : M.Domain} {b : Bool} (base : Baire_d I ω B)
  (ord : M.IsOrdinal θ) (pair : M.IsCartesianProduct I Y ω θ)
  (space : Fseq_space_d I ω Y F) (dc : Dc_d I ω)
  (proj : ∀ y, M.mem y B → (Tp_projection_d I ω ω Y F T y ↔ if b then M.mem y X else ¬ M.mem y X))
  (table : Sm_table_d ω θ Y F T B P)
  (sample : Ss_sample_d b ω B X P x Q)

theoremₛ Sm_stable_d.word_l {n t} (h : Sm_stable_d ω θ Y F T B Q n t) : Fn0_d n θ t :=
  h.elim fun _ g => g.2.2.elim fun _ u => u.2.2.1.1

include base ord table sample in
theoremₛ Sm_stable_d.unique_l {n s t} (hn : M.mem n ω)
    (u : Sm_stable_d ω θ Y F T B Q n s) (v : Sm_stable_d ω θ Y F T B Q n t) : s = t := by
  obtain ⟨i,hi,ni,y,hy,iy,a⟩ := u
  obtain ⟨j,hj,nj,w,hw,jw,c⟩ := v
  rcases a.compare_l Z base.1 ord hn c with eq | less | more
  · exact eq
  · exact (sample.2.2 i hi j hj y hy w hw iy jw n ni nj (table.lt_l Z hn hy hw less)).elim
  · exact (sample.2.2 j hj i hi w hw y hy jw iy n nj ni (table.lt_l Z hn hw hy more)).elim

include base ord pair dc proj table sample in
theoremₛ sm_stable_path_l (words : Fseq_space_d I ω θ H) :
    ∃ z, Fn0_d ω θ z ∧ ∀ n, M.mem n ω → ∃ t, Sm_stable_d ω θ Y F T B Q n t ∧ M.MemberSubset t z := by
  have hw := base.1
  have ow := hw.isOrdinal k
  obtainₛ (point) G,fn,read := ⟪n ∈ ω ↦ t ∈ H | Sm_stable_d(ω,θ,Y,F,T,B,Q,n,t)⟫ using I
  case value =>
    intro n hn
    obtain ⟨i,succ,hi⟩ := hw.1.2 _ hn
    obtain ⟨y,hy,iy⟩ := sample.1 i hi
    have path := (proj y hy).mpr (sample.2.1 i hi y hy iy).1
    obtain ⟨t,h⟩ := sm_first_l Z hw words dc pair (fn0_of_function_l k ((base.2 y).mp hy)) path hn
    have st : Sm_stable_d ω θ Y F T B Q n t := ⟨i,hi,succ.predecessor_mem,y,hy,iy,h⟩
    exact ⟨t,(words t).mpr ⟨n,hn,fn0_function_l k st.word_l⟩,st,fun _ => st.unique_l Z base ord table sample hn⟩
  obtain ⟨e,empty,ew⟩ := hw.1.1
  have init a (ha : ∀ v, ¬ M.mem v a) : M.PairMember I a e G := by
    obtain rfl := Z.1.eq_of_same_members a e fun v => iff_of_false (ha v) (empty v)
    obtain ⟨s,_,as'⟩ := fn.2.2 a ew
    have fs := ((read a s).mp as').2.word_l
    have eq := Z.1.eq_of_same_members s a fun v => iff_of_false
      (fun h => (fs.1 v h).elim fun i g => ha i g.1) (ha v)
    exact eq ▸ as'
  have step i j s t (succ : M.SuccessorOf j i) (is' : M.PairMember I i s G)
      (jt : M.PairMember I j t G) : Step_d I ω s t := by
    obtain ⟨hi,si⟩ := (read i s).mp is'
    obtain ⟨hj,tj⟩ := (read j t).mp jt
    have ft := fn0_function_l k tj.word_l
    letₛ r := ⟪t ↾ i⟫ using I
    have sub := (ow.mem hj).transitive _ succ.predecessor_mem
    have fr := hr.isSetFunctionFromTo ft sub
    have rt := (ds_restrict_iff_l I fr ft.1).mp hr
    apply (tree_step_iff_l I Z hw hi hj (fn0_function_l k si.word_l) ft).mpr
    obtain ⟨m,hm,jm,y,hy,my,least⟩ := tj
    have ri : Sm_stable_d ω θ Y F T B Q i r := ⟨m,hm,(ow.mem hm).transitive _ jm _ succ.predecessor_mem,
      y,hy,my,least.cut_l Z hw hj hi sub (fn0_of_function_l k fr) rt⟩
    exact ⟨succ,ri.unique_l Z base ord table sample hi si ▸ rt⟩
  obtain ⟨z,fz,path⟩ := ds_path_run_l I Z hw (fun s hs => (words s).mp hs) fn empty init step
  refine ⟨z,fn0_of_function_l k fz,fun n hn => ?_⟩
  obtain ⟨s,_,ns⟩ := fn.2.2 n hn
  exact ⟨s,((read n s).mp ns).2,(path n s ns).2⟩

include base ord pair space dc proj table in
theoremₛ Sm_table_d.scale_l : Ss_scale_d I b ω B X P := by
  have hw := base.1
  obtain ⟨H,words⟩ := ZF.fseq_space_exists_l I Z hw θ
  refine ⟨fun _ prod => table.wf_l Z hw ord words dc prod,fun x hx Q sample => ?_⟩
  obtain ⟨z,fz,path⟩ := sm_stable_path_l Z base ord pair dc proj table sample words
  have fx := (base.2 x).mp hx
  have fx' := fn0_of_function_l k fx
  obtain ⟨q,fq,zip⟩ := td_zip_exists_l Z pair fx' fz
  apply (proj x hx).mp
  apply (tp_zip_branch_l Z pair fx').mpr
  refine ⟨z,q,fz,fq,zip,?_⟩
  intro p hp pq
  obtain ⟨n,hn,fp⟩ := (space p).mp hp
  obtain ⟨t,st,tz⟩ := path n hn
  have ft := fn0_function_l k st.word_l
  obtain ⟨i,hi,ni,y,hy,iy,⟨_,v,r,_,_,pair',br,tv⟩,_⟩ := st
  have same : Alt_same_d n x y := fun j hj => (sample.2.1 i hi y hy iy).2 j
    (((hw.isOrdinal k).mem hi).transitive _ ni _ hj)
  obtain ⟨s,fs,sx,_⟩ := ds_prefix_l I Z hw fx hn
  have cut := zip.restrict_l Z sx ((ds_restrict_iff_l I ft (fn0_function_l k fz).1).mpr tz)
    ((ds_restrict_iff_l I fp (fn0_function_l k fq).1).mpr pq)
  have sy := same.prefix_l Z fs ((ds_restrict_iff_l I fs fx.1).mp sx)
  exact br p hp ((cut.subset_l Z (fn0_of_function_l k fs) (fn0_of_function_l k ft)
    (fn0_of_function_l k fp) pair').mpr ⟨sy,tv⟩)

end YesMetaZFC.SetTheory.Descriptive

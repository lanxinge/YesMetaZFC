import YesMetaZFC.SetTheory.Descriptive.OrdinalGame.KleeneBrouwer
open scoped YesMetaZFC.Tactic.Slim

/-! # 由闭集投影读出非良基截面

T 是一族实数和序数列的配对，先取其全部有限初段，再投影。
这允许直接以半尺度的值图为 T，无须断言其值图本身闭。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

set_predicate Os_limit_d / os_limit_m (ω T x z) in M :=
  ⟪∀ n ∈ ω, ∃ y v, Rd_entry_d(y,v,T) ∧ Alt_same_d(n,x,y) ∧ Alt_same_d(n,z,v)⟫

variable (p : Bool) in
set_predicate Os_rep_d / os_rep_m (ω B X β T) in M :=
  ⟪(∀ y v, Rd_entry_d(y,v,T) → y ∈ B ∧ Fn0_d(ω,β,v)) ∧
    ∀ x ∈ B, ((if p then x ∈ X else x ∉ X) ↔ ∃ z, Fn0_d(ω,β,z) ∧ Os_limit_d(ω,T,x,z))⟫

set_predicate Os_node_d / os_node_m (T n x t) in M :=
  ⟪∃ y v, Rd_entry_d(y,v,T) ∧ Alt_same_d(n,x,y) ∧ t ⊆ v⟫

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Os_section_d / os_section_m (ω β Y T x P) in M using J :=
  ⟪P ⊆ Y ∧ ∀ n ∈ ω, ∀ t, Formula.satisfies_isFunctionFromTo_iff(t,n,β) →
    (t ∈ P ↔ Os_node_d(T,n,x,t))⟫

set_predicate Os_order_d / os_order_m (Y R) in M :=
  ⟪∀ s t, Rd_entry_d(s,t,R) ↔ s ∈ Y ∧ t ∈ Y ∧ Ok_lt_d(s,t)⟫

variable {ω β Y T x P R : M.Domain}
  (hw : M.IsOmega ω) (space : Fseq_space_d I ω β Y) (h : Os_section_d I ω β Y T x P)
  (order : Os_order_d Y R)
include hw space h order

theoremₛ Os_section_d.ill_l (dc : Dc_d I ω) :
    ¬ Wf_rel_d P R ↔ ∃ z, Fn0_d ω β z ∧ Os_limit_d ω T x z := by
  constructor
  · intro bad
    apply Classical.byContradiction
    intro no
    apply bad
    intro D sub ne
    apply Classical.byContradiction
    intro fail
    have down u (hu : M.mem u D) : ∃ v, M.mem v D ∧ Ok_lt_d v u := by
      apply Classical.byContradiction
      intro none
      exact fail ⟨u,hu,fun v hv vu => none ⟨v,hv,((order v u).mp vu).2.2⟩⟩
    obtain ⟨z,fz,path⟩ := ok_path_l Z hw space (fun y hy => h.1 y (sub y hy)) down dc ne
    refine no ⟨z,fn0_of_function_l k fz,fun n hn => ?_⟩
    obtain ⟨s,fs,sz,t,ht,st⟩ := path n hn
    obtain ⟨m,hm,ft⟩ := (space t).mp (h.1 t (sub t ht))
    obtain ⟨y,v,yv,xy,tv⟩ := (h.2 m hm t ft).mp (sub t ht)
    have nm : M.MemberSubset n m := by
      intro i hi
      obtain ⟨a,_,ia⟩ := fs.2.2 _ hi
      exact ft.input_mem_of_pairMember (show Rd_entry_d i a t from ia.elim fun p hp => ⟨p,hp.1,st _ hp.2⟩)
    exact ⟨y,v,yv,fun i hi => xy i (nm i hi),Alt_same_d.of_prefix_l Z fs fz.1 sz fun p hp => tv _ (st p hp)⟩
  · rintro ⟨z,fn,lim⟩ wf
    have fz := fn0_function_l k fn
    letₛ Q := ⟪s ∈ Y | s ⊆ z⟫
    have incl s (hs : M.mem s Q) : M.mem s P := by
      obtain ⟨sy,sz⟩ := (hQ s).mp hs
      obtain ⟨n,hn,fs⟩ := (space s).mp sy
      obtain ⟨y,v,yv,xy,zv⟩ := lim n hn
      exact (h.2 n hn s fs).mpr ⟨y,v,yv,xy,zv.prefix_l Z fs sz⟩
    obtain ⟨e,he,ew⟩ := hw.1.1
    have eq := (hQ e).mpr ⟨(space e).mpr ⟨e,ew,ds_empty_fun_l I he⟩,fun p hp => (he p hp).elim⟩
    obtain ⟨s,hs,min⟩ := wf Q incl ⟨e,eq⟩
    obtain ⟨sy,sz⟩ := (hQ s).mp hs
    obtain ⟨n,hn,fs⟩ := (space s).mp sy
    obtain ⟨m,succ,hm⟩ := hw.1.2 n hn
    obtain ⟨t,ft,tz,_⟩ := ds_prefix_l I Z hw fz hm
    have ty := (space t).mpr ⟨m,hm,ft⟩
    have st := ds_prefix_mono_l I fs ft.1 ((ds_restrict_iff_l I fs fz.1).mpr sz) tz
      (fun i hi => (succ i).mpr (Or.inl hi))
    exact min t ((hQ t).mpr ⟨ty,(ds_restrict_iff_l I ft fz.1).mp tz⟩)
      ((order t s).mpr ⟨ty,sy,ok_extend_l Z fs ft st succ.predecessor_mem⟩)

end YesMetaZFC.SetTheory.Descriptive

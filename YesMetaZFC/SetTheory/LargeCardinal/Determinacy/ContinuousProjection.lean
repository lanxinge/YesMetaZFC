import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.ContinuousTree
open scoped YesMetaZFC.Tactic.Slim

/-! # 连续原像树分支的两种读法 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {ω F J Y Γ D H K T R : M.Domain}
    (hw : M.IsOmega ω) (tab : Tj_table_d Z ω F J)
    (pair : M.IsCartesianProduct I Y ω Γ) (space : Fseq_space_d I ω Y D)
    (prod : M.IsCartesianProduct I H ω Y) (words : Fseq_space_d I ω H K)
    (tree : Tree_d D T)

variable {x y v z w : M.Domain}

include hw tab space prod words in
theoremₛ Tj_tree_d.branch_l (pull : Tj_tree_d ω F J Y T K R)
    (fx : Fn0_d ω ω x) (fv : Fn0_d ω Y v) (fw : Fn0_d ω H w) (join : Td_zip_d x v w) :
    Branch_d K R w ↔ Branch_d D T v ∧ Tj_link_d J x v := by
  have xf := fn0_function_l k fx
  have vf := fn0_function_l k fv
  have wf := fn0_function_l k fw
  constructor
  · intro br
    have cut n (nw : M.mem n ω) : ∃ u p, M.IsRestrictionOf I u x n ∧ M.IsRestrictionOf I p v n ∧
        M.mem p T ∧ Tj_link_d J u p := by
      obtain ⟨q,fq,qc,_⟩ := ds_prefix_l I Z hw wf nw
      have qw := (ds_restrict_iff_l I fq wf.1).mp qc
      obtain ⟨_,m,_,u,_,p,pt,fu,fp,zip,link⟩ := (pull q).mp (br q ((words q).mpr ⟨n,nw,fq⟩) qw)
      have eq := zip.length_l Z fu fp (fn0_of_function_l k fq)
      subst m
      obtain ⟨ux,pv⟩ := (zip.subset_l Z fu fp (fn0_of_function_l k fq) join).mp qw
      exact ⟨u,p,(ds_restrict_iff_l I (fn0_function_l k fu) xf.1).mpr ux,
        (ds_restrict_iff_l I (fn0_function_l k fp) vf.1).mpr pv,pt,link⟩
    refine ⟨(tree_branch_l I Z hw space vf).mpr ?_,?_⟩
    · intro n hn
      obtain ⟨_,p,_,pc,pt,_⟩ := cut n hn
      exact ⟨p,pt,pc⟩
    intro s t st sx i a ia b ib
    obtain ⟨m,mw,fs⟩ := (tab.space s).mp (tab.bound _ _ st).1
    have iw := (fv.bound_l ib).1
    obtain ⟨n,nw,mn,inn⟩ : ∃ n, M.mem n ω ∧ M.MemberSubset m n ∧ M.mem i n := by
      rcases (hw.isOrdinal k).compare_eq_l Z.1 mw iw with eq | mi | im
      · obtain ⟨n,sn,nw⟩ := hw.1.2 i iw
        subst m
        exact ⟨n,nw,fun _ h => (sn _).mpr (.inl h),sn.predecessor_mem⟩
      · obtain ⟨n,sn,nw⟩ := hw.1.2 i iw
        exact ⟨n,nw,fun j h => (sn _).mpr (.inl (((hw.isOrdinal k).mem iw).transitive _ mi _ h)),
          sn.predecessor_mem⟩
      · exact ⟨m,mw,fun _ h => h,im⟩
    obtain ⟨u,p,uc,pc,_,link⟩ := cut n nw
    have su := ds_prefix_mono_l I fs (uc.isSetFunctionFromTo xf (hw.transitive k _ nw)).1
      ((ds_restrict_iff_l I fs xf.1).mpr sx) uc mn
    exact link s t st su i a ia b ((pc.2 _ _).mpr ⟨inn,ib⟩)
  · rintro ⟨br,link⟩ q qk qw
    obtain ⟨n,nw,qf⟩ := (words q).mp qk
    have fq := fn0_of_function_l k qf
    obtain ⟨u,p,fu,fp,zip⟩ := tp_zip_decode_l Z prod fq
    obtain ⟨ux,pv⟩ := (zip.subset_l Z fu fp fq join).mp qw
    have pt := br p ((space p).mpr ⟨n,nw,fn0_function_l k fp⟩) pv
    refine (pull _).mpr ⟨qk,n,nw,u,(tab.space u).mpr ⟨n,nw,fn0_function_l k fu⟩,p,pt,fu,fp,zip,?_⟩
    intro s t st su i a ia b ib
    exact link s t st (fun z h => ux _ (su _ h)) i a ia b (ib.elim fun z h => ⟨z,h.1,pv _ h.2⟩)

include hw tab in
theoremₛ tj_link_eval_l (fv : Fn0_d ω Y v) (fy : Fn0_d ω ω y) (zip : Td_zip_d y z v) :
    Tj_link_d J x v ↔ Tj_eval_d J x y := by
  constructor
  · intro link s t st sx q hq
    obtain ⟨n,nw,ft⟩ := (tab.space t).mp (tab.bound _ _ st).2
    obtain ⟨i,a,qa⟩ := ft.1.1 q hq
    have ia : Rd_entry_d i a t := ⟨q,qa,hq⟩
    have iw := hw.transitive k n nw i (ft.input_mem_of_pairMember ia)
    obtain ⟨p,_,ip⟩ := fv.2.1 _ iw
    obtain ⟨b,ab⟩ := link _ _ st sx i a ia p ip
    obtain ⟨c,_,ic,_,cd⟩ := (zip _ _).mp ip
    have iy : Rd_entry_d i a y := (kpair_injective_l M cd ab).1 ▸ ic
    obtain ⟨r,ra,ry⟩ := iy
    exact kpair_unique_l M Z.1 ra qa ▸ ry
  · intro ev s t st sx i a ia p ip
    obtain ⟨c,b,ic,_,cb⟩ := (zip _ _).mp ip
    have iy : Rd_entry_d i a y := ia.elim fun q h => ⟨q,h.1,ev _ _ st sx _ h.2⟩
    exact ⟨b,(fn0_function_l k fy).1.2 _ _ _ ic iy ▸ cb⟩

include hw tab pair space prod words in
theoremₛ Tj_tree_d.projection_l (pull : Tj_tree_d ω F J Y T K R) (fx : Fn0_d ω ω x) :
    Tp_projection_d I ω ω H K R x ↔
      ∃ y, Fn0_d ω ω y ∧ Tj_eval_d J x y ∧ Tp_projection_d I ω ω Y D T y := by
  rw [tp_zip_branch_l Z prod fx]
  constructor
  · rintro ⟨v,w,fv,fw,xv,br⟩
    obtain ⟨bv,link⟩ := (pull.branch_l Z hw tab space prod words fx fv fw xv).mp br
    obtain ⟨y,z,fy,fz,yz⟩ := tp_zip_decode_l Z pair fv
    exact ⟨y,fy,(tj_link_eval_l Z hw tab fv fy yz).mp link,
      (tp_zip_branch_l Z pair fy).mpr ⟨z,v,fz,fv,yz,bv⟩⟩
  · rintro ⟨y,fy,ev,proj⟩
    obtain ⟨z,v,fz,fv,yz,bv⟩ := (tp_zip_branch_l Z pair fy).mp proj
    obtain ⟨w,fw,xv⟩ := td_zip_exists_l Z prod fx fv
    exact ⟨v,w,fv,fw,xv,(pull.branch_l Z hw tab space prod words fx fv fw xv).mpr
      ⟨bv,(tj_link_eval_l Z hw tab fv fy yz).mpr ev⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal

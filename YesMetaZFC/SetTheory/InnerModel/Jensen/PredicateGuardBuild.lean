import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGuardTrace

/-! # 按模型的有限输入域实际编译全部条件 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}

variable (l : M.Models KP) in
private set_predicate Sbc_build_d / sbc_build_m (ω U C D V d N F T q i) in M using l,l.1,(kp_pair_l l) :=
  ⟪∃ m G W H r, Sfm_d(ω,m,G) ∧ Formula.satisfies_isRestriction_iff(F,G,N) ∧ N ⊆ m ∧
    Sb_roots_d(G,m,W) ∧ T ⊆ W ∧ r ∈ W ∧ H ∈ U ∧
    Sbc_trace_d(U,ω,C,D,V,d,m,G,q,H) ∧ rd_entry0_sat_l(i,r,H)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable {φ : Sb_src 3} (hw : M.IsOmega ω) (tr : M.TransitiveSet U) (cl : Rd_closed_d U)
    (wu : M.MemberSubset ω U) (sheet : Sbc_sheet_d k U C φ)
    (dw : M.mem d ω) (slots : Sbc_slots_d b d V)
include hw tr cl wu sheet dw slots

private theoremₛ sbc_link_build_l (form : Sfm_d I ω m G) (roots : Sb_roots_d I G m W)
    (rw : M.mem r W) (ib : M.mem i b) :
    ∃ n F T s, Sbuild_d I ω m G n F s ∧ Sb_roots_d I F n T ∧ M.MemberSubset W T ∧
      M.mem s T ∧ Sbc_link_d k U C D V d n F i r s := by
  by_cases skip : M.mem i D
  · have self : M.IsRestrictionOf I G G m := ⟨form.2.1.2.1.1,fun l w => ⟨fun lw =>
      ⟨(form.2.1.2.2 l).mpr ⟨w,lw⟩,lw⟩,And.right⟩⟩
    exact ⟨m,G,W,r,⟨form,self,fun _ h => h,roots.1 r rw⟩,roots,fun _ h => h,rw,.inl ⟨skip,rfl⟩⟩
  have ow := hw.isOrdinal k
  obtain_dep ⟨j,jd,ij⟩ := ((co_inj0_iff_l k).mp slots.2.1).1.2.2 i ib
  obtain_dep ⟨l,dl,lw⟩ := hw.1.2 d dw
  have id' := slots.1 _ ib
  let v : Fin 3 → M.Domain := fun a => [i,j,d].get a
  have vl : ∀ a, M.mem (v a) l := Fin.cases ((dl i).mpr (.inl id'))
    (Fin.cases ((dl j).mpr (.inl jd)) (Fin.cases dl.predecessor_mem (fun a => a.elim0)))
  obtain_dep ⟨a,A,B,Y,h,good,sub,by',body⟩ := sb_src_build_l I Z hw φ v lw vl form roots
  obtain_dep ⟨n,F,s,T,g,legal,inc,st,join⟩ := sb_and_cert_l I Z hw h.program good (sub r rw) by'
  have fu := sbc_program_mem_l Z hw tr cl wu g.program g.root
  have bn := g.span _ h.root
  have bu := wu _ (ow.transitive _ g.program.1 _ bn)
  have idu i (h : M.mem i d) := wu _ (ow.transitive _ dw _ h)
  have hit := (sheet fu bu (idu _ id') (idu _ jd) (wu d dw)).mpr (body.extend_l I g)
  exact ⟨n,F,T,s,h.comp I g,legal,fun x h => inc _ (sub x h),st,
    .inr ⟨skip,j,jd,ij,B,bn,hit,(sb_and0_read_l tr fu).mpr join⟩⟩

/-- q 是原有界根。新根 r 在保留原程序的同时检查全部未绑定槽。 -/
theoremₛ sbc_trace_build_l (D : M.Domain) (bw : M.mem b ω) (form : Sfm_d I ω N F)
    (roots : Sb_roots_d I F N T) (qt : M.mem q T) :
    ∃ m G W H r, Sbuild_d I ω N F m G r ∧ Sb_roots_d I G m W ∧ M.MemberSubset T W ∧
      M.mem r W ∧ M.mem H U ∧ Sbc_trace_d k U ω C D V d m G q H ∧ Rd_entry_d b r H := by
  have ow := hw.isOrdinal k
  have build : ∀ i, M.mem i ω → M.MemberSubset i b → Sbc_build_d k ω U C D V d N F T q i := by
    apply hw.induction
    · obtainₛ A,read := ⟪i ∈ ω | i ⊆ b → Sbc_build_d(ω,U,C,D,V,d,N,F,T,q,i)⟫ using I
      exact ⟨A,read⟩
    · intro e zero _
      have ew := hw.empty_mem_l Z.1 zero
      have qn := roots.1 q qt
      have qu := wu _ (ow.transitive _ form.1 q qn)
      obtain_dep ⟨p,tag⟩ := I.total e q
      have pu := cl .opair e q e (wu e ew) qu (wu e ew) p (rd_opair_value_l Z.1 tag)
      obtain_dep ⟨H,hu,one⟩ := cl.exists_l k .pair pu pu pu
      have self : M.IsRestrictionOf I F F N := ⟨form.2.1.2.1.1,fun j w => ⟨fun jw =>
        ⟨(form.2.1.2.2 j).mpr ⟨w,jw⟩,jw⟩,And.right⟩⟩
      refine ⟨N,F,T,H,q,form,self,fun _ h => h,roots,fun _ h => h,qt,hu,?_,p,tag,(one p).mpr (.inl rfl)⟩
      intro z zh
      obtain rfl := ((one z).mp zh).elim id id
      exact ⟨e,ew,q,qn,tag,.inl ⟨zero,rfl⟩⟩
    · intro i iw ih j ij jb
      have ib := jb i ij.predecessor_mem
      obtain_dep ⟨m,G,W,H,r,g,cut,span,s,sub,rw,hu,trace,edge⟩ := ih ((ow.mem bw).transitive _ ib)
      obtain_dep ⟨a,A,Y,t,add,good,inc,ty,link⟩ :=
        sbc_link_build_l Z (D := D) hw tr cl wu sheet dw slots g s rw ib
      have total := (show Sbuild_d I ω N F m G r from ⟨g,cut,span,s.1 _ rw⟩).comp I add
      obtain_dep ⟨j',ij',jw⟩ := hw.1.2 i iw
      have jw : M.mem j ω := ij'.eq Z.1 ij ▸ jw
      have tu := wu _ (ow.transitive _ total.program.1 _ total.root)
      obtain_dep ⟨z,tag⟩ := I.total j t
      have zu := cl .opair j t j (wu j jw) tu (wu j jw) z (rd_opair_value_l Z.1 tag)
      obtain_dep ⟨P,pu,ins⟩ := rd_insert_closed_l k cl hu zu
      have prev := trace.extend_l Z hw tr cl wu sheet dw g add
      exact ⟨a,A,Y,P,t,total.program,total.cut,total.span,good,fun _ h => inc _ (sub _ h),ty,pu,
        prev.push_l Z ij jw (add.span _ (s.1 _ rw)) add.root edge link tag ins,z,tag,(ins z).mpr (.inr rfl)⟩
  obtain_dep ⟨m,G,W,H,r,g,cut,span,s,sub,rw,rest⟩ := build b bw (fun _ h => h)
  exact ⟨m,G,W,H,r,⟨g,cut,span,s.1 _ rw⟩,s,sub,rw,rest⟩

end YesMetaZFC.SetTheory.InnerModel

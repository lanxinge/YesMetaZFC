import YesMetaZFC.Model.SetTheory.Internal.QuotientInstructions

/-! # 名字程序的初始赋值

对原公式实际使用的有限前缀按内部 ω 归纳选取名字。
之后按语法上的参数数目追加参数槽，保留已经对应的每一项。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
variable {ω X R E Y S D J b s h n F r f g m G t H c e i j x y p q a : M.Domain}

variable (Z : M.Models ZF) (hw : M.IsOmega ω) (space : M.IsFunctionSpace I D ω Y)
include Z hw space

theoremₛ sq_initial_l (bw : M.mem b ω) (ff : M.IsSetFunctionFromTo I f ω X)
    (onto : ∀ x, M.mem x X → ∃ p, M.mem p Y ∧ M.PairMember I p x J)
    (ne : ∃ x, M.mem x Y) : ∃ g, M.mem g D ∧ Sq_match_d I b J f g := by
  apply hw.induction (fun i => ∃ g, M.mem g D ∧ Sq_match_d I i J f g) _ _ _ b bw
  · obtainₛ A,read := ⟪i ∈ ω | ∃ g ∈ D, Sq_match_d(i,J,f,g)⟫ using I
    exact ⟨A,read⟩
  · intro z zero
    obtain_dep ⟨p,py⟩ := ne
    obtainₛ g,fg,_eq := ⟪ω ↦ p ∈ Y⟫ using I via py
    exact ⟨g,(space g).mpr fg,fun j jz => (zero j jz).elim⟩
  · rintro i iw ⟨g,gd,match'⟩ t step
    obtain_dep ⟨x,xx,ix⟩ := ff.2.2 i iw
    obtain_dep ⟨p,py,px⟩ := onto x xx
    obtain_dep ⟨u,upd,fu⟩ := senv_update_exists_l I Z ((space g).mp gd) iw py
    refine ⟨u,(space u).mpr fu,?_⟩
    intro j jt y q jy jq
    rcases (step j).mp jt with ji | eq
    · have ne : j ≠ i := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) i (eq ▸ ji)
      exact match' j ji y q jy (((upd.2 j q).mp jq).elim (fun h => (ne h.1).elim) And.right)
    · obtain rfl := Z.1.eq_of_same_members j i eq
      obtain rfl := ff.1.2 _ _ _ ix jy
      obtain rfl := fu.1.2 _ _ _ ((upd.2 _ _).mpr (.inl ⟨rfl,rfl⟩)) jq
      exact px

theoremₛ sq_parameters_l (bw : M.mem b ω) (gd : M.mem g D)
    {l} (p : Fin l → M.Domain) (py : ∀ i, M.mem (p i) Y) :
    ∃ s h, M.mem s ω ∧ M.MemberSubset b s ∧ M.mem h D ∧ Senv_agree_d I b g h ∧
      ∃ v : Fin l → M.Domain, ∀ i, M.mem (v i) s ∧ ¬ M.mem (v i) b ∧ M.PairMember I (v i) (p i) h := by
  induction l with
  | zero => exact ⟨b,g,bw,(fun _ h => h),gd,(fun _ _ _ => Iff.rfl),Fin.elim0,fun i => i.elim0⟩
  | succ l ih =>
    obtain_dep ⟨s,h,sw,bs,hd,old,v,par⟩ := ih (fun i => p i.succ) (fun i => py i.succ)
    obtain_dep ⟨t,st,tw⟩ := hw.1.2 s sw
    obtain_dep ⟨u,upd,fn⟩ := senv_update_exists_l I Z ((space h).mp hd) sw (py 0)
    have ne {i} (hi : M.mem i s) : i ≠ s := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) s (eq ▸ hi)
    refine ⟨t,u,tw,fun i hi => (st i).mpr (.inl (bs i hi)),(space u).mpr fn,?_,Fin.cases s v,?_⟩
    · intro i x ib
      apply (old i x ib).trans
      exact ⟨fun hx => (upd.2 i x).mpr (.inr ⟨ne (bs i ib),hx⟩),
        fun hx => ((upd.2 i x).mp hx).elim (fun e => (ne (bs i ib) e.1).elim) And.right⟩
    · refine Fin.cases ⟨st.predecessor_mem,fun sb => ne (bs s sb) rfl,
        (upd.2 _ _).mpr (.inl ⟨rfl,rfl⟩)⟩ ?_
      intro i
      obtain ⟨vs,vb,vp⟩ := par i
      exact ⟨(st _).mpr (.inl vs),vb,(upd.2 _ _).mpr (.inr ⟨ne vs,vp⟩)⟩

end YesMetaZFC.SetTheory.Internal

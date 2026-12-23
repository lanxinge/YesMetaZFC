import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterApplication
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeComposedProgram

/-! # 两级程序及同一有限支持的读回
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j P i x y a z h D q p u v w B Q s W : M.Domain}
variable {σ K : M.Domain}

abbrev Rp_compute_d {I : kpair_convention_l.Interpretation M}
    (hs : Spred_d I c X B R) (g : Ru_kind M) (y h a i s : M.Domain) : Prop :=
  match g with
  | .one => Rs_run_d hs y s a i h
  | .step _ _ D σ => Rg_program_d hs D σ s y a i h

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hs : Spred_d I c X B R) (tr : M.TransitiveSet X) (cl : Rd_closed_d X)
    {g : Ru_kind M} (low : g.low X)
include Z hs cl low

theoremₛ rp_call_iff_l (px : M.mem p X) (yx : M.mem y X) (sx : M.mem s X) :
    (∃ v, M.mem v X ∧ Rp_default_d X g p v ∧ Rp_call_d hs g.uses_table y q h v a i s) ↔
      q = p ∧ Rp_compute_d hs g y h a i s := by
  cases g with
  | one =>
    constructor
    · rintro ⟨v,_,ev,w,_,z,_,key,run⟩
      change v = p at ev
      change v = q ∧ w = s ∧ z = y at key
      obtain ⟨rfl,rfl,rfl⟩ := key
      exact ⟨ev,run⟩
    rintro ⟨rfl,run⟩
    exact ⟨q,px,rfl,s,sx,y,yx,⟨rfl,rfl,rfl⟩,run⟩
  | step _ _ D σ =>
    constructor
    · rintro ⟨v,_,⟨w,input,pw⟩,u,_,z,zx,key,run⟩
      change KPair_d M v q u ∧ KPair_d M z s y at key
      obtain ⟨rfl,rfl⟩ := I.injective key.1 pw
      exact ⟨rfl,z,zx,key.2,u,input,run⟩
    rintro ⟨eq,z,zx,sy,w,input,run⟩
    subst q
    have wx := input.mem_l Z cl low
    haveₛ⟨v,vx,pw⟩ := cl.pair_l k px wx
    exact ⟨v,vx,⟨w,input,pw⟩,w,wx,z,zx,⟨pw,sy⟩,run⟩

include tr

variable {Φ : M.Domain → M.Domain → M.Domain → Prop}

theoremₛ Rp_chain_d.read_l (hw : M.IsOmega ω) (joint : Rp_joint_d X g j)
    (wx : M.mem W X) (name : Ra_ns_d k W Q a i s) (px : M.mem p X) (yx : M.mem y X) :
    (∃ v, M.mem v X ∧ Rp_default_d X g p v ∧ Rp_chain_d k hs g.uses_table Φ y j P Q v) ↔
      ∃ h, M.mem h X ∧ (∃ x, M.mem x X ∧ Rp_default_d X g p x ∧ Φ h P x) ∧
        Rp_compute_d hs g y h a i s := by
  have sx := tr _ wx _ name.2.2.1
  constructor
  · rintro ⟨v,vx,def',q,_,h,hx,x,xx,w,wX,part,val,_,_,_,_,_,_,_,_,label,run⟩
    obtain ⟨rfl,rfl,rfl⟩ := name.unique_l Z hw label
    obtain ⟨rfl,left,right⟩ := (joint _ _ _ _ px).mp ⟨v,vx,def',part⟩
    have law := rp_call_iff_l Z hs cl low (q := q) (h := h) (a := a) (i := i) px yx sx
    exact ⟨h,hx,⟨x,xx,left,val⟩,(law.mp ⟨w,wX,right,run⟩).2⟩
  rintro ⟨h,hx,⟨x,xx,left,val⟩,ok⟩
  haveₛ⟨w,wX,right,run⟩ := (rp_call_iff_l Z hs cl low
    (q := p) (h := h) (a := a) (i := i) px yx sx).mpr ⟨rfl,ok⟩
  haveₛ⟨v,vx,def',part⟩ := (joint p p x w px).mpr ⟨rfl,left,right⟩
  exact ⟨v,vx,def',p,px,h,hx,x,xx,w,wX,part,val,a,tr _ wx _ name.1,i,tr _ wx _ name.2.1,
    s,sx,W,wx,name,run⟩

end YesMetaZFC.SetTheory.InnerModel

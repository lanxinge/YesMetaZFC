import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveProgramImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredSpan

/-! # 把高站的程序壳拉回一个较早站

程序的双向对应使闭集可取正像和逆像。先前的临界点被固定，
所以两壳在较早站的测度序数以下逐点相同。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω b A J θ T V R W Y P e n s q u N D C i : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {t : Ra_measured_m k ω θ V W Y P} (p : Dj_program_copy_m b A J T R e t)
include p

namespace Dj_program_copy_m

theoremₛ preimage_l (cl : Ra_mclosed_d W P n C)
    (pre : ∀ x, M.mem x D ↔ ∃ y, M.mem y C ∧ Rd_entry_d x y e) :
    Ra_mclosed_d R p.Q n D := by
  obtain_dep ⟨_,oa,lev⟩ := p.map.level
  have tr := ja_value_trans_l K lev
  obtain_dep ⟨_,_,_,_,src,dst,f⟩ := p.map.graph
  have da x (xd : M.mem x D) : M.mem x A := by
    obtain_dep ⟨_,_,xy⟩ := (pre _).mp xd
    exact f.inject.1.input_mem_of_pairMember xy
  refine ⟨?_,?_,?_⟩
  · intro x xd
    obtain_dep ⟨_,yc,xy⟩ := (pre x).mp xd
    exact (f.mem_l k src dst xy p.carrier).mpr (cl.1 _ yc)
  · intro o a b c ad bd cd x val
    obtain_dep ⟨_,uc,au⟩ := (pre a).mp ad
    obtain_dep ⟨_,vc,bv⟩ := (pre b).mp bd
    obtain_dep ⟨_,wc,cw⟩ := (pre c).mp cd
    have xa := (ja_value_closed_l K oa lev).1 o _ _ _ (da _ ad) (da _ bd) (da _ cd) _ val
    obtain_dep ⟨y,_,xy⟩ := f.inject.1.2.2 _ xa
    have hit := (f.rud_l I k src dst tr p.map.trans o au bv cw xy).mp val
    exact (pre x).mpr ⟨y,cl.2.1 o _ _ _ uc vc wc y hit,xy⟩
  · intro F nf x xd y xy
    obtain_dep ⟨_,ng,fg⟩ := p.large_l Z nf
    obtain_dep ⟨_,uc,xu⟩ := (pre _).mp xd
    have yr := ((p.ops.bound_l nf).2.2.bound_l xy).2
    obtain_dep ⟨v,_,yv⟩ := f.inject.1.2.2 y (tr R (f.inject.1.input_mem_of_pairMember p.carrier) y yr)
    exact (pre _).mpr ⟨v,cl.2.2 _ ng _ uc _
      ((f.entry_l k src dst tr p.map.trans xu yv fg).mp xy),yv⟩

theoremₛ image_l (cl : Ra_mclosed_d R p.Q n D)
    (im : ∀ y, M.mem y C ↔ ∃ x, M.mem x D ∧ Rd_entry_d x y e) :
    Ra_mclosed_d W P n C := by
  obtain_dep ⟨_,_,lev⟩ := p.map.level
  have tr := ja_value_trans_l K lev
  obtain_dep ⟨_,_,_,_,src,dst,f⟩ := p.map.graph
  have take {x} (xd : M.mem x D) := f.inject.1.2.2 x
    (tr R (f.inject.1.input_mem_of_pairMember p.carrier) x (cl.1 _ xd))
  refine ⟨?_,?_,?_⟩
  · intro y yc
    obtain_dep ⟨_,xd,xy⟩ := (im y).mp yc
    exact (f.mem_l k src dst xy p.carrier).mp (cl.1 _ xd)
  · intro o a b c ac bc cc y val
    obtain_dep ⟨_,ud,ua⟩ := (im a).mp ac
    obtain_dep ⟨_,vd,vb⟩ := (im b).mp bc
    obtain_dep ⟨_,wd,wc⟩ := (im c).mp cc
    obtain_dep ⟨x,xd,hx⟩ := cl.2.1.exists_l k o ud vd wd
    obtain_dep ⟨z,_,xz⟩ := take xd
    have hit := (f.rud_l I k src dst tr p.map.trans o ua vb wc xz).mp hx
    exact (im _).mpr ⟨x,xd,rd_fun_unique_l Z.1 hit val ▸ xz⟩
  · intro G ng y yc z yz
    obtain_dep ⟨F,nf,fg⟩ := p.small_l Z ng
    obtain_dep ⟨x,xd,xy⟩ := (im _).mp yc
    obtain_dep ⟨w,_,xw⟩ := (p.ops.bound_l nf).2.2.2.1 x (cl.1 _ xd)
    have wd := cl.2.2 _ nf x xd _ xw
    obtain_dep ⟨v,_,wv⟩ := take wd
    have yv := (f.entry_l k src dst tr p.map.trans xy wv fg).mp xw
    exact (im _).mpr ⟨w,wd,(fn0_function_l k (t.bound_l Z ng)).1.2 _ _ _ yv yz ▸ wv⟩

theoremₛ span_l (a : Ra_mspan_d W P n s q N i C) (fix : ∀ x, M.mem x b → Rd_entry_d x x e)
    (sb : M.MemberSubset s b) (uq : Rd_entry_d u q e)
    (low : ∀ j, M.mem j i → ∀ z, Rd_entry_d j z N → M.mem z b) :
    ∃ D, Ra_mspan_d R p.Q n s u N i D ∧ ∀ x, M.mem x b → (M.mem x D ↔ M.mem x C) := by
  have fn := (p.map.inject_l Z).1
  obtainₛ D,read := ⟪x ∈ A | ∃ y ∈ C, rd_entry0_sat_l(x,y,e)⟫
  have pre x : M.mem x D ↔ ∃ y, M.mem y C ∧ Rd_entry_d x y e :=
    (read x).trans ⟨And.right,fun v => ⟨fn.input_mem_of_pairMember v.choose_spec.2,v⟩⟩
  have same x (xb : M.mem x b) : M.mem x D ↔ M.mem x C := by
    refine (pre _).trans ⟨?_,fun xc => ⟨x,xc,fix x xb⟩⟩
    rintro ⟨y,yc,xy⟩
    exact fn.1.2 x y x xy (fix x xb) ▸ yc
  refine ⟨D,⟨⟨fun x xs => (same x (sb x xs)).mpr (a.1.1 x xs),
    (pre _).mpr ⟨q,a.1.2.1,uq⟩,fun j ji z jz =>
      (same _ (low _ ji _ jz)).mpr (a.1.2.2 j ji z jz)⟩,p.preimage_l Z a.2.1 pre,?_⟩,same⟩
  intro B seed cl
  obtainₛ E,cut := ⟪y ∈ T | ∃ x ∈ B, rd_entry0_sat_l(x,y,e)⟫
  have im y : M.mem y E ↔ ∃ x, M.mem x B ∧ Rd_entry_d x y e :=
    (cut y).trans ⟨And.right,fun v => ⟨fn.output_mem_of_pairMember v.choose_spec.2,v⟩⟩
  have ce := a.2.2 _ ⟨fun x xs => (im _).mpr ⟨x,seed.1 x xs,fix x (sb x xs)⟩,
    (im _).mpr ⟨u,seed.2.1,uq⟩,fun j ji z jz => (im _).mpr
      ⟨z,seed.2.2 j ji z jz,fix z (low j ji z jz)⟩⟩ (p.image_l Z cl im)
  intro x xd
  obtain_dep ⟨y,yc,xy⟩ := (pre _).mp xd
  obtain_dep ⟨v,vb,vy⟩ := (im _).mp (ce y yc)
  exact (p.map.inject_l Z).2 v x y vy xy ▸ vb

end Dj_program_copy_m
end YesMetaZFC.SetTheory.InnerModel

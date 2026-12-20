import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteMap

/-! # 相对基本运算的闭集沿有限运算映射传递

在宏后继取逆像时只需要后继的逐元素像，后继本身可以在映射的定义域之外。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Ra_fin_map_d
open Definitional.Project
universe u
variable {M : Structure.{u}} {X A Y B f C D W V S T : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
variable (m : Ra_fin_map_d k X A Y B f) (h : Ra_closed_d A X)
include m h

theoremₛ closed_image_l (ran : ∀ y, M.mem y D ↔ ∃ x, Rd_entry_d x y f) :
    Ra_closed_d B D := by
  constructor
  · intro o a b c ad bd cd y val
    obtain_dep ⟨r,ra⟩ := (ran _).mp ad
    obtain_dep ⟨s,sb⟩ := (ran _).mp bd
    obtain_dep ⟨t,tc⟩ := (ran _).mp cd
    have src {x y} (e : Rd_entry_d x y f) := m.inject.1.input_mem_of_pairMember e
    obtain_dep ⟨x,xx,hx⟩ := h.1.exists_l k o (src ra) (src sb) (src tc)
    obtain_dep ⟨z,_,xz⟩ := m.inject.1.2.2 x xx
    exact (ran y).mpr ⟨x,rd_fun_unique_l Z.1 (m.rud o ra sb tc xz hx) val ▸ xz⟩
  · intro a ad y cut
    obtain_dep ⟨r,ra⟩ := (ran _).mp ad
    obtain_dep ⟨x,rx⟩ := ra_cut_exists_l k A r
    obtain_dep ⟨z,_,xz⟩ := m.inject.1.2.2 x (h.2 r (m.inject.1.input_mem_of_pairMember ra) x rx)
    exact (ran y).mpr ⟨x,ra_cut_unique_l Z.1 (m.cut ra xz rx) cut ▸ xz⟩

theoremₛ closed_preimage_l (cl : Ra_closed_d B D)
    (pre : ∀ x, M.mem x C ↔ ∃ y, M.mem y D ∧ Rd_entry_d x y f) : Ra_closed_d A C := by
  have src x (xc : M.mem x C) : M.mem x X := by
    obtain_dep ⟨_,_,xy⟩ := (pre _).mp xc
    exact m.inject.1.input_mem_of_pairMember xy
  constructor
  · intro o a b c ac bc cc x val
    obtain_dep ⟨r,rd,ar⟩ := (pre _).mp ac
    obtain_dep ⟨s,sd,bs⟩ := (pre _).mp bc
    obtain_dep ⟨t,td,ct⟩ := (pre _).mp cc
    obtain_dep ⟨y,_,xy⟩ := m.inject.1.2.2 x (h.1 o a b c (src a ac) (src b bc) (src c cc) x val)
    exact (pre x).mpr ⟨y,cl.1 o r s t rd sd td y (m.rud o ar bs ct xy val),xy⟩
  · intro a ac x cut
    obtain_dep ⟨r,rd,ar⟩ := (pre _).mp ac
    obtain_dep ⟨y,_,xy⟩ := m.inject.1.2.2 x (h.2 a (src a ac) x cut)
    exact (pre x).mpr ⟨y,cl.2 r rd y (m.cut ar xy cut),xy⟩

theoremₛ step_l (tr : M.TransitiveSet X) (wv : Rd_entry_d W V f) (src : Ja_step_d A W S) (dst : Ja_step_d B V T)
    {x y} (xy : Rd_entry_d x y f) (xs : M.mem x S) : M.mem y T := by
  obtainₛ C,read := ⟪x ∈ X | ∃ y ∈ T, rd_entry0_sat_l(x,y,f)⟫
  have pre x : M.mem x C ↔ ∃ y, M.mem y T ∧ Rd_entry_d x y f :=
    (read x).trans ⟨And.right,fun v => ⟨m.inject.1.input_mem_of_pairMember v.choose_spec.2,v⟩⟩
  obtain ⟨cl,vt,vT⟩ := ja_step_spec_l K dst
  have wc : M.MemberSubset W C := by
    intro u uw
    have wx := m.inject.1.input_mem_of_pairMember wv
    obtain_dep ⟨z,_,uz⟩ := m.inject.1.2.2 u (tr W wx u uw)
    exact (pre u).mpr ⟨z,vt z ((m.member uz wv).mp uw),uz⟩
  have sc := ja_step_le_l K wc ((pre W).mpr ⟨V,vT,wv⟩) (m.closed_preimage_l Z h cl pre) src
  obtain_dep ⟨z,zt,xz⟩ := (pre x).mp (sc x xs)
  exact m.inject.1.1.2 _ _ _ xz xy ▸ zt

end YesMetaZFC.SetTheory.InnerModel.Ra_fin_map_d

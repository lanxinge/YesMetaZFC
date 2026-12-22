import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateWeakCondensation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSmallStep
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSmallChoice

/-! # 弱凝聚所需的规范操作

在相对有限基之外只加入两个单值操作，选非空集合的最小成员以及选最小生成容器。
这两个操作同时作用于层内一个小集合后，结果仍有层内编号。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A a X κ D B U f z : M.Domain}
variable {γ L H : M.Domain}

variable (e : Extensional M) in
set_predicate Ra_pick_d / ra_pick_m (X L x y) in M using e :=
  ⟪y ∈ X ∧ (y ∈ x ∨ (num0_sat_l[0] (x) ∧ Formula.satisfies_extensionalEq_iff_eq(y,x))) ∧
    ∀ z ∈ X, rd_entry0_sat_l(z,y,L) →
      ¬ (z ∈ x ∨ (num0_sat_l[0] (x) ∧ Formula.satisfies_extensionalEq_iff_eq(z,x)))⟫

variable (l : M.Models KP) in
set_predicate Ra_box_min_d / ra_box_min_m (A X L x y) in M using l,l.1 :=
  ⟪y ∈ X ∧ Ra_box_d(A,x,y) ∧ ∀ z ∈ X, rd_entry0_sat_l(z,y,L) → ¬ Ra_box_d(A,x,z)⟫

variable (l : M.Models KP) in
set_predicate Ra_weak_step_d / ra_weak_step_m (A X L B D) in M using l,l.1 :=
  ⟪B ⊆ D ∧ (∀ y, rd_value_sat_l(B,y) → y ∈ D) ∧
    ∀ x ∈ B, ∀ y, (Ra_cut_d(A,x,y) ∨ Ra_pick_d(X,L,x,y) ∨ Ra_box_min_d(A,X,L,x,y)) → y ∈ D⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (oa : M.IsOrdinal a) (lx : Ja_value_d A a X)
  (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X L)
include Z oa lx og ord

theoremₛ Ra_small_d.weak_step_l (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ) (kx : M.mem κ X)
    (s : Ra_small_d k κ X B) : ∃ D, Ra_small_d k κ X D ∧ Ra_weak_step_d A X L B D := by
  obtain_dep ⟨R,r,step⟩ := s.step_l Z oa lx kx hw lim
  obtain_dep ⟨E,e,small⟩ := s.members_l Z oa lx og ord kx
  obtain_dep ⟨V,v,box⟩ := s.boxes_l Z oa lx og ord kx hw
  obtain_dep ⟨T,u,t⟩ := e.union_l Z oa lx kx hw lim v
  obtain_dep ⟨D,q,d⟩ := r.union_l Z oa lx kx hw lim t
  have rd y ry := (q y).mpr (.inl ((step y).mpr ry))
  refine ⟨D,d,fun y h => rd y (.inl h),fun y h => rd y (.inr (.inl h)),?_⟩
  rintro x xb y (cut | pick | b)
  · exact rd y (.inr (.inr ⟨x,xb,cut⟩))
  · exact (q y).mpr (.inr ((u y).mpr (.inl ((small y).mpr ⟨x,xb,pick⟩))))
  · exact (q y).mpr (.inr ((u y).mpr (.inr ((box y).mpr ⟨x,xb,b⟩))))

theoremₛ Ra_weak_step_d.condensation_l (hw : M.IsOmega ω) (hx : M.MemberSubset H X)
    (h : Ra_weak_step_d A X L H H) : Ra_weak_d A H := by
  have wo := (ra_order_coherence_l K og ord).2.1
  have tr := ja_value_trans_l K lx
  refine ⟨⟨fun r x y z xh yh zh v op => h.2.1 v ⟨r,x,y,z,xh,yh,zh,op⟩,
    fun x xh y c => h.2.2 x xh y (.inl c)⟩,?_,?_⟩
  · intro x xh ne
    obtain_dep ⟨y,yx,min⟩ := wo.least x (tr x (hx x xh)) ne
    have yy := tr x (hx x xh) y yx
    refine ⟨y,h.2.2 x xh y (.inr (.inl ⟨yy,.inl yx,?_⟩)),yx⟩
    rintro z zx zy (hit | empty)
    · rcases min z hit with eq | yz
      · exact wo.linear.2.1.1 y yy ((Z.1.eq_of_same_members y z eq).symm ▸ zy)
      · exact wo.linear.2.1.1 y yy (wo.linear.2.1.2 y yy z zx y yy yz zy)
    · exact empty.1 y yx
  · intro x xh
    obtain_dep ⟨w,wx,box⟩ := ra_box_uniform_l Z hw oa lx (hx x xh)
    obtainₛ S,cut := ⟪v ∈ X | Ra_box_d(A,x,v)⟫
    obtain_dep ⟨v,vs,min⟩ := wo.least S (fun y hy => ((cut y).mp hy).1)
      ⟨w,(cut w).mpr ⟨wx,box x (.inl rfl)⟩⟩
    obtain ⟨vx,cert⟩ := (cut v).mp vs
    refine ⟨v,h.2.2 x xh v (.inr (.inr ⟨vx,cert,?_⟩)),cert⟩
    intro u ux uv b
    rcases min u ((cut u).mpr ⟨ux,b⟩) with eq | vu
    · exact wo.linear.2.1.1 v vx ((Z.1.eq_of_same_members v u eq).symm ▸ uv)
    · exact wo.linear.2.1.1 v vx (wo.linear.2.1.2 v vx u ux v vx vu uv)

end YesMetaZFC.SetTheory.InnerModel

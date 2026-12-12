import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstProgramName
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNativeSupport

/-! # 有限低序数支持的规范取值

每份支持解出一个原生 Σ₁ 公式、返回位置及序数实参列。
对原层的规范 Skolem 图求值，所得值域恰为第一投影生成的壳。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Ra_nv_val_d / ra_nv_val_m (A C L p P x) in M using k :=
  ⟪∃ W ∈ C, ∃ a i s, Ra_ns_d(W,P,a,i,s) ∧ Ra_sw_val_d(A,C,L,p,a,i,s,x)⟫

theorem Ra_nv_val_d.unique_l (Z : M.Models ZF) {ω A C L p P x y : M.Domain} (hw : M.IsOmega ω)
    (wo : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) L C) (h : Ra_nv_val_d (ZF.modelsKP Z) A C L p P x)
    (g : Ra_nv_val_d (ZF.modelsKP Z) A C L p P y) : x = y := by
  obtain_dep ⟨W,_,a,i,s,src,hx⟩ := h
  obtain_dep ⟨V,_,b,j,t,dst,hy⟩ := g
  obtain ⟨rfl,rfl,rfl⟩ := src.unique_l Z hw dst
  exact hx.unique_l hy wo

theorem Ra_nv_val_d.mem_l {k : M.Models KP} {A C L p P x : M.Domain}
    (tr : M.TransitiveSet C) (h : Ra_nv_val_d k A C L p P x) : M.mem x C := by
  obtain_dep ⟨_,_,_,_,_,_,w,wC,_,_,_,_,_,tag⟩ := h
  exact (tag.2.mem_l M tr wC).1

/-- 所有内部有限的原生序数名字都能在同一投影下取值。 -/
theorem Ra_r1_d.hull_support_l (Z : M.Models ZF) {ω A α c C S ρ p β B Q d R T γ L H : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A S)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ) (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d R)
    (og : M.IsOrdinal γ) (hL : Ra_order_value_d A γ C L)
    (seed : ∀ y, M.mem y T ↔ M.mem y ρ ∨ y = p) (hull : Ra_sw_hull_d (ZF.modelsKP Z) ω A C L T H) :
    ∀ x, M.mem x H ↔ ∃ P, M.mem P B ∧ Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P ∧ M.MemberSubset P ρ ∧
      Ra_nv_val_d (ZF.modelsKP Z) A C L p P x := by
  have low y (hy : M.mem y ρ) := ((h.height y).mp hy).1
  have lim := ja_pr1_limit_l Z hw oa hC (fun y hy => h.initial y (low y hy)) hρ
  have ωρ := ja_pr1_omega_l Z hw oa hC hρ
  intro x
  have native := h.hull_native_l Z hw oa hC hs (fun _ _ => Iff.rfl) hρ og hL seed hull (x := x)
  constructor
  · intro xH
    obtain_dep ⟨a,m,D,r,i,n,s,ha,iw,nw,fn,cert⟩ := native.mp xH
    obtain_dep ⟨W,P,wB,pB,fin,small,code⟩ := ja_ns_exists_l Z hw h.index.1 h.level lim ωρ low iw nw ha fn
    exact ⟨P,pB,fin,small,W,h.initial W wB,a,i,s,code,cert⟩
  · rintro ⟨P,_,_,small,W,_,a,i,s,code,cert⟩
    obtain_dep ⟨n,m,D,r,ha,iw,nw,fn⟩ := code.read_l Z hw lim small
    exact native.mpr ⟨a,m,D,r,i,n,s,ha,iw,nw,fn,cert⟩

end YesMetaZFC.SetTheory.InnerModel

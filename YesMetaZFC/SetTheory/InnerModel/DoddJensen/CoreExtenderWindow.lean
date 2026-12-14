import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderDescent
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound

/-! # 按生成界和鼠模型初段限制长扩张下降链

生成界同时限制层号、鼠模型的生成参数及函数值。初段只限制可用的鼠模型。
两者分别放大都保留已有的下降链。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ δ r P θ S A b c t u η R : M.Domain} {k : M.Models KP}
local_alias "I" => kp_pair_l k

section
variable (p : M.Models KP)
set_predicate Dj_built_d / dj_built_m (ω θ S x) in M using p,p.1 :=
  ⟪∃ i ∈ θ, ∃ a ∈ θ, ∃ A T Y, Dj_front_d(ω,i,A) ∧ A ⊆ S ∧ Tc_d(A,T) ∧
    Relative.ja_value_sat_l(T,a,Y) ∧ x ∈ Y⟫

set_predicate Dj_local_desc_d / dj_local_desc_m (ω κ r θ S δ) in M using p,p.1 :=
  ⟪∃ F T, Dj_long_chain_d(ω,κ,r,δ,θ,F,T) ∧
    ∀ i f, rd_entry0_sat_l(i,f,F) → Dj_built_d(ω,θ,S,f)⟫

set_predicate Dj_support_bound_d / dj_support_bound_m (ω κ r P δ b) in M using p,p.1 :=
  ⟪∀ θ ∈ δ, ∀ S, Dj_front_d(ω,θ,S) → S ⊆ P →
    Dj_local_desc_d(ω,κ,r,θ,S,δ) → Dj_local_desc_d(ω,κ,r,θ,S,b)⟫
end

section
variable {p : M.Models KP}

theoremₛ Dj_local_desc_d.mono_l {U} (h : Dj_local_desc_d p ω κ r θ S b) (te : M.MemberSubset θ η)
    (su : M.MemberSubset S U) (bc : M.MemberSubset b c) : Dj_local_desc_d p ω κ r η U c := by
  obtain_dep ⟨F,T,⟨tn,fn,rows,step⟩,low⟩ := h
  refine ⟨F,T,⟨tn.mono_target_l bc,fn,fun i f edge =>
    ⟨(rows i f edge).1,(rows i f edge).2.mono_target_l te⟩,step⟩,?_⟩
  intro i f edge
  obtain_dep ⟨j,jt,a,aθ,A,T,Y,front,sub,tc,level,fy⟩ := low i f edge
  exact ⟨j,te _ jt,a,te _ aθ,A,T,Y,front,fun x hx => su _ (sub x hx),tc,level,fy⟩

theoremₛ Dj_local_desc_d.support_l (Z : M.Models ZF)
    (wd : M.mem ω δ) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) δ)
    (h : Dj_local_desc_d p ω κ r θ S δ) : ∃ b, M.mem b δ ∧ Dj_local_desc_d p ω κ r θ S b := by
  obtain_dep ⟨F,T,⟨tn,rest⟩,low⟩ := h
  let J := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨b,bd,fn⟩ := ZF.ord_range_bound_l J Z reg wd
    (ZF.exists_inclusionInjection Z J (fun _ h => h)) (fn0_function_l (ZF.modelsKP Z) tn)
  exact ⟨b,bd,F,T,⟨fn0_of_function_l (ZF.modelsKP Z) fn,rest⟩,low⟩
end

theoremₛ Dj_cut_d.mono_l (wo : M.IsSetCodedWellOrder I R P)
    (read : ∀ x y, Rd_entry_d x y R ↔ M.mem x P ∧ M.mem y P ∧ Dj_mouse_lt_d k ω x y)
    (left : Dj_cut_d k ω P θ t S) (right : Dj_cut_d k ω P η u A)
    (te : M.MemberSubset θ η) (tu : u = P ∨ t = u ∨ Rd_entry_d t u R) :
    M.MemberSubset S A := by
  intro s ss
  obtain ⟨sp,short,low⟩ := (left s).mp ss
  refine (right s).mpr ⟨sp,short.mono_l te,?_⟩
  rcases tu with top | rfl | lt
  · exact .inl top
  · exact low
  obtain ⟨tp,up,_⟩ := (read t u).mp lt
  refine .inr (fun us => low.elim (fun top => KP.mem_irrefl_d k P (top ▸ tp)) (fun notLow => ?_))
  apply notLow
  right
  apply ((read t s).mp ?_).2.2
  rcases us with rfl | us
  · exact lt
  · exact wo.linear.2.1.2 t tp u up s sp lt ((read u s).mpr ⟨up,sp,us⟩)

end YesMetaZFC.SetTheory.InnerModel

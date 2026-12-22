import YesMetaZFC.SetTheory.LargeCardinal.Extender.FragmentDefinition
import YesMetaZFC.Model.SetTheory.Internal.QuotientTags

/-! # 原始活动语言的编码

用标号 0 记录被动序列，用标号 1 记录满足 F* 的四元组。
各记录的所有坐标都是被动载体中的实际元素。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

variable {ξ U : M.Domain}

variable (l₀ : M.Models KP) in
set_predicate Eg_mark_d / eg_mark_m (ω A X d b χ β F p) in M using l₀,l₀.1 :=
  ⟪(∃ t ∈ X, ra_tag_sat_l[0] (X,p,t) ∧ t ∈ A) ∨
    ∃ t ∈ X, ra_tag_sat_l[1] (X,p,t) ∧ ∃ ξ ∈ X, ∃ γ ∈ X, ∃ a ∈ X, ∃ x ∈ X,
      Rd_quad_d(t,ξ,γ,a,x) ∧ Eg_star_d(ω,A,A,d,b,χ,β,F,ξ,γ,a,x)⟫

variable (l₀ : M.Models KP) in
set_predicate Eg_active_d / eg_active_m (ω A X d b χ β F U) in M using l₀,l₀.1 :=
  ⟪∀ p, p ∈ U ↔ p ∈ X ∧ Eg_mark_d(ω,A,X,d,b,χ,β,F,p)⟫

include Z in
theoremₛ eg_active_exists_l (ω A X d b χ β F : M.Domain) :
    ∃ U, Eg_active_d ω A X d b χ β F U := by
  obtainₛ U,read := ⟪p ∈ X | Eg_mark_d(ω,A,X,d,b,χ,β,F,p)⟫
  exact ⟨U,read⟩

variable (l₀ : M.Models KP) (active : Eg_active_d ω A X d b χ β F U)
include l₀ active

theoremₛ Eg_active_d.passive_l (px : M.mem p X) (tx : M.mem t X) (tag : Ra_tag_d 0 X p t) :
    M.mem p U ↔ M.mem t A := by
  apply (active p).trans
  refine ⟨?_,fun h => ⟨px,.inl ⟨t,tx,tag,h⟩⟩⟩
  rintro ⟨_,⟨u,_,tg,h⟩ | ⟨u,_,tg,_⟩⟩
  · exact (tg.unique_l l₀ tag).2 ▸ h
  · exact (Nat.succ_ne_zero 0 (tg.unique_l l₀ tag).1).elim

theoremₛ Eg_active_d.star_l (px : M.mem p X) (tx : M.mem t X) (tag : Ra_tag_d 1 X p t)
    (tr : M.TransitiveSet X) (h : Rd_quad_d t ξ γ a x) :
    M.mem p U ↔ Eg_star_d ω A A d b χ β F ξ γ a x := by
  obtain ⟨ix,gx,ax,xx⟩ := h.mem_l tr tx
  apply (active p).trans
  refine ⟨?_,fun hp => ⟨px,.inr ⟨t,tx,tag,ξ,ix,γ,gx,a,ax,x,xx,h,hp⟩⟩⟩
  rintro ⟨_,⟨u,_,tg,_⟩ | ⟨u,_,tg,i,_,j,_,s,_,y,_,hq,hp⟩⟩
  · exact (Nat.succ_ne_zero 0 (tag.unique_l l₀ tg).1).elim
  · obtain rfl := (tag.unique_l l₀ tg).2
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h.unique_l hq
    exact hp

end YesMetaZFC.SetTheory.LargeCardinal

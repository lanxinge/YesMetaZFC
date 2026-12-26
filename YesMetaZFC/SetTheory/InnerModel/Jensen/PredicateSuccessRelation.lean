import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradePairs
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageRecords

/-! # 全部低名字的成功关系 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R f g i x a A t H D F p u α B U G : M.Domain}
variable {σ θ K v q n w : M.Domain}

/-- 在低层 U 上用 a 表示具体的查询界和名字。对所有低域使用同一个 H。 -/
def Rk_register_d (X D σ U : M.Domain) (Φ Ψ : M.Domain → M.Domain → Prop) (H : M.Domain) : Prop :=
  ∀ p, M.mem p H ↔ M.mem p U ∧ ∃ x, M.mem x U ∧ ∃ a, M.mem a U ∧ KPair_d M p x a ∧
    ∃ w, Rk_success_d X D σ Φ Ψ x a w

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl
variable {kind : Ru_kind M} {Φ Ψ : M.Domain → M.Domain → Prop}
    (prior : Rk_prev_d k ω c X θ D kind)
    (name : Ru_def_d hs kind (n := 2) (fun v => Φ (v 0) (v 1)))
    (matrix : Rs_def_d hs (n := 2) (fun v => Ψ (v 0) (v 1)))
include prior name matrix

/-- 将两份二元定义编成实际的图，在背景模型中分离出全部成功对。
名字只需在成功处单值。 -/
theoremₛ Rk_prev_d.register_l (ux : M.MemberSubset U X) (σ : M.Domain) :
    ∃ H, Rk_register_d X D σ U Φ Ψ H := by
  haveₛ⟨F,_,f⟩ := prior.ready.pairs_l Z hw oa lx hs cl name
  haveₛ⟨G,_,g⟩ := prior.ready.pairs_l Z hw oa lx hs cl
    (prior.ready.first_l Z hw oa lx hs matrix) (Φ := Ψ)
  obtainₛ H,read := ⟪p ∈ U | ∃ x ∈ U, ∃ a ∈ U, kpair0_sat_l(p,x,a) ∧
    ∃ w ∈ X, rd_entry0_sat_l(w,x,G) ∧ ∃ i ∈ σ, ∃ u ∈ X, kpair0_sat_l(a,i,u) ∧
      rd_entry0_sat_l(u,w,F) ∧ (∀ v ∈ X, rd_entry0_sat_l(u,v,F) → v = w) ∧
      ∃ q ∈ X, ∃ t ∈ X, Rth_at_d(D,i,q,t) ∧ rd_triple0_sat_l(w,i,q,t)⟫
  refine ⟨H,fun p => (read p).trans (and_congr_right fun _ => ⟨?_,?_⟩)⟩
  · rintro ⟨x,xu,a,au,key,w,wx,hit,i,is',u,uu,tag,val,one,entry⟩
    exact ⟨x,xu,a,au,key,w,wx,((g _ _).mp hit).2.2,i,is',u,uu,tag,
      ((f _ _).mp val).2.2,fun v vx yes => one _ vx ((f _ _).mpr ⟨uu,vx,yes⟩),entry⟩
  rintro ⟨x,xu,a,au,key,w,wx,hit,i,is',u,uu,tag,val,one,entry⟩
  exact ⟨x,xu,a,au,key,w,wx,(g _ _).mpr ⟨wx,ux _ xu,hit⟩,i,is',u,uu,tag,
    (f _ _).mpr ⟨uu,wx,val⟩,fun v vx yes => one _ vx ((f _ _).mp yes).2.2,entry⟩

end YesMetaZFC.SetTheory.InnerModel

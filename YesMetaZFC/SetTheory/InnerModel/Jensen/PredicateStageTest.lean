import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageSuccess
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformWindow
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformFiniteSupport

/-! # 在同一低域上判定此前全部成功阶段
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c f P i x a V n h D p η m E T N σ κ θ K : M.Domain}
variable {O : M.Domain}

variable (k : M.Models KP) in
/-- 在四张已有表中判定 η 阶段是否成功。名字的有限性由域 V 内的单射见证。 -/
set_predicate Rst_check_d / rst_check_m (ω O N E T V η) in M using k.1 :=
  ⟪∃ i ∈ η, ∃ P ∈ V, P ⊆ η ∧ (∃ n ∈ ω, ∃ f ∈ V, co_inj0_sat_l(P,n,f)) ∧
    ∃ a ∈ V, kpair0_sat_l(a,i,P) ∧ Rk_pass_d(O,N,E,T,V,a)⟫

theoremₛ rst_check_delta_l {n} (ω O N E T V η : Term n) :
    (rst_check_m ω O N E T V η).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (.atom ..)
    (.conj (.existsMem _ (.existsMem _ (co_inj0_delta_l ..)))
      (.existsMem _ (.conj (kpair0_delta_l ..) (rk_pass_delta_l ..))))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {g : Ru_kind M} {Φ Ψ : M.Domain → M.Domain → Prop}
include Z

/-- 每个小于给定界的阶段都用同一批答案表。检验结果不依赖于
所选的容纳层，也不依赖于其中的编号。 -/
theoremₛ Rk_data_d.stage_l (hw : M.IsOmega ω) (ot : M.IsOrdinal θ)
    (lev : Rth_level_d k ω c X θ n D σ) (prior : Rk_prev_d k ω c X θ D g)
    (tv : M.TransitiveSet V) (dom : Rk_domain_d ω V κ) (vx : M.mem V X)
    (tr : M.TransitiveSet X) (xx : M.mem x X) (pair : KPair_d M p V x)
    (data : Rk_data_d k ω c X σ g Φ Ψ O N E T V p f κ)
    (ev : M.MemberSubset η V) :
    Rst_check_d ω O N E T V η ↔ Rst_seen_d k ω X D σ Φ Ψ η x := by
  haveₛ⟨cv,wv,cap⟩ := dom
  have read {a} (av : M.mem a V) := data.pass_l Z hw ot lev prior tv cv wv vx tr xx pair cap av
  constructor
  · rintro ⟨i,ie,P,_,sub,⟨m,mw,h,_,inj⟩,a,av,key,yes⟩
    exact ⟨i,ie,P,⟨m,mw,h,(co_inj0_iff_l k).mp inj⟩,sub,a,key,(read av).mp yes⟩
  rintro ⟨i,ie,P,fin,sub,a,key,yes⟩
  have iv := ev i ie
  have pv : M.MemberSubset P V := fun _ h => ev _ (sub _ h)
  have pv' := rd_finite_mem_l Z hw cv iv fin pv
  have av := cv .opair i P i iv pv' iv a (rd_opair_value_l Z.1 key)
  refine ⟨i,ie,P,pv',sub,?_,a,av,key,(read av).mpr yes⟩
  haveₛ⟨m,mw,h,inj⟩ := fin
  have hv := rd_finite_graph_l Z hw cv ⟨i,iv⟩ pv (tv _ (wv _ mw)) ⟨m,mw,h,inj⟩ inj.1
  exact ⟨m,mw,h,hv,(co_inj0_iff_l k).mpr inj⟩

end YesMetaZFC.SetTheory.InnerModel

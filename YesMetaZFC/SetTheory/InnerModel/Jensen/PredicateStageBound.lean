import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageRecords

/-! # 提前核验候选支持与理论界
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X f P i x a b V n t h H D q w η σ K : M.Domain}

variable (k : M.Models KP) in
/-- 一份候选码在 η 以前可用。 -/
set_predicate Rst_fit_d / rst_fit_m (ω V η a) in M using k.1 :=
  ⟪∃ i ∈ η, ∃ P ∈ V, kpair0_sat_l(a,i,P) ∧ P ⊆ η ∧ ∃ n ∈ ω, ∃ f ∈ V, co_inj0_sat_l(P,n,f)⟫

theoremₛ rst_fit_delta_l {n} (ω V η a : Term n) :
    (rst_fit_m ω V η a).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.conj (.atom ..)
    (.existsMem _ (.existsMem _ (co_inj0_delta_l ..))))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {g : Ru_kind M} {Φ Ψ : M.Domain → M.Domain → Prop}
include Z

/-- 固定一张记录表以后，此前各阶段只是对名字支持作有界检查。 -/
theoremₛ rst_record_l (hw : M.IsOmega ω) (tv : M.TransitiveSet V)
    (cv : Rd_closed_d V) (wv : M.MemberSubset ω V) (ev : M.MemberSubset η V)
    (row : ∀ a, Rd_entry_d i a H ↔ M.mem a V ∧ ∃ w, Rk_success_d X D σ Φ Ψ x a w) :
    Rst_seen_d k ω X D σ Φ Ψ η x ↔
      ∃ a, M.mem a V ∧ Rd_entry_d i a H ∧ Rst_fit_d ω V η a := by
  constructor
  · rintro ⟨b,be,P,fin,sub,a,key,ok⟩
    have bv := ev b be
    have low : M.MemberSubset P V := fun _ h => ev _ (sub _ h)
    have pv := rd_finite_mem_l Z hw cv bv fin low
    have av := cv .opair b P b bv pv bv a (rd_opair_value_l Z.1 key)
    haveₛ⟨n,nw,f,inj⟩ := fin
    have fv := rd_finite_graph_l Z hw cv ⟨b,bv⟩ low (tv _ (wv _ nw)) ⟨n,nw,f,inj⟩ inj.1
    exact ⟨a,av,(row _).mpr ⟨av,ok⟩,b,be,P,pv,key,sub,n,nw,f,fv,(co_inj0_iff_l k).mpr inj⟩
  rintro ⟨a,_,ia,b,be,P,_,key,sub,n,nw,f,_,inj⟩
  exact ⟨b,be,P,⟨n,nw,f,(co_inj0_iff_l k).mp inj⟩,sub,a,key,((row _).mp ia).2⟩

theoremₛ Rst_fit_d.input_l (fit : Rst_fit_d ω V η a) (ok : Rk_success_d X D σ Φ Ψ x a w) :
    Rg_input_d X D η w ∧ Ψ w x := by
  haveₛ⟨i,ie,P,_,key,_⟩ := fit
  haveₛ⟨_,yes,_,_,_,_,tag,_,_,q,qx,t,tx,hit,wit⟩ := ok
  obtain ⟨rfl,rfl⟩ := I.injective key tag
  exact ⟨⟨i,ie,q,qx,t,tx,hit,wit⟩,yes⟩

end YesMetaZFC.SetTheory.InnerModel

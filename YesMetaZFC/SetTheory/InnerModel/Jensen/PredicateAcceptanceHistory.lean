import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHistoryLocal
import YesMetaZFC.SetTheory.InnerModel.Recursion.Injection

/-! # 逐行核验 Jensen 可接受性

给定实际的层级历史，只需检查相邻两行。最后一步直接使用历史的终值，
其余步从同一张表读出相邻的两个值。所有量词均有界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}
variable {B P p q r j u v w z ξ η : M.Domain}
variable {H R G t T : M.Domain}

variable (l : M.Models KP) in
private set_predicate Ra_check_d / ra_check_m (U V) in M using l,l.1 :=
  ⟪∀ κ ∈ V, KP.ord0_sat_l(κ) → (∃ C ∈ V, C ∉ U ∧ C ⊆ κ) → ∃ f ∈ V, Co_inj0_d(U,κ,f)⟫

private theoremₛ ra_check_delta_l {n} (U V : Term n) : (ra_check_m U V).IsDelta0 :=
  .forallMem _ (.imp (KP.ord0_delta_l ..) (.imp (.existsMem _ (.conj (.neg (.mem ..)) (.atom ..)))
    (.existsMem _ (co_inj0_delta_l ..))))

variable (l : M.Models KP) in
set_predicate Ra_accept_table_d / ra_accept_table_m (a X H) in M using l,l.1 :=
  ⟪∀ i ∈ a, ∀ U ∈ X, rd_entry0_sat_l(i,U,H) →
    (KP.succ0_sat_l(a,i) → Ra_check_d(U,X)) ∧
    ∀ j ∈ a, KP.succ0_sat_l(j,i) → ∀ V ∈ X, rd_entry0_sat_l(j,V,H) → Ra_check_d(U,V)⟫

theoremₛ ra_accept_table_delta_l {n} (a X H : Term n) : (ra_accept_table_m a X H).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.conj
    (.imp (KP.succ0_delta_l ..) (ra_check_delta_l ..))
    (.forallMem _ (.imp (KP.succ0_delta_l ..)
      (.forallMem _ (.imp (rd_entry0_delta_l ..) (ra_check_delta_l ..))))))))

private theoremₛ ra_check_iff_l (l : M.Models KP) : Ra_check_d U V ↔ Ra_accept_step_d l U V := by
  constructor
  · intro h i iv oi fresh
    exact (h i iv oi fresh).imp fun _ p => ⟨p.1,(co_inj0_iff_l l).mp p.2⟩
  · intro h i iv oi fresh
    exact (h i iv oi fresh).imp fun _ p => ⟨p.1,(co_inj0_iff_l l).mpr p.2⟩

theoremₛ Ra_history_d.acceptable_iff_l (hist : Ra_history_d A a X H) :
    Ra_acceptable_d k A a ↔ Ra_accept_table_d a X H := by
  obtain ⟨lx,read⟩ := ra_history_sound_l Z hist
  have oa := hist.1
  constructor
  · intro acc i ia U _ iu
    have lu := read i U iu
    constructor
    · intro step
      exact (ra_check_iff_l k).mpr (acc i ia U X lu (ja_successor_l K (oa.mem ia) step lu lx))
    · intro j _ step V _ jv
      exact (ra_check_iff_l k).mpr (acc i ia U V lu (ja_successor_l K (oa.mem ia) step lu (read j V jv)))
  · intro table i ia U V lu next
    obtain_dep ⟨P,px,ip⟩ := hist.2.1.2.1 i ia
    obtain rfl := ja_value_unique_l K lu (read i P ip)
    have ok := table i ia U px ip
    have oi := oa.mem ia
    obtain_dep ⟨j,oj,step⟩ := KP.ordinal_successor_l k oi
    apply (ra_check_iff_l k).mp
    rcases KP.ordinal_trichotomy_l k oj oa with eq | ja | aj
    · subst j
      exact ja_step_unique_l K (ja_successor_l K oi step lu lx) next ▸ ok.1 step
    · obtain_dep ⟨Q,qx,jq⟩ := hist.2.1.2.1 j ja
      exact ja_step_unique_l K (ja_successor_l K oi step lu (read j Q jq)) next ▸ ok.2 j ja step Q qx jq
    · rcases (step a).mp aj with ai | eq
      · exact (KP.mem_irrefl_d k a (oa.transitive i ia a ai)).elim
      · exact (KP.mem_irrefl_d k i (Z.1.eq_of_same_members a i eq ▸ ia)).elim

end YesMetaZFC.SetTheory.InnerModel

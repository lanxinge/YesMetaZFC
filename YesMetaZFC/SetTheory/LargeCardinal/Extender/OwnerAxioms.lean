import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch
import YesMetaZFC.SetTheory.LargeCardinal.Extender.NormalSource
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence

/-! # 传递供体中的相对短扩张子公理
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y f g i x a b r δ A V n h H D F q p α β μ : M.Domain}
variable {m B L s T U κ K : M.Domain}

/-- 在传递供体中逐项验证短扩张子。闭包、完备性和正规性只量化
供体已有的测试与函数，并记录所得见证也在同一供体中。 -/
structure Ex_owner_d (I : kpair_convention_l.Interpretation M) (ω κ L F X : M.Domain) : Prop where
  omega : M.IsOmega ω
  critical : M.IsOrdinal κ
  cardinal : ∀ i, M.mem i κ → ∀ f, M.mem f X → ¬ M.IsSetBijectionFromTo I f i κ
  uncountable : M.mem ω κ
  length : M.IsOrdinal L
  above : M.mem κ L
  graph : M.IsSetFunction I F
  measures : Em_source_d ω κ L X F
  coherent : ∀ m n q a b U V A, M.mem m ω → M.mem n ω → M.mem A X →
    Fn0_d m n q → Fn0_d n L a → Cp0_d m n L q a b → Rd_entry_d a V F → Rd_entry_d b U F →
    (∀ s, M.mem s A → Fn0_d m κ s) → ∃ B, M.mem B X ∧ Es_pull_d m n κ q A B ∧ (M.mem B V ↔ M.mem A U)
  complete : ∀ n a U D, M.mem n ω → Fn0_d n L a → Rd_entry_d a U F → Ep_space_d κ n D →
    ∀ μ, M.mem μ κ → ∀ f, M.mem f X → Fn0_d μ U f →
      ∃ B, M.mem B U ∧ ∀ x, M.mem x B ↔ M.mem x D ∧ Ed_all_d μ U f x
  atoms : ∀ (p : Bool) n a U i r α β, M.mem n ω → Fn0_d n L a → Rd_entry_d a U F →
    Rd_entry_d i α a → Rd_entry_d r β a → ∃ T, M.mem T X ∧
      (∀ s, M.mem s T ↔ Fn0_d n κ s ∧ Ea_test_d p κ i r s) ∧
        (M.mem T U ↔ if p then α = β else M.mem α β)
  normal : En_source_d ω κ L X F
  principal : ∀ n a U, M.mem n ω → Fn0_d n κ a → Rd_entry_d a U F →
    ∀ A, M.mem A X → (M.mem A U ↔ (∀ s, M.mem s A → Fn0_d n κ s) ∧ M.mem a A)
  nonprincipal : ∀ a U i α, Rd_entry_d a U F → Rd_entry_d i α a → ¬ M.mem α κ → Ed_nonprincipal_d U
  countable : ∀ H f, M.mem H X → M.mem f X → Ef_levels_d ω κ H →
    Es_fiber_d I ω L F H f → ∃ g, M.mem g X ∧ Ef_fiber_d ω κ H g

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 极限秩模型中的实际短扩张子给出相对公理的第一种实现。 -/
theoremₛ Ex_short_d.owner_l (h : Ex_short_d I ω κ L F)
    (hX : V_d I δ X) (hδ : M.IsLimitOrdinal δ) (hL : M.mem L X) : Ex_owner_d I ω κ L F X := by
  have ht := v_transitive_l I hX
  have hk := ht _ hL _ h.above
  have hw := ht _ hk _ h.uncountable
  have family {n T} (nw : M.mem n ω) (ar : ∀ s, M.mem s T → Fn0_d n κ s) : M.mem T X := by
    haveₛ⟨Y,hy,ny,ky⟩ := v_joint_bound_l I hX (ht _ hw _ nw) hk
    exact v_relations_mem_l I hX hδ hy (fun f hf p hp => ((ar f hf).1 p hp).elim fun a ha =>
      ha.2.elim fun b hb => ⟨a,ny _ ha.1,b,ky _ hb.1,hb.2⟩)
  refine ⟨h.omega,h.critical.1,fun i id' f _ bij => h.critical.2 i id' ⟨f,bij⟩,h.uncountable,
    h.length,h.above,h.graph,h.measures.source_l k (fun _ D _ _ => ZF.exists_powerSet Z D) X,?_,
    fun n a U D _ ha au sp μ md f _ => h.complete n a U D ha au sp μ md f,?_,h.normal.source_l X,
    fun n a U nw ha au A _ => h.principal n a U nw ha au A,h.nonprincipal,?_⟩
  · intro m n q a b U V A mw nw _ fq fa ab av bu ar
    haveₛ⟨B,pull,eq⟩ := h.coherent m n q a b U V A mw nw fq fa ab av bu ar
    exact ⟨B,family nw (fun _ x => ((pull _).mp x).1),pull,eq⟩
  · intro p n a U i r α β nw fa au ia ra
    haveₛ⟨T,sp,eq⟩ := h.atoms p n a U i r α β nw fa au ia ra
    exact ⟨T,family nw (fun _ x => ((sp _).mp x).1),sp,eq⟩
  intro H f _ _ levels lift
  haveₛ⟨g,hg⟩ := h.countable H f levels lift
  haveₛ⟨Y,hy,wy,ky⟩ := v_joint_bound_l I hX hw hk
  exact ⟨g,v_relation_mem_l I hX hδ hy (fun p hp => (hg.1.1 p hp).elim fun a ha =>
    ha.2.elim fun b hb => ⟨a,wy _ ha.1,b,ky _ hb.1,hb.2⟩),hg⟩

end YesMetaZFC.SetTheory.LargeCardinal

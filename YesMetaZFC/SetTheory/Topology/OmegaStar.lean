import YesMetaZFC.SetTheory.Topology.Basic
import YesMetaZFC.SetTheory.Filter.Extension
import YesMetaZFC.SetTheory.Combinatorics.FiniteError

/-! # 模型内 ω* 的自由超滤表示与 Stone 基 -/

namespace YesMetaZFC.SetTheory.Topology
open Combinatorics Descriptive Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Os_free_d / os_free_m (ω p) in M using I :=
  ⟪FilterZF.maximal_sat_d(ω,p) ∧ ∀ A ∈ p, ¬ finite_sat_l(ω,A)⟫

set_predicate Os_open_d / os_open_m (P S U) in M :=
  ⟪U ⊆ S ∧ ∀ p ∈ U, ∃ A ∈ P, A ∈ p ∧ ∀ q ∈ S, A ∈ q → q ∈ U⟫

/-- 每个非空基本开集与 U 相交。 -/
set_predicate Os_dense_d / os_dense_m (P S U) in M :=
  ⟪∀ A ∈ P, (∃ p ∈ S, A ∈ p) → ∃ p ∈ U, A ∈ p⟫

/-- 用等价的稠密开集交表述 θ < n(ω*)，包括空族。 -/
set_predicate Os_novak_gt_d / os_novak_gt_m (θ P S τ) in M using I :=
  ⟪∀ D, Formula.satisfies_cardinalLessOrEqual_iff(D,θ) →
    (∀ U ∈ D, U ∈ τ ∧ Os_dense_d(P,S,U)) → ∃ p ∈ S, ∀ U ∈ D, p ∈ U⟫

structure Os_space_d (ω P S τ : M.Domain) : Prop where
  power : M.IsPowerSetOf P ω
  points : ∀ p, M.mem p S ↔ Os_free_d I ω p
  opens : ∀ U, M.mem U τ ↔ Os_open_d P S U

theorem os_space_l (Z : M.Models ZF) {ω P} (power : M.IsPowerSetOf P ω) :
    ∃ S τ, Os_space_d I ω P S τ ∧ Top_d S τ := by
  let kp := ZF.modelsKP Z
  obtain ⟨D,pow⟩ := ZF.exists_powerSet Z P
  let φ : UnarySchema 1 := {code := closedₛ (os_free_m (𝒞 := 𝒞) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  have sat p : φ.denote ρ p ↔ Os_free_d I ω p := readₛ os_free_sat_l I Z.1 ..
  obtain ⟨S,s⟩ := ZF.separation_exists_d Z φ ρ D
  have pts p : M.mem p S ↔ Os_free_d I ω p := (s p).trans
    ⟨fun h => (sat p).mp h.2,fun h => ⟨(pow p).mpr (fun A ha => (power A).mpr (h.1.1.1 A ha)),(sat p).mpr h⟩⟩
  obtain ⟨G,pow⟩ := ZF.exists_powerSet Z S
  let ψ : UnarySchema 2 := {code := closedₛ os_open_m (.bound 2) (.bound 1) .newest}
  let η : Env M 2 := (⟨fun _ => P,fun _ => P⟩ : Env M 1).push S
  have read U : ψ.denote η U ↔ Os_open_d P S U := readₛ os_open_sat_l ..
  obtain ⟨τ,t⟩ := ZF.separation_exists_d Z ψ η G
  have op U : M.mem U τ ↔ Os_open_d P S U := (t U).trans
    ⟨fun h => (read U).mp h.2,fun h => ⟨(pow U).mpr h.1,(read U).mpr h⟩⟩
  refine ⟨S,τ,⟨power,pts,op⟩,fun U ut => ((op U).mp ut).1,?_,?_,?_,?_⟩
  · exact (op S).mpr ⟨fun _ => id,fun p hp => ⟨ω,(power ω).mpr (fun _ => id),((pts p).mp hp).1.1.2.1,fun _ h _ => h⟩⟩
  · obtain ⟨e,he⟩ := KP.exists_empty kp
    exact ⟨e,he,(op e).mpr ⟨fun p hp => (he p hp).elim,fun p hp => (he p hp).elim⟩⟩
  · intro U V hu hv
    obtain ⟨W,w⟩ := KP.intersection_exists_d kp U V
    refine ⟨W,w,(op W).mpr ⟨fun p hp => ((op U).mp hu).1 p ((w p).mp hp).1,?_⟩⟩
    intro p hp
    have ps := ((op U).mp hu).1 p ((w p).mp hp).1
    obtain ⟨A,ap,au,ua⟩ := ((op U).mp hu).2 p ((w p).mp hp).1
    obtain ⟨B,bp,bv,vb⟩ := ((op V).mp hv).2 p ((w p).mp hp).2
    obtain ⟨C,c⟩ := KP.intersection_exists_d kp A B
    have cp := (power C).mpr (fun n hn => (power A).mp ap n ((c n).mp hn).1)
    refine ⟨C,cp,FilterZF.inter_mem_d ((pts p).mp ps).1.1 au bv c,fun q qs cq => ?_⟩
    have f := ((pts q).mp qs).1.1.2.2.1
    exact (w q).mpr ⟨ua q qs (f C A cq (fun n hn => ((c n).mp hn).1) ((power A).mp ap)),
      vb q qs (f C B cq (fun n hn => ((c n).mp hn).2) ((power B).mp bp))⟩
  · intro A ht
    obtain ⟨V,v⟩ := KP.exists_union kp A
    refine ⟨V,v,(op V).mpr ⟨?_,?_⟩⟩
    · intro p pv
      obtain ⟨U,ua,pu⟩ := (v p).mp pv
      exact ((op U).mp (ht U ua)).1 p pu
    · intro p pv
      obtain ⟨U,ua,pu⟩ := (v p).mp pv
      obtain ⟨B,bp,bU,neigh⟩ := ((op U).mp (ht U ua)).2 p pu
      exact ⟨B,bp,bU,fun q qs bq => (v q).mpr ⟨U,ua,neigh q qs bq⟩⟩

end YesMetaZFC.SetTheory.Topology

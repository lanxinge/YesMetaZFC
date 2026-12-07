import YesMetaZFC.SetTheory.Ord.Code.NaturalBound
import YesMetaZFC.SetTheory.FunctionConstruction
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 捕获调度的实际祖先任务表 -/

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate_rule cq_product := Formula.satisfies_isCartesianProduct_iff
set_predicate_rule cq_function := Formula.satisfies_isFunctionFromTo_iff
set_predicate_rule cq_pair_mem := Formula.satisfies_orderedPairMem_iff
set_predicate_rule cq_code := OrderedPairConvention.Interpretation.satisfies_code_iff
set_predicate_rule cq_succ := Formula.satisfies_isSuccessor_iff
set_predicate_rule cq_natural_pair := oc_pair_sat_l

set_predicate Cq_table_d / cq_table_m (ω d X F) in M using I :=
  ⟪d ∈ ω ∧ ∃ P, cq_product(P, d, ω) ∧ cq_function(F, P, X)⟫

private set_predicate cq_entry_native_d / cq_entry_m (ω d F E p y) in M using I satisfies cq_entry_native_sat_l :=
  ⟪∃ i j, OrderedPairConvention.Interpretation.satisfies_code_iff(p, i, j) ∧ j ∈ ω ∧
    ((i ∈ d ∧ Formula.satisfies_orderedPairMem_iff(p, y, F)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(i, d) ∧ Formula.satisfies_orderedPairMem_iff(j, y, E)))⟫

private theorem cq_entry_sat_l (hE : Extensional M) {n} (ρ : Env M n) (ω d F E p y : Term n) :
    Formula.satisfies ρ (cq_entry_m (𝒞 := 𝒞) ω d F E p y) ↔
      ∃ i j, I.Codes (p.eval ρ) i j ∧ M.mem j (ω.eval ρ) ∧
      ((M.mem i (d.eval ρ) ∧ M.PairMember I (p.eval ρ) (y.eval ρ) (F.eval ρ)) ∨
        (i = d.eval ρ ∧ M.PairMember I j (y.eval ρ) (E.eval ρ))) := by
  simp only [cq_entry_m,Formula.satisfies_exists_iff,I.satisfies_code_iff,
    Formula.satisfies_conj_iff,Formula.satisfies_disj_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_extensionalEq_iff_eq hE,Formula.satisfies_orderedPairMem_iff I,
    Definitional.Term.eval_weaken]
  rfl

set_predicate_rule cq_entry := cq_entry_sat_l

/-- 追加一行后的值只来自旧表本身，或新加入的枚举行。 -/
set_predicate Cq_append_d / cq_append_m (ω d F E F') in M using I :=
  ⟪∀ p y, cq_pair_mem(p, y, F') ↔ cq_entry(ω, d, F, E, p, y)⟫

/-- 深度 d 是代码的后继时，选取该代码读出的旧表项。 -/
set_predicate Cq_pick_d / cq_pick_m (ω d F z) in M using I :=
  ⟪∀ k i j p, cq_succ(d, k) → i ∈ ω → j ∈ ω → cq_natural_pair(i, j, k) →
    cq_code(p, i, j) → cq_pair_mem(p, z, F)⟫

theorem cq_zero_l {ω X : M.Domain} (hω : M.IsOmega ω) :
    ∃ o, (∀ x, ¬ M.mem x o) ∧ Cq_table_d I ω o X o := by
  obtain_dep ⟨o,empty,ho⟩ := hω.1.1
  have product : M.IsCartesianProduct I o o ω := fun p =>
    ⟨fun hp => (empty p hp).elim,fun ⟨i,hi,_⟩ => (empty i hi).elim⟩
  have noPair {x y : M.Domain} : ¬ M.PairMember I x y o := fun ⟨p,_,hp⟩ => empty p hp
  exact_pack ⟨o,empty,ho,o,product,
    ⟨fun _ hp => (empty _ hp).elim,fun _ _ _ h => (noPair h).elim⟩,
    fun _ => ⟨fun h => (empty _ h).elim,fun h => (h.elim fun _ h => noPair h).elim⟩,
    fun _ h => (empty _ h).elim⟩

theorem cq_append_l (hZF : M.Models ZF) {ω d X Y F E : M.Domain}
    (hω : M.IsOmega ω) (old : Cq_table_d I ω d X F)
    (sub : M.MemberSubset X Y) (enum : M.IsSetFunctionFromTo I E ω Y) :
    ∃ d' F', M.SuccessorOf d' d ∧ Cq_table_d I ω d' Y F' ∧ Cq_append_d I ω d F E F' := by
  obtain_dep ⟨hd,P,prod,fn⟩ := old
  obtain_dep ⟨d',succ,hd'⟩ := hω.1.2 d hd
  obtain_dep ⟨P',prod'⟩ := ZF.exists_cartesianProduct hZF I d' ω
  let φ : BinarySchema 4 := { code := closedₛ cq_entry_m (𝒞 := 𝒞) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest }
  let ρ : Env M 4 := ⟨fun i => [ω,d,F,E].get i,fun _ => d⟩
  have read p y : φ.denote ρ p y ↔ ∃ i j, I.Codes p i j ∧ M.mem j ω ∧
      ((M.mem i d ∧ M.PairMember I p y F) ∨ (i = d ∧ M.PairMember I j y E)) :=
    readₛ cq_entry_sat_l I hZF.1 ..
  have total p (hp : M.mem p P') : ∃ y, φ.denote ρ p y := by
    obtain_dep ⟨i,hi,j,hj,pair⟩ := (prod' p).mp hp
    rcases (succ i).mp hi with hi | eq
    · obtain_dep ⟨y,_,edge⟩ := fn.2.2 p ((prod p).mpr ⟨i,hi,j,hj,pair⟩)
      exact ⟨y,(read p y).mpr ⟨i,j,pair,hj,Or.inl ⟨hi,edge⟩⟩⟩
    · obtain_dep ⟨y,_,edge⟩ := enum.2.2 j hj
      exact ⟨y,(read p y).mpr ⟨i,j,pair,hj,Or.inr ⟨hZF.1.eq_of_same_members i d eq,edge⟩⟩⟩
  have unique p (_ : M.mem p P') y z (hy : φ.denote ρ p y) (hz : φ.denote ρ p z) : y = z := by
    obtain_dep ⟨i,j,pair,_,hy⟩ := (read p y).mp hy
    obtain_dep ⟨i',j',pair',_,hz⟩ := (read p z).mp hz
    obtain ⟨rfl,rfl⟩ := I.injective pair' pair
    rcases hy with ⟨hi,py⟩ | ⟨rfl,jy⟩ <;> rcases hz with ⟨hi',pz⟩ | ⟨eq,jz⟩
    · exact fn.1.2 p y z py pz
    · exact (KP.mem_irrefl_d (ZF.modelsKP hZF) d (eq ▸ hi)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP hZF) _ hi').elim
    · exact enum.1.2 _ y z jy jz
  obtain_dep ⟨F',fn',graph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ total unique (by
    intro p y _ h
    obtain_dep ⟨i,j,_,_,hy|hy⟩ := (read p y).mp h
    · exact sub y (fn.output_mem_of_pairMember hy.2)
    · exact enum.output_mem_of_pairMember hy.2)
  refine ⟨d',F',succ,⟨hd',P',prod',fn'⟩,fun p y => ?_⟩
  rw [graph,read]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain_dep ⟨i,j,pair,hj,hy⟩ := h
  have hi := (succ i).mpr (hy.elim (fun h => Or.inl h.1) (fun h => Or.inr (h.1 ▸ fun _ => Iff.rfl)))
  exact (prod' p).mpr ⟨i,hi,j,hj,pair⟩

theorem cq_one_l (hZF : M.Models ZF) {ω X E : M.Domain} (hω : M.IsOmega ω)
    (enum : M.IsSetFunctionFromTo I E ω X) :
    ∃ o d F, (∀ x, ¬ M.mem x o) ∧ M.SuccessorOf d o ∧ Cq_table_d I ω d X F ∧
      Cq_append_d I ω o o E F := by
  obtain_dep ⟨o,empty,zero⟩ := cq_zero_l I (X := X) hω
  obtain_dep ⟨d,F,succ,table,law⟩ := cq_append_l I hZF hω zero (fun _ h => h) enum
  exact_pack ⟨o,d,F,empty,succ,table,law⟩

/-- 任意旧行的每个图项在追加后逐字保持。 -/
theorem Cq_append_d.old_l (hKP : M.Models KP) {ω d F E F' p i j y : M.Domain}
    (append : Cq_append_d I ω d F E F') (hi : M.mem i d) (hj : M.mem j ω)
    (pair : I.Codes p i j) :
    M.PairMember I p y F' ↔ M.PairMember I p y F := by
  refine ⟨fun h => ?_,fun h => (append p y).mpr ⟨i,j,pair,hj,Or.inl ⟨hi,h⟩⟩⟩
  obtain_dep ⟨i',j',pair',_,old|new⟩ := (append p y).mp h
  · exact old.2
  · have eq := (I.injective pair pair').1.trans new.1
    exact (KP.mem_irrefl_d hKP d (eq ▸ hi)).elim

/-- 新行的每个图项等于当轮实际枚举的同一列。 -/
theorem Cq_append_d.new_l (hKP : M.Models KP) {ω d F E F' p j y : M.Domain}
    (append : Cq_append_d I ω d F E F') (hj : M.mem j ω) (pair : I.Codes p d j) :
    M.PairMember I p y F' ↔ M.PairMember I j y E := by
  refine ⟨fun h => ?_,fun h => (append p y).mpr ⟨d,j,pair,hj,Or.inr ⟨rfl,h⟩⟩⟩
  obtain_dep ⟨i',j',pair',_,old|new⟩ := (append p y).mp h
  · exact (KP.mem_irrefl_d hKP d ((I.injective pair' pair).1 ▸ old.1)).elim
  · exact (I.injective pair' pair).2 ▸ new.2

/-- 队列的实际深度保证代码指向已出生的行；其余时刻使用给定的默认点。 -/
theorem cq_pick_l (hZF : M.Models ZF) {ω d X F z₀ : M.Domain}
    (hω : M.IsOmega ω) (table : Cq_table_d I ω d X F) (hz : M.mem z₀ X) :
    ∃ z, M.mem z X ∧ Cq_pick_d I ω d F z := by
  classical
  by_cases task : ∃ n i j, M.SuccessorOf d n ∧ M.mem i ω ∧ M.mem j ω ∧ Oc_pair_d I i j n
  · obtain_dep ⟨n,i,j,succ,hi,hj,code⟩ := task
    have oi := hω.members_areOrdinals (ZF.modelsKP hZF) i hi
    have od := hω.members_areOrdinals (ZF.modelsKP hZF) d table.1
    have hid := ordinal_down_l (ZF.modelsKP hZF) oi od
      (oc_pair_left_bound_l I hZF hω hi hj code) succ.predecessor_mem
    obtain_dep ⟨P,prod,fn⟩ := table.2
    obtain_dep ⟨p,pair⟩ := I.total i j
    obtain_dep ⟨z,hz,pz⟩ := fn.2.2 p ((prod p).mpr ⟨i,hid,j,hj,pair⟩)
    refine ⟨z,hz,fun n' i' j' p' succ' _ _ code' pair' => ?_⟩
    have hn' := hω.transitive (ZF.modelsKP hZF) d table.1 n' succ'.predecessor_mem
    have en := succ'.predecessor_eq hZF.1 (hω.members_areOrdinals (ZF.modelsKP hZF) n' hn') succ
    obtain ⟨rfl,rfl⟩ := oc_pair_injective_l I hZF (en ▸ code') code
    exact I.unique pair pair' ▸ pz
  · exact ⟨z₀,hz,fun n i j _ succ hi hj code _ => (task ⟨n,i,j,succ,hi,hj,code⟩).elim⟩

/-- 每对内部编号的服务深度仍属 ω，且严格大于其出生行编号。 -/
theorem cq_service_l (hZF : M.Models ZF) {ω i j : M.Domain} (hω : M.IsOmega ω)
    (hi : M.mem i ω) (hj : M.mem j ω) :
    ∃ n d, Oc_pair_d I i j n ∧ M.SuccessorOf d n ∧ M.mem d ω ∧ M.mem i d := by
  have hKP := ZF.modelsKP hZF
  have oi := hω.members_areOrdinals hKP i hi
  obtain_dep ⟨n,code⟩ := oc_pair_exists_l I hZF oi (hω.members_areOrdinals hKP j hj)
  obtain_dep ⟨d,succ,hd⟩ := hω.1.2 n (oc_pair_natural_l I hZF hω hi hj code)
  exact_pack ⟨n,d,code,succ,hd,ordinal_down_l hKP oi (hω.members_areOrdinals hKP d hd)
    (oc_pair_left_bound_l I hZF hω hi hj code) succ.predecessor_mem⟩

theorem Cq_pick_d.hit_l {ω d F z i j n p y : M.Domain}
    (pick : Cq_pick_d I ω d F z) (fn : M.IsSetFunction I F)
    (hi : M.mem i ω) (hj : M.mem j ω) (code : Oc_pair_d I i j n)
    (succ : M.SuccessorOf d n) (pair : I.Codes p i j) (value : M.PairMember I p y F) :
    z = y :=
  fn.2 p z y (pick n i j p succ hi hj code pair) value

end YesMetaZFC.SetTheory.Stationary

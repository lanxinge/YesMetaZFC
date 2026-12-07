import YesMetaZFC.SetTheory.Ideal.Dual
import YesMetaZFC.Model.Forcing.Truth.Definability
import YesMetaZFC.Model.Forcing.CCC.Basic
import YesMetaZFC.SetTheory.Collapse.RelationEvaluationExistence
import YesMetaZFC.SetTheory.InnerModel.Order.Relation

/-! # 理想商偏序、极大反链分割与泛型正规性

在正集载体 Q = {A ⊆ D : A ∉ J} 上构造商偏序 (Q, R, Q)，其中更强条件对应更小集合：
`Entry_d M p q R ↔ p ∈ Q ∧ q ∈ Q ∧ p ⊆ q`。在此偏序上定义 I-分割与唯一父元，
沿稠密集的内部序数枚举作二值有界递归，并证明商泛型在分割、判定及正规化上的性质。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 在正集载体 Q 上构造理想商偏序：强条件在左（p ⊆ q 即 p ≤ q）。 -/
theorem id_quotient_order_l (hKP : M.Models KP) (Q : M.Domain) : ∃ R,
    (∀ p q, Entry_d M p q R ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset p q) ∧
    Cond_order_d M Q R Q ∧ (∀ v, M.mem v R → ∃ p q, KPair_d M v p q) := by
  obtain_dep ⟨B,prod⟩ := KP.kprod_exists_l hKP Q Q
  let ψ : Delta0UnarySchema 1 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 2)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest) (Formula.subset (.bound 1) .newest)))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.atom ..))) }
  let ρ : Env M 1 := ⟨fun _ => Q,fun _ => Q⟩
  have read p : ψ.toUnarySchema.denote ρ p ↔
      ∃ a, M.mem a Q ∧ ∃ b, M.mem b Q ∧ KPair_d M p a b ∧ M.MemberSubset a b := by
    simp only [ψ,ρ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l hKP.1,Formula.satisfies_subset_iff]
    rfl
  obtain_dep ⟨R,sep⟩ := KP.separation_exists_d hKP ψ ρ B
  have hr p q : Entry_d M p q R ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset p q := by
    constructor
    · rintro ⟨r,pr,hr⟩
      obtain_dep ⟨a,ha,b,hb,ab,sub⟩ := (read r).mp ((sep r).mp hr).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pr ab
      exact ⟨ha,hb,sub⟩
    · rintro ⟨hp,hq,pq⟩
      obtain_dep ⟨r,pr⟩ := (kp_pair_l hKP).total p q
      exact ⟨r,pr,(sep r).mpr ⟨(prod r).mpr ⟨p,hp,q,hq,pr⟩,(read r).mpr ⟨p,hp,q,hq,pr,pq⟩⟩⟩
  refine ⟨R, hr, ⟨fun p hp => (hr p p).mpr ⟨hp, hp, fun _ h => h⟩,
    fun p q r hp _ hr' hpq hqr => (hr p r).mpr ⟨hp, hr', fun x hx =>
      ((hr q r).mp hqr).2.2 x (((hr p q).mp hpq).2.2 x hx)⟩,
    fun p _ hp => False.elim (KP.mem_irrefl_d hKP Q ((hr p Q).mp hp).2.1)⟩, fun r hr => by
      obtain_dep ⟨p,_,q,_,pq⟩ := (prod r).mp ((sep r).mp hr).1
      exact ⟨p,q,pq⟩⟩

theorem id_below_iff_l (hKP : M.Models KP) {Q R p q : M.Domain}
    (hR : ∀ p q, Entry_d M p q R ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset p q)
    (hp : M.mem p Q) : Below_d M Q R Q q p ↔ M.mem q Q ∧ M.MemberSubset q p := by
  constructor
  · rintro ⟨hq, _, hqp⟩
    exact ⟨hq, ((hR q p).mp hqp).2.2⟩
  · rintro ⟨hq, hqp⟩
    exact ⟨hq, fun he => KP.mem_irrefl_d hKP Q (he ▸ hq), (hR q p).mpr ⟨hq, hp, hqp⟩⟩

theorem id_cmp_iff_inter_pos_l (hZF : M.Models ZF) {D J Q R A B : M.Domain}
    (hId : Id_ideal_d D J) (hQ : Id_pos_carrier_d D J Q)
    (hR : ∀ p q, Entry_d M p q R ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset p q)
    (hA : M.mem A Q) (hB : M.mem B Q) :
    Cmp_d M Q R Q A B ↔ ∀ C, (∀ x, M.mem x C ↔ M.mem x A ∧ M.mem x B) → M.mem C Q := by
  have hKP := ZF.modelsKP hZF
  constructor
  · rintro ⟨C₀, hC₀A, hC₀B⟩ C hC
    obtain ⟨hC₀Q, hCA⟩ := (id_below_iff_l hKP hR hA).mp hC₀A
    have hCB := ((hR C₀ B).mp hC₀B).2.2
    refine (hQ C).mpr ⟨fun x hx => ((hQ A).mp hA).1 x ((hC x).mp hx).1, fun hCJ => ?_⟩
    exact ((hQ C₀).mp hC₀Q).2 (hId.1.2.2.1 C C₀ hCJ fun x hx => (hC x).mpr ⟨hCA x hx, hCB x hx⟩)
  · intro hall
    obtain_dep ⟨C, hC⟩ := KP.intersection_exists_d hKP A B
    have hCQ := hall C hC
    exact ⟨C, (id_below_iff_l hKP hR hA).mpr ⟨hCQ, fun x hx => ((hC x).mp hx).1⟩,
      (hR C B).mpr ⟨hCQ, hB, fun x hx => ((hC x).mp hx).2⟩⟩

theorem id_cmp_exists_inter_l (hZF : M.Models ZF) {D J Q R A B : M.Domain}
    (hId : Id_ideal_d D J) (hQ : Id_pos_carrier_d D J Q)
    (hR : ∀ p q, Entry_d M p q R ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset p q)
    (hA : M.mem A Q) (hB : M.mem B Q) :
    Cmp_d M Q R Q A B ↔ ∃ C, (∀ x, M.mem x C ↔ M.mem x A ∧ M.mem x B) ∧ M.mem C Q := by
  constructor
  · intro hcmp
    obtain_dep ⟨C, hC⟩ := KP.intersection_exists_d (ZF.modelsKP hZF) A B
    exact ⟨C, hC, (id_cmp_iff_inter_pos_l hZF hId hQ hR hA hB).mp hcmp C hC⟩
  · rintro ⟨C, hC, hCQ⟩
    exact ⟨C, (id_below_iff_l (ZF.modelsKP hZF) hR hA).mpr ⟨hCQ, fun x hx => ((hC x).mp hx).1⟩,
      (hR C B).mpr ⟨hCQ, hB, fun x hx => ((hC x).mp hx).2⟩⟩

/-- S 上的 I-分割：S 以下两两模 I 不相容的正集极大反链。 -/
set_predicate Id_part_d / id_part_m (D J S W) in M :=
  ⟪Id_pos_d(D, J, S) ∧ (∀ A ∈ W, Id_pos_d(D, J, A) ∧ A ⊆ S) ∧ (∀ A' ∈ W,  ∀ B ∈ W, (∃ C, Id_pos_d(D, J, C) ∧
    C ⊆ A' ∧ C ⊆ B) → Formula.satisfies_extensionalEq_iff_eq(A', B)) ∧ ∀ B', Id_pos_d(D, J, B') → B' ⊆ S →
    ∃ A'' C', A'' ∈ W ∧ Id_pos_d(D, J, C') ∧ C' ⊆ A'' ∧ C' ⊆ B'⟫

theorem Id_part_d.unique_parent_l {D J S W C A₁ A₂ : M.Domain}
    (hW : Id_part_d D J S W) (hC : Id_pos_d D J C)
    (hA₁ : M.mem A₁ W) (hA₂ : M.mem A₂ W)
    (hCA₁ : M.MemberSubset C A₁) (hCA₂ : M.MemberSubset C A₂) : A₁ = A₂ :=
  hW.2.2.1 A₁ hA₁ A₂ hA₂ ⟨C, hC, hCA₁, hCA₂⟩

section PureZF

theorem id_generic_meets_part_l (hZF : M.Models ZF) {D J Q R S W : M.Domain}
    {U : M.Domain → Prop} (hQ : Id_pos_carrier_d D J Q)
    (hR : ∀ p q, Entry_d M p q R ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset p q)
    (hU : Generic_d M Q R Q U) (hUS : U S) (hW : Id_part_d D J S W) :
    ∃ A, M.mem A W ∧ U A ∧ ∀ B, M.mem B W → U B → B = A := by
  have hKP := ZF.modelsKP hZF
  let φ : UnarySchema 1 := { code := closedₛ .existsE (.conj (.mem .newest (.bound 2))
    (Formula.subset (.bound 1) .newest)) }
  obtain_dep ⟨EW, hEW⟩ := ZF.separation_exists_d hZF φ
    ((⟨Fin.elim0, fun _ => W⟩ : Env M 0).push W) Q
  have specEW q : M.mem q EW ↔ M.mem q Q ∧ ∃ A, M.mem A W ∧ M.MemberSubset q A := by
    refine (hEW q).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_subset_iff, Definitional.Term.eval_newest,
      Term.eval_bound_one_push, Term.eval_bound_two_push]
    rfl
  have hSQ := (hU.proper S hUS).1
  have hdense : Dense_d M Q R Q (fun q => M.mem q EW) S := by
    intro q hqS
    obtain_dep ⟨hqQ, hqsubS⟩ := (id_below_iff_l hKP hR hSQ).mp hqS
    obtain_dep ⟨A, C, hAW, hCpos, hCA, hCq⟩ := hW.2.2.2 q ((hQ q).mp hqQ) hqsubS
    have hCQ := (hQ C).mpr hCpos
    exact ⟨C, (id_below_iff_l hKP hR hqQ).mpr ⟨hCQ, hCq⟩, (specEW C).mpr ⟨hCQ, A, hAW, hCA⟩⟩
  obtain_dep ⟨q, hqU, hqEW⟩ := hU.meets S hUS EW hdense
  obtain_dep ⟨hqQ, A, hAW, hqA⟩ := (specEW q).mp hqEW
  have hAQ := (hQ A).mpr (hW.2.1 A hAW).1
  have hUA := hU.upward q A hqU hAQ ((hR q A).mpr ⟨hqQ, hAQ, hqA⟩)
  refine ⟨A, hAW, hUA, fun B hBW hUB => ?_⟩
  obtain_dep ⟨r, hrU, hrA, hrB⟩ := hU.directed A B hUA hUB
  have hrQ := (hU.proper r hrU).1
  exact hW.unique_parent_l ((hQ r).mp hrQ) hBW hAW ((hR r B).mp hrB).2.2 ((hR r A).mp hrA).2.2

theorem id_generic_decides_l (hKP : M.Models KP) {D J Q R A B : M.Domain}
    {U : M.Domain → Prop} (hId : Id_ideal_d D J) (hQ : Id_pos_carrier_d D J Q)
    (hR : ∀ p q, Entry_d M p q R ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset p q)
    (hU : Generic_d M Q R Q U) (hAD : M.MemberSubset A D)
    (hB : ∀ x, M.mem x B ↔ M.mem x D ∧ ¬ M.mem x A) :
    U A ↔ ¬ U B := by
  classical
  constructor
  · intro hUA hUB
    obtain_dep ⟨r, hrU, hrA, hrB⟩ := hU.directed A B hUA hUB
    have hrQ := (hU.proper r hrU).1
    have hre : ∀ x, ¬ M.mem x r := fun x hx =>
      ((hB x).mp (((hR r B).mp hrB).2.2 x hx)).2 (((hR r A).mp hrA).2.2 x hx)
    obtain_dep ⟨e, he, heJ⟩ := hId.1.2.1
    exact ((hQ r).mp hrQ).2 (hId.1.2.2.1 e r heJ fun x hx => False.elim (hre x hx))
  · intro hnUB
    obtain ⟨p₀, hp₀⟩ := hU.inhabited
    have hp₀Q := (hU.proper p₀ hp₀).1
    let φ : Delta0UnarySchema 2 := {
      code := closedₛ .disj (Formula.subset .newest (.bound 2)) (Formula.subset .newest (.bound 1))
      delta0 := deltaₛ .disj (.atom ..) (.atom ..) }
    obtain_dep ⟨EA, hEA⟩ := KP.separation_exists_d hKP φ
      (((⟨Fin.elim0, fun _ => A⟩ : Env M 0).push A).push B) Q
    have specEA C : M.mem C EA ↔ M.mem C Q ∧ (M.MemberSubset C A ∨ M.MemberSubset C B) := by
      refine (hEA C).trans (and_congr_right fun _ => ?_)
      simp only [schema_read, φ, Formula.satisfies_disj_iff, Formula.satisfies_subset_iff,
        Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_two_push]
      rfl
    have hdense : Dense_d M Q R Q (fun C => M.mem C EA) p₀ := by
      intro q hqp₀
      obtain_dep ⟨hqQ, _⟩ := (id_below_iff_l hKP hR hp₀Q).mp hqp₀
      obtain_dep ⟨qA, hqA⟩ := KP.intersection_exists_d hKP q A
      have hqAD : M.MemberSubset qA D := fun x hx => hAD x ((hqA x).mp hx).2
      by_cases hApos : M.mem qA J
      · obtain_dep ⟨qB, hqB⟩ := KP.difference_exists_d hKP A q
        have hqBD : M.MemberSubset qB D := fun x hx => ((hQ q).mp hqQ).1 x ((hqB x).mp hx).1
        have hnB : ¬ M.mem qB J := by
          intro hqBJ
          obtain_dep ⟨U₀, hU₀, hU₀m⟩ := hId.1.2.2.2 qA qB hApos hqBJ
          apply ((hQ q).mp hqQ).2
          exact hId.1.2.2.1 U₀ q hU₀ fun x hx => by
            by_cases hxA : M.mem x A
            · exact (hU₀m x).mpr (Or.inl ((hqA x).mpr ⟨hx, hxA⟩))
            · exact (hU₀m x).mpr (Or.inr ((hqB x).mpr ⟨hx, hxA⟩))
        have hqBQ := (hQ qB).mpr ⟨hqBD, hnB⟩
        exact ⟨qB, (id_below_iff_l hKP hR hqQ).mpr ⟨hqBQ, fun x hx => ((hqB x).mp hx).1⟩,
          (specEA qB).mpr ⟨hqBQ, Or.inr fun x hx =>
            (hB x).mpr ⟨hqBD x hx, ((hqB x).mp hx).2⟩⟩⟩
      · have hqAQ := (hQ qA).mpr ⟨hqAD, hApos⟩
        exact ⟨qA, (id_below_iff_l hKP hR hqQ).mpr ⟨hqAQ, fun x hx => ((hqA x).mp hx).1⟩,
          (specEA qA).mpr ⟨hqAQ, Or.inl fun x hx => ((hqA x).mp hx).2⟩⟩
    obtain_dep ⟨C, hCU, hCEA⟩ := hU.meets p₀ hp₀ EA hdense
    obtain ⟨hCQ, hCA | hCB⟩ := (specEA C).mp hCEA
    · have hAQ : M.mem A Q := (hQ A).mpr ⟨hAD, fun hAJ =>
        ((hQ C).mp hCQ).2 (hId.1.2.2.1 A C hAJ hCA)⟩
      exact hU.upward C A hCU hAQ ((hR C A).mpr ⟨hCQ, hAQ, hCA⟩)
    · have hBD : M.MemberSubset B D := fun x hx => ((hB x).mp hx).1
      have hBQ : M.mem B Q := (hQ B).mpr ⟨hBD, fun hBJ =>
        ((hQ C).mp hCQ).2 (hId.1.2.2.1 B C hBJ hCB)⟩
      exact False.elim (hnUB (hU.upward C B hCU hBQ ((hR C B).mpr ⟨hCQ, hBQ, hCB⟩)))

/-- 稠密性只在 A 以下使用，正规化在 KP 中完成。 -/
theorem id_generic_normal_kp_l (kp : M.Models KP) {κ J Q R A r : M.Domain}
    {U : M.Domain → Prop} (hNorm : Id_normal_d κ J)
    (hQ : Id_pos_carrier_d κ J Q)
    (hR : ∀ p q, Entry_d M p q R ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset p q)
    (hU : Generic_d M Q R Q U) (hUA : U A)
    (hr : Fn0_d A κ r) (hreg : ∀ a b, M.mem a A → Rd_entry_d a b r → M.mem b a) :
    ∃ b B, M.mem b κ ∧ U B ∧ M.MemberSubset B A ∧ ∀ a, M.mem a B → Rd_entry_d a b r := by
  have aq := (hU.proper A hUA).1
  let ρ : Env M 2 := ⟨fun i => [κ,r].get i,fun _ => A⟩
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.forallMem (.bound 1)
      (rd_entry0_m .newest (.bound 1) (.bound 4)))
    delta0 := deltaₛ .existsMem _ (.forallMem _ (rd_entry0_delta_l ..)) }
  have sat B : φ.toUnarySchema.denote ρ B ↔ ∃ b, M.mem b κ ∧ ∀ a, M.mem a B → Rd_entry_d a b r := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_forallMem_iff,
      rd_entry0_sat_l kp.1,Definitional.Term.eval_newest]
    rfl
  obtain_dep ⟨E,sep⟩ := KP.separation_exists_d kp φ ρ Q
  have dense : Dense_d M Q R Q (fun p => M.mem p E) A := by
    intro q hq
    obtain_dep ⟨qq,qa⟩ := (id_below_iff_l kp hR aq).mp hq
    let ψ : Delta0BinarySchema 1 := {
      code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)
      delta0 := deltaₛ rd_entry0_delta_l .. }
    let σ : Env M 1 := ⟨fun _ => r,fun _ => r⟩
    have read a b : (S1_binary.of_delta0 ψ).schema.denote σ a b ↔ Rd_entry_d a b r :=
      (S1_binary.of_delta0_sat_l ..).trans (readₛ rd_entry0_sat_l kp.1 ..)
    have fn := fn0_function_l kp hr
    obtain_dep ⟨g,gf,edges⟩ := s1_function_l kp (.of_delta0 ψ) σ q κ
      (fun a ha => (hr.2.1 a (qa a ha)).imp fun b hb => (read a b).mpr hb.2)
      (fun a _ b c hb hc => fn.1.2 a b c ((read a b).mp hb) ((read a c).mp hc))
      (fun a _ b hb => (hr.bound_l ((read a b).mp hb)).2)
    obtain_dep ⟨b,B,bκ,Bpos,fiber⟩ := hNorm q g ((hQ q).mp qq) gf (fun a b aq ab =>
      hreg a b (qa a aq) ((read a b).mp ((edges a b).mp ab).2))
    have bq := (hQ B).mpr Bpos
    exact ⟨B,(id_below_iff_l kp hR qq).mpr ⟨bq,fun a aB => ((fiber a).mp aB).1⟩,
      (sep B).mpr ⟨bq,(sat B).mpr ⟨b,bκ,fun a aB => (read a b).mp ((edges a b).mp ((fiber a).mp aB).2).2⟩⟩⟩
  obtain_dep ⟨B,bu,bE⟩ := hU.meets A hUA E dense
  obtain_dep ⟨b,bκ,br⟩ := (sat B).mp ((sep B).mp bE).2
  exact_pack ⟨b,B,bκ,bu,fun a aB => (hr.bound_l (br a aB)).1,br⟩

theorem id_generic_normal_l (hZF : M.Models ZF) {κ J Q R A r : M.Domain}
    {U : M.Domain → Prop} (_hId : Id_ideal_d κ J) (hNorm : Id_normal_d κ J)
    (hQ : Id_pos_carrier_d κ J Q)
    (hR : ∀ p q, Entry_d M p q R ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset p q)
    (hU : Generic_d M Q R Q U) (hUA : U A)
    (hr : Fn0_d A κ r) (hreg : ∀ a b, M.mem a A → Rd_entry_d a b r → M.mem b a) :
    ∃ b B, M.mem b κ ∧ U B ∧ M.MemberSubset B A ∧ ∀ a, M.mem a B → Rd_entry_d a b r :=
  id_generic_normal_kp_l (ZF.modelsKP hZF) hNorm hQ hR hU hUA hr hreg

end PureZF

section

variable (hE : Extensional M)

private set_predicate Part_conflict_d / part_conflict_m (α Q f u G i a) in M using hE :=
  ⟪∃ j ∈ α, j ∈ i ∧ rd_entry0_sat_l(j,u,G) ∧
    ∃ b, rd_entry0_sat_l(j,b,f) ∧ ∃ C ∈ Q, C ⊆ a ∧ C ⊆ b⟫

private set_predicate Part_keep_d / part_keep_m (α Q f S u G i) in M using hE :=
  ⟪∃ a, rd_entry0_sat_l(i,a,f) ∧ a ⊆ S ∧ ¬ Part_conflict_d(α,Q,f,u,G,i,a)⟫

private set_predicate Part_mark_d / part_mark_m (α Q f S o u G i y) in M using hE :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(y,u) ∧ Part_keep_d(α,Q,f,S,u,G,i)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(y,o) ∧ ¬ Part_keep_d(α,Q,f,S,u,G,i))⟫

private set_predicate Part_selected_d / part_selected_m (α f G u a) in M using hE :=
  ⟪∃ i ∈ α, rd_entry0_sat_l(i,a,f) ∧ rd_entry0_sat_l(i,u,G)⟫

end

/-- 沿实际内部序数枚举扫描稠密集：在 S 下且与此前所取各项不相容时保留。
    递归图落在 α×{0,1} 的幂集中；分割由同一图在 E 上分离得到。 -/
theorem id_part_of_enum_l (kp : M.Models KP) (sep : Sep_schema_d M)
    (power : ∀ A, ∃ P, M.IsPowerSetOf P A) {D J Q S E α f : M.Domain}
    (oa : M.IsOrdinal α)
    (ff : M.IsSetFunctionFromTo (kp_pair_l kp) f α E)
    (onto : M.IsSetSurjectiveOnto (kp_pair_l kp) f α E)
    (hQ : Id_pos_carrier_d D J Q) (hS : M.mem S Q)
    (sub : M.MemberSubset E Q)
    (dense : ∀ B, M.mem B Q → M.MemberSubset B S → ∃ a, M.mem a E ∧ M.MemberSubset a B) :
    ∃ W, M.MemberSubset W E ∧ Id_part_d D J S W := by
  classical
  let I := kp_pair_l kp
  let μ : Delta0BinarySchema 0 := {
    code := .mem 1 0
    delta0 := by apply Formula.IsDelta0.mem }
  obtain_dep ⟨R, hR⟩ := rw_rel_exists_l kp μ ⟨Fin.elim0,fun _ => α⟩ α
  have rel i j : Rd_entry_d i j R ↔ M.mem i α ∧ M.mem j α ∧ M.mem i j := by
    refine hR.entry_l kp |>.trans (and_congr_right fun _ => and_congr_right fun _ => ?_)
    simp only [μ,schema_eval,Formula.satisfies_mem_iff]
    rfl
  have wf : Wf_rel_d α R := by
    intro A _ h
    obtain_dep ⟨i,hi,least⟩ := KP.mem_minimal_exists_d kp h
    exact ⟨i,hi,fun j hj e => least j hj ((rel j i).mp e).2.2⟩
  obtain_dep ⟨o,ho⟩ := KP.exists_empty kp
  obtain_dep ⟨u,su⟩ := KP.exists_singleton kp o
  obtain_dep ⟨B,hB⟩ := KP.exists_pair kp o u
  have ne : o ≠ u := fun h => ho o (h.symm ▸ (su o).mpr rfl)
  obtain_dep ⟨P,hP⟩ := KP.kprod_exists_l kp α B
  obtain_dep ⟨K,hK⟩ := power P
  let ρ : Env M 6 := ⟨fun n => [α,Q,f,S,o,u].get n,fun _ => o⟩
  let ψ : BinarySchema 7 := {
    code := closedₛ part_mark_m (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 2) (.bound 1) .newest }
  have read G i y : ψ.denote (ρ.push G) i y ↔
      (y = u ∧ Part_keep_d α Q f S u G i) ∨ (y = o ∧ ¬ Part_keep_d α Q f S u G i) :=
    readₛ part_mark_sat_l kp.1 (((ρ.push G).push i).push y) ..
  have total i G (_ : M.mem i α) (_ : M.IsSetFunction I G)
      (_ : ∀ j, M.mem j α → Rd_entry_d j i R → ∃ y, M.mem y B ∧ M.PairMember I j y G) :
      ∃ y, M.mem y B ∧ ψ.denote (ρ.push G) i y := by
    by_cases h : Part_keep_d α Q f S u G i
    · exact ⟨u,(hB u).mpr (.inr rfl),(read G i u).mpr (.inl ⟨rfl,h⟩)⟩
    · exact ⟨o,(hB o).mpr (.inl rfl),(read G i o).mpr (.inr ⟨rfl,h⟩)⟩
  have unique i G H y z (hi : M.mem i α) (_ : M.IsSetFunction I G) (_ : M.IsSetFunction I H)
      (same : ∀ j t, M.mem j α → Rd_entry_d j i R → (M.PairMember I j t G ↔ M.PairMember I j t H))
      (hy : ψ.denote (ρ.push G) i y) (hz : ψ.denote (ρ.push H) i z) : y = z := by
    have move a : Part_conflict_d α Q f u G i a ↔ Part_conflict_d α Q f u H i a := by
      exact exists_congr (fun j => and_congr_right (fun hj => and_congr_right (fun ji =>
        and_congr_left (fun _ => same j u hj ((rel j i).mpr ⟨hj,hi,ji⟩)))))
    have keep : Part_keep_d α Q f S u G i ↔ Part_keep_d α Q f S u H i :=
      exists_congr (fun a => and_congr_right (fun _ => and_congr_right (fun _ => not_congr (move a))))
    rcases (read G i y).mp hy with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> rcases (read H i z).mp hz with ⟨rfl,g⟩ | ⟨rfl,g⟩
    · rfl
    · exact (g (keep.mp h)).elim
    · exact (h (keep.mpr g)).elim
    · rfl
  obtain_dep ⟨G,g,step⟩ := wf_bounded_recursion_sep_l I total unique kp sep hP hK wf
  have mark i (hi : M.mem i α) : Rd_entry_d i u G ↔ Part_keep_d α Q f S u G i := by
    refine ⟨fun e => ?_,fun h => ?_⟩
    · exact ((read G i u).mp (step i u e)).elim And.right (fun he => (ne he.1.symm).elim)
    · obtain_dep ⟨y,_,e⟩ := g.2.2 i hi
      rcases (read G i y).mp (step i y e) with ⟨rfl,_⟩ | ⟨_,hn⟩
      · exact e
      · exact (hn h).elim
  have keep {i a} (ia : Rd_entry_d i a f) :
      Part_keep_d α Q f S u G i ↔ M.MemberSubset a S ∧ ¬ Part_conflict_d α Q f u G i a := by
    refine ⟨?_,fun h => ⟨a,ia,h.1,h.2⟩⟩
    rintro ⟨b,ib,h⟩
    exact (ff.1.2 i b a ib ia) ▸ h
  let η : Env M 4 := ⟨fun n => [α,f,G,u].get n,fun _ => o⟩
  let χ : UnarySchema 4 := { code := closedₛ part_selected_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest }
  obtain_dep ⟨W,hW⟩ := sep χ η E
  have sel a : M.mem a W ↔ M.mem a E ∧ ∃ i, M.mem i α ∧ Rd_entry_d i a f ∧ Rd_entry_d i u G :=
    (hW a).trans (and_congr_right (fun _ => readₛ part_selected_sat_l kp.1 (η.push a) ..))
  have low : M.MemberSubset W E := fun a ha => ((sel a).mp ha).1
  have neq {i j a b c} (hi : M.mem i α) (ji : M.mem j i) (jb : Rd_entry_d j b f)
      (ja : Rd_entry_d j u G) (ia : Rd_entry_d i a f) (ig : Rd_entry_d i u G)
      (cq : M.mem c Q) (ca : M.MemberSubset c a) (cb : M.MemberSubset c b) : False :=
    ((keep ia).mp ((mark i hi).mp ig)).2
      ⟨j,oa.transitive i hi j ji,ji,ja,b,jb,c,cq,ca,cb⟩
  refine_pack ⟨W,low,(hQ S).mp hS,?_,?_,?_⟩
  · intro a ha
    obtain_dep ⟨_,i,hi,ia,ig⟩ := (sel a).mp ha
    exact ⟨(hQ a).mp (sub a (low a ha)),((keep ia).mp ((mark i hi).mp ig)).1⟩
  · rintro a ha b hb ⟨c,cp,ca,cb⟩
    obtain_dep ⟨_,i,hi,ia,ig⟩ := (sel a).mp ha
    obtain_dep ⟨_,j,hj,jb,jg⟩ := (sel b).mp hb
    have cq := (hQ c).mpr cp
    rcases oa.wellOrder.linear.compare i hi j hj with e | ij | ji
    · exact ff.1.2 i a b ia ((kp.1.eq_of_same_members _ _ e).symm ▸ jb)
    · exact (neq hj ij ia ig jb jg cq cb ca).elim
    · exact (neq hi ji jb jg ia ig cq ca cb).elim
  · intro b bp bs
    obtain_dep ⟨a,ha,ab⟩ := dense b ((hQ b).mpr bp) bs
    obtain_dep ⟨i,hi,ia⟩ := onto a ha
    have as : M.MemberSubset a S := fun x hx => bs x (ab x hx)
    by_cases h : Part_conflict_d α Q f u G i a
    · obtain_dep ⟨j,hj,_,jg,d,jd,c,cq,ca,cd⟩ := h
      exact_pack ⟨d,c,(sel d).mpr ⟨ff.output_mem_of_pairMember jd,j,hj,jd,jg⟩,
        (hQ c).mp cq,cd,fun x hx => ab x (ca x hx)⟩
    · exact_pack ⟨a,a,(sel a).mpr ⟨ha,i,hi,ia,(mark i hi).mpr ((keep ia).mpr ⟨as,h⟩)⟩,
        (hQ a).mp (sub a ha),fun _ h => h,ab⟩

end YesMetaZFC.SetTheory.Ideal

import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Construction
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 内部递归证书中的有界函数图与限制 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate Fn0_d / fn0_m (A B F) in M :=
  ⟪(∀ p ∈ F, ∃ a ∈ A, ∃ b ∈ B, kpair0_sat_l(p, a, b)) ∧ (∀ a ∈ A, ∃ b ∈ B, rd_entry0_sat_l(a, b, F)) ∧ (∀ a
    ∈ A, ∀ b ∈ B, ∀ c ∈ B, rd_entry0_sat_l(a, b, F) → rd_entry0_sat_l(a, c, F) →
    Formula.satisfies_extensionalEq_iff_eq(b, c))⟫

theorem fn0_delta_l {n} (A B F : Term n) : (fn0_m A B F).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (.conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))
      (.forallMem _ (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.atom _ _ _)))))))

noncomputable def kp_pair_l (hKP : M.Models KP) : kpair_convention_l.Interpretation M :=
  kpair_interpretation_l M hKP.1 (KP.exists_pair hKP)

theorem Fn0_d.bound_l {A B F a b : M.Domain} (h : Fn0_d A B F) (ha : Rd_entry_d a b F) :
    M.mem a A ∧ M.mem b B := by
  obtain_dep ⟨p, hp, hpf⟩ := ha
  obtain_dep ⟨x, hx, y, hy, hxy⟩ := h.1 p hpf
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp hxy
  exact ⟨hx, hy⟩

theorem fn0_function_l (hKP : M.Models KP) {A B F : M.Domain} (h : Fn0_d A B F) :
    M.IsSetFunctionFromTo (kp_pair_l hKP) F A B := by
  refine ⟨⟨?_, ?_⟩, ?_, h.2.1⟩
  · intro p hp
    obtain_dep ⟨a, _, b, _, hab⟩ := h.1 p hp
    exact ⟨a, b, hab⟩
  · intro a b c hb hc
    exact h.2.2 a (h.bound_l hb).1 b (h.bound_l hb).2 c (h.bound_l hc).2 hb hc
  · exact fun a => ⟨fun ha => (h.2.1 a ha).elim fun b hb => ⟨b, hb.2⟩,
      fun ⟨b, hb⟩ => (h.bound_l hb).1⟩

theorem fn0_of_function_l (hKP : M.Models KP) {A B F : M.Domain}
    (h : M.IsSetFunctionFromTo (kp_pair_l hKP) F A B) : Fn0_d A B F := by
  refine ⟨?_, h.2.2, fun a _ b _ c _ => h.1.2 a b c⟩
  intro p hp
  obtain_dep ⟨a, b, hab⟩ := h.1.1 p hp
  have he : M.PairMember (kp_pair_l hKP) a b F := ⟨p, hab, hp⟩
  exact ⟨a, h.input_mem_of_pairMember he, b, h.output_mem_of_pairMember he, hab⟩

theorem Fn0_d.domain_eq_l (hE : Extensional M) {A B C D F : M.Domain}
    (h : Fn0_d A B F) (k : Fn0_d C D F) : A = C :=
  hE.eq_of_same_members A C fun a =>
    ⟨fun ha => (h.2.1 a ha).elim fun _ hb => (k.bound_l hb.2).1,
      fun ha => (k.2.1 a ha).elim fun _ hb => (h.bound_l hb.2).1⟩

theorem Fn0_d.mono_target_l {A B C F : M.Domain}
    (h : Fn0_d A B F) (hBC : M.MemberSubset B C) : Fn0_d A C F := by
  exact ⟨fun p hp => (h.1 p hp).elim fun a ha => ha.2.elim fun b hb => ⟨a, ha.1, b, hBC b hb.1, hb.2⟩,
    fun a ha => (h.2.1 a ha).imp fun b hb => ⟨hBC b hb.1, hb.2⟩,
    fun a ha b _ c _ hab hac => h.2.2 a ha b (h.bound_l hab).2 c (h.bound_l hac).2 hab hac⟩

theorem Fn0_d.retarget_l {A B C F : M.Domain} (h : Fn0_d A B F)
    (hc : ∀ a b, Rd_entry_d a b F → M.mem b C) : Fn0_d A C F :=
  ⟨fun p hp => (h.1 p hp).elim fun a ha => ha.2.elim fun b hb =>
      ⟨a, ha.1, b, hc a b ⟨p, hb.2, hp⟩, hb.2⟩,
    fun a ha => (h.2.1 a ha).imp fun b hb => ⟨hc a b hb.2, hb.2⟩,
    fun a ha b _ c _ hab hac => h.2.2 a ha b (h.bound_l hab).2 c (h.bound_l hac).2 hab hac⟩

set_predicate Res0_d / res0_m (R F A B) in M :=
  ⟪R ⊆ F ∧ (∀ p ∈ R, ∃ a ∈ A, ∃ b ∈ B, kpair0_sat_l(p, a, b)) ∧ (∀ a ∈ A, ∀ b ∈ B, rd_entry0_sat_l(a, b, R)
    ↔ rd_entry0_sat_l(a, b, F))⟫

theorem res0_delta_l {n} (R F A B : Term n) : (res0_m R F A B).IsDelta0 :=
  .conj (.atom _ _ _) (.conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))

theorem res0_restriction_l (hKP : M.Models KP) {R F X Y A : M.Domain}
    (hF : Fn0_d X Y F) (h : Res0_d R F A Y) : M.IsRestrictionOf (kp_pair_l hKP) R F A := by
  refine ⟨fun p hp => (h.2.1 p hp).elim fun a ha => ha.2.elim fun b hb => ⟨a, b, hb.2⟩, fun a b => ?_⟩
  constructor
  · rintro ⟨p, hp, hpr⟩
    obtain_dep ⟨x, hx, y, _, hxy⟩ := h.2.1 p hpr
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp hxy
    exact ⟨hx, p, hp, h.1 p hpr⟩
  · rintro ⟨ha, hab⟩
    exact (h.2.2 a ha b (hF.bound_l hab).2).mpr hab

theorem res0_exists_l (hKP : M.Models KP) (F A Y : M.Domain) :
    ∃ R, Res0_d R F A Y := by
  let ρ : Env M 2 := (⟨fun _ => A, fun _ => A⟩ : Env M 1).push Y
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 2) (Formula.existsMem (.bound 2) (kpair0_m (.bound 2) (.bound 1) .newest))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (kpair0_delta_l ..)) }
  have hφ p : φ.toUnarySchema.denote ρ p ↔ ∃ a, M.mem a A ∧ ∃ b, M.mem b Y ∧ KPair_d M p a b := by
    simp only [schema_eval, φ, Formula.satisfies_existsMem_iff, kpair0_sat_l hKP.1]
    rfl
  obtain_dep ⟨R, hR⟩ := KP.separation_exists_d hKP φ ρ F
  have hr p : M.mem p R ↔ M.mem p F ∧ ∃ a, M.mem a A ∧ ∃ b, M.mem b Y ∧ KPair_d M p a b :=
    (hR p).trans (and_congr_right fun _ => hφ p)
  refine ⟨R, fun p hp => ((hr p).mp hp).1, fun p hp => ((hr p).mp hp).2, fun a ha b hb => ?_⟩
  exact ⟨fun ⟨p, hp, hpr⟩ => ⟨p, hp, ((hr p).mp hpr).1⟩,
    fun ⟨p, hp, hpf⟩ => ⟨p, hp, (hr p).mpr ⟨hpf, a, ha, b, hb, hp⟩⟩⟩

theorem res0_of_restriction_l (hKP : M.Models KP) {R F X Y A : M.Domain}
    (hF : Fn0_d X Y F) (h : M.IsRestrictionOf (kp_pair_l hKP) R F A) : Res0_d R F A Y := by
  have row p (hp : M.mem p R) : ∃ a, M.mem a A ∧ ∃ b, M.mem b Y ∧ KPair_d M p a b := by
    obtain_dep ⟨a, b, hab⟩ := h.1 p hp
    have hh := (h.2 a b).mp ⟨p, hab, hp⟩
    exact ⟨a, hh.1, b, (hF.bound_l hh.2).2, hab⟩
  refine ⟨fun p hp => ?_, row, fun a ha b _ => (h.2 a b).trans ⟨And.right, fun h => ⟨ha, h⟩⟩⟩
  obtain_dep ⟨a, _, b, _, hab⟩ := row p hp
  obtain_dep ⟨q, hq, hqf⟩ := ((h.2 a b).mp ⟨p, hab, hp⟩).2
  exact (kpair_unique_l M hKP.1 hq hab) ▸ hqf

end YesMetaZFC.SetTheory.InnerModel

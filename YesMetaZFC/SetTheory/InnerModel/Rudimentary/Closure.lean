import YesMetaZFC.SetTheory.InnerModel.Recursion.Existence
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Step
import YesMetaZFC.SetTheory.KP.Natural
import YesMetaZFC.SetTheory.Definitional.Project.ClosedEnv
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_Iteration
/-! # 有限基的内部迭代

递归式 X(a)=s(U∪⋃{X(b):b∈a}) 对所有内部集合有唯一解。
在内部自然数上，这是从 s(U) 开始的一步扩张迭代；ω 处给出闭包。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def rd_iter_op_s : S1_binary 1 where
  matrix := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] Formula.existsMem .newest (Formula.existsMem (.bound 1) (Formula.existsMem (.bound 2)
      (.conj (rd_graph_m .range (.bound 5) (.bound 5) (.bound 5) (.bound 2))
        (.conj (rd_graph_m .union (.bound 2) (.bound 2) (.bound 2) (.bound 1))
          (.conj (join0_m .newest (.bound 6) (.bound 1)) (rd_step_m .newest (.bound 4)))))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_graph_delta_l ..)
      (.conj (rd_graph_delta_l ..) (.conj (join0_delta_l ..) (rd_step_delta_l ..)))))) }

noncomputable def rd_seed_env_l (U : M.Domain) : Env M 1 := ⟨fun _ => U, fun _ => U⟩

theorem rd_iter_op_sat_l (hKP : M.Models KP) (U F Y : M.Domain) :
    rd_iter_op_s.schema.denote (rd_seed_env_l U) F Y ↔ ∃ R V H,
      Rd_fun_d .range F F F R ∧ Rd_fun_d .union R R R V ∧ M.IsUnionOfTwo H U V ∧ Rd_step_d H Y := by
  rw [S1_binary.sat_l]
  simp only [schema_read, rd_iter_op_s, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    rd_graph_sat_l hKP, join0_sat_l, rd_step_sat_l hKP]
  change (∃ T R, M.mem R T ∧ ∃ V, M.mem V T ∧ ∃ H, M.mem H T ∧ _) ↔ _
  constructor
  · rintro ⟨_, R, _, V, _, H, _, hr, hv, hh, hy⟩
    exact_pack ⟨R, V, H, hr, hv, hh, hy⟩
  · rintro ⟨R, V, H, hr, hv, hh, hy⟩
    obtain_dep ⟨P, hp⟩ := KP.exists_pair hKP R V
    obtain_dep ⟨T, ht⟩ := KP.exists_insert hKP P H
    exact_pack ⟨T, R, (ht R).mpr (Or.inl ((hp R).mpr (Or.inl rfl))),
      V, (ht V).mpr (Or.inl ((hp V).mpr (Or.inr rfl))), H, (ht H).mpr (Or.inr rfl), hr, hv, hh, hy⟩

theorem rd_iter_op_total_l (hKP : M.Models KP) (U F : M.Domain) :
    ∃ Y, rd_iter_op_s.schema.denote (rd_seed_env_l U) F Y := by
  obtain_dep ⟨R, hr⟩ := rd_fun_exists_l hKP .range F F F
  obtain_dep ⟨V, hv⟩ := rd_fun_exists_l hKP .union R R R
  obtain_dep ⟨H, hh⟩ := KP.exists_unionOfTwo hKP U V
  obtain_dep ⟨Y, hy⟩ := rd_step_exists_l hKP H
  exact ⟨Y, (rd_iter_op_sat_l hKP U F Y).mpr ⟨R, V, H, hr, hv, hh, hy⟩⟩

theorem rd_iter_op_unique_l (hKP : M.Models KP) (U F Y Z : M.Domain)
    (hy : rd_iter_op_s.schema.denote (rd_seed_env_l U) F Y)
    (hz : rd_iter_op_s.schema.denote (rd_seed_env_l U) F Z) : Y = Z := by
  obtain_dep ⟨R, V, H, hr, hv, hh, hy⟩ := (rd_iter_op_sat_l hKP U F Y).mp hy
  obtain_dep ⟨R', V', H', hr', hv', hh', hz⟩ := (rd_iter_op_sat_l hKP U F Z).mp hz
  have er := rd_fun_unique_l hKP.1 hr hr'; subst R'
  have ev := rd_fun_unique_l hKP.1 hv hv'; subst V'
  have eh := hKP.1.eq_of_same_members H H' (fun t => (hh t).trans (hh' t).symm); subst H'
  exact rd_step_unique_l hKP.1 hy hz

noncomputable def Rd_iter_d (U a Y : M.Domain) : Prop := Rc_value_d rd_iter_op_s (rd_seed_env_l U) a Y

set_predicate Rd_iter_syntax_d / rd_iter_m (U a Y) in M satisfies rd_iter_anchor_read_l :=
  ⟪binary_pred_anchor_l[(rc_value_s rd_iter_op_s).schema] (constₛ(1,U), a, Y, U)⟫

theorem rd_iter_sat_l (hE : Extensional M) {n} (ρ : Env M n) (U a Y : Term n) :
    Formula.satisfies ρ (rd_iter_m U a Y) ↔ Rd_iter_d (U.eval ρ) (a.eval ρ) (Y.eval ρ) := by
  rw [rd_iter_m, binary_pred_sat_l]
  apply Iff.trans ?_ (rc_value_sat_l hE rd_iter_op_s (rd_seed_env_l (U.eval ρ)) (a.eval ρ) (Y.eval ρ))
  rfl

theorem rd_iter_exists_l (hM : M.Models KPi) (U a : M.Domain) : ∃ Y, Rd_iter_d U a Y :=
  rc_value_exists_l hM _ _ (rd_iter_op_total_l (KPi.models_iff_l.mp hM).1 U)
    (rd_iter_op_unique_l (KPi.models_iff_l.mp hM).1 U) a

theorem rd_iter_unique_l (hM : M.Models KPi) {U a Y Z : M.Domain}
    (hy : Rd_iter_d U a Y) (hz : Rd_iter_d U a Z) : Y = Z :=
  rc_value_unique_l hM _ _ (rd_iter_op_unique_l (KPi.models_iff_l.mp hM).1 U) hy hz

/-- 展开方程中的每个前值仍使用同一个实际 Σ₁ 递归关系。 -/
theorem rd_iter_equation_l (hM : M.Models KPi) {U a Y : M.Domain} (hy : Rd_iter_d U a Y) :
    ∃ H, Rd_step_d H Y ∧ ∀ t, M.mem t H ↔ M.mem t U ∨ ∃ b, M.mem b a ∧ ∃ V, Rd_iter_d U b V ∧ M.mem t V := by
  let hKP := (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨G, _, hop, hg⟩ := rc_value_equation_l hM rd_iter_op_s (rd_seed_env_l U)
    (rd_iter_op_unique_l hKP U) hy
  obtain_dep ⟨R, V, H, hr, hv, hh, hY⟩ := (rd_iter_op_sat_l hKP U G Y).mp hop
  refine ⟨H, hY, fun t => (hh t).trans (or_congr_right ?_)⟩
  rw [hv t]
  change (∃ v, M.mem v R ∧ M.mem t v) ↔ _
  constructor
  · rintro ⟨v, hvR, htv⟩
    obtain_dep ⟨b, hbg⟩ := (hr v).mp hvR
    exact ⟨b, ((hg b v).mp hbg).1, v, ((hg b v).mp hbg).2, htv⟩
  · rintro ⟨b, hb, v, hbv, htv⟩
    exact ⟨v, (hr v).mpr ⟨b, (hg b v).mpr ⟨hb, hbv⟩⟩, htv⟩

theorem rd_step_mono_l {U V X Y : M.Domain} (hu : M.MemberSubset U V)
    (hx : Rd_step_d U X) (hy : Rd_step_d V Y) : M.MemberSubset X Y := by
  intro t ht
  apply (hy t).mpr
  rcases (hx t).mp ht with ht | ⟨k, a, b, c, ha, hb, hc, h⟩
  · exact Or.inl (hu t ht)
  · exact Or.inr ⟨k, a, b, c, hu a ha, hu b hb, hu c hc, h⟩

theorem rd_iter_mono_l (hM : M.Models KPi) {U a b X Y : M.Domain} (hab : M.MemberSubset a b)
    (hx : Rd_iter_d U a X) (hy : Rd_iter_d U b Y) : M.MemberSubset X Y := by
  obtain_dep ⟨H, hH, hh⟩ := rd_iter_equation_l hM hx
  obtain_dep ⟨K, hK, hk⟩ := rd_iter_equation_l hM hy
  exact rd_step_mono_l (fun t ht => (hk t).mpr (((hh t).mp ht).imp_right
    (fun ⟨c, hc, V, hv, ht⟩ => ⟨c, hab c hc, V, hv, ht⟩))) hH hK

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Iteration

section _merged_1_Closure
/-! # 模型内部的最小 rudimentary 闭包 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def Rd_closed_d (D : M.Domain) : Prop := ∀ k a b c, M.mem a D → M.mem b D → M.mem c D →
  ∀ t, Rd_fun_d k a b c t → M.mem t D

set_predicate Rd_closed_step_d / rd_closed_m (C) in M satisfies rd_closed_read_l :=
  ⟪rd_step_sat_l(C, C)⟫

theorem rd_closed_sat_l (hKP : M.Models KP) {n} (ρ : Env M n) (C : Term n) :
    Formula.satisfies ρ (rd_closed_m C) ↔ Rd_closed_d (C.eval ρ) := by
  rw [rd_closed_read_l hKP, Rd_closed_step_d]
  exact ⟨fun h k a b c ha hb hc t ht => (h t).mpr (Or.inr ⟨k, a, b, c, ha, hb, hc, ht⟩),
    fun h t => ⟨Or.inl, fun ht => ht.elim id (fun ⟨k, a, b, c, ha, hb, hc, ht⟩ => h k a b c ha hb hc t ht)⟩⟩

theorem rd_iter_le_l (hM : M.Models KPi) {U D a Y : M.Domain}
    (hd : Rd_closed_d D) (hu : M.MemberSubset U D) (hy : Rd_iter_d U a Y) : M.MemberSubset Y D := by
  obtain_dep ⟨hKP, hi⟩ := KPi.models_iff_l.mp hM
  let ρ := (rd_seed_env_l U).push D
  let φ : UnarySchema 2 := { code := closedₛ .forallE (.imp (rd_iter_m (.bound 3) (.bound 1) .newest)
    (Formula.subset .newest (.bound 2))) }
  have hφ b : φ.denote ρ b ↔ ∀ V, Rd_iter_d U b V → M.MemberSubset V D := by
    simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      rd_iter_sat_l hKP.1, Formula.satisfies_subset_iff]
    rfl
  apply (hφ a).mp (hi φ ρ ?_ a) Y hy
  intro b ih
  apply (hφ b).mpr
  intro V hv
  obtain_dep ⟨H, hs, hh⟩ := rd_iter_equation_l hM hv
  have hHD : M.MemberSubset H D := fun t ht => ((hh t).mp ht).elim (hu t)
    (fun ⟨c, hc, W, hw, ht⟩ => (hφ c).mp (ih c hc) W hw t ht)
  intro t ht
  exact ((hs t).mp ht).elim (hHD t) (fun ⟨k, a, b, c, ha, hb, hc, ht⟩ =>
    hd k a b c (hHD a ha) (hHD b hb) (hHD c hc) t ht)

theorem rd_iter_transitive_l (hM : M.Models KPi) {U a Y : M.Domain}
    (hu : M.TransitiveSet U) (hy : Rd_iter_d U a Y) : M.TransitiveSet Y := by
  obtain_dep ⟨hKP, hi⟩ := KPi.models_iff_l.mp hM
  let φ : UnarySchema 1 := { code := closedₛ .forallE (.imp (rd_iter_m (.bound 2) (.bound 1) .newest)
    (Formula.isTransitive .newest)) }
  have hφ b : φ.denote (rd_seed_env_l U) b ↔ ∀ V, Rd_iter_d U b V → M.TransitiveSet V := by
    simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      rd_iter_sat_l hKP.1, Formula.satisfies_isTransitive_iff]
    rfl
  apply (hφ a).mp (hi φ (rd_seed_env_l U) ?_ a) Y hy
  intro b ih
  apply (hφ b).mpr
  intro V hv
  obtain_dep ⟨H, hs, hh⟩ := rd_iter_equation_l hM hv
  apply rd_step_transitive_l hKP.1 ?_ hs
  intro t ht z hz
  apply (hh z).mpr
  exact ((hh t).mp ht).elim (fun ht => Or.inl (hu t ht z hz))
    (fun ⟨c, hc, W, hw, ht⟩ => Or.inr ⟨c, hc, W, hw, (hφ c).mp (ih c hc) W hw t ht z hz⟩)

noncomputable def Omega0_d (ω : M.Domain) : Prop := M.IsInductive ω ∧ ∀ a, M.mem a ω → KP.N0_d a

set_predicate Omega0_fields_d / omega0_m (ω) in M satisfies omega0_read_l :=
  ⟪(∃ e ∈ ω, ∀ x ∈ e, ⊥) ∧ (∀ x ∈ ω, ∃ y ∈ ω, KP.succ0_sat_l(y, x)) ∧ (∀ x ∈ ω, KP.n0_sat_l(x))⟫

theorem omega0_delta_l {n} (ω : Term n) : (omega0_m ω).IsDelta0 :=
  .conj (.existsMem _ (.forallMem _ .falsum))
    (.conj (.forallMem _ (.existsMem _ (KP.succ0_delta_l ..))) (.forallMem _ (KP.n0_delta_l _)))

theorem omega0_sat_l (hE : Extensional M) {n} (ρ : Env M n) (ω : Term n) :
    Formula.satisfies ρ (omega0_m ω) ↔ Omega0_d (ω.eval ρ) := by
  simp only [omega0_m, Formula.satisfies_conj_iff, Formula.satisfies_existsMem_iff,
    Formula.satisfies_forallMem_iff, Formula.satisfies_falsum_iff, KP.succ0_sat_l hE,
    KP.n0_sat_l hE, Definitional.Term.eval_newest, Definitional.Term.eval_weaken]
  exact ⟨fun ⟨⟨e, he, he'⟩, hs, hn⟩ => ⟨⟨⟨e, he', he⟩, fun a ha =>
    (hs a ha).imp (fun _ h => h.symm)⟩, hn⟩,
    fun ⟨⟨⟨e, he, he'⟩, hs⟩, hn⟩ => ⟨⟨e, he', he⟩, fun a ha =>
      (hs a ha).imp (fun _ h => h.symm), hn⟩⟩

theorem omega0_exists_l (hM : M.Models KPi) : ∃ ω : M.Domain, Omega0_d ω := by
  obtain_dep ⟨ω, hω, hn⟩ := KPi.exists_omega_l hM
  exact ⟨ω, hω.1, fun a ha => (hn a).mp ha⟩

theorem omega0_iff_l (hM : M.Models KPi) {ω Ω : M.Domain} (hω : M.IsOmega ω) : Omega0_d Ω ↔ Ω = ω := by
  have unique {Ω} (h : Omega0_d Ω) : Ω = ω := ((KPi.models_iff_l.mp hM).1).1.eq_of_same_members Ω ω
    (fun a => ⟨fun ha => KPi.n0_in_inductive_l hM hω.1 (h.2 a ha), hω.2 Ω h.1 a⟩)
  refine ⟨unique, fun eq => ?_⟩
  obtain_dep ⟨W, hw⟩ := omega0_exists_l hM
  exact eq ▸ unique hw ▸ hw

theorem rd_iter_omega_closed_l (hM : M.Models KPi) {U ω C : M.Domain}
    (hω : Omega0_d ω) (hc : Rd_iter_d U ω C) : Rd_closed_d C ∧ M.MemberSubset U C := by
  let hKP := (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨H, hs, hh⟩ := rd_iter_equation_l hM hc
  have contains {a X : M.Domain} (hx : Rd_iter_d U a X) : M.MemberSubset U X := by
    obtain_dep ⟨K, hk, hK⟩ := rd_iter_equation_l hM hx
    exact fun t ht => (hk t).mpr (Or.inl ((hK t).mpr (Or.inl ht)))
  have part t (ht : M.mem t H) : ∃ n, M.mem n ω ∧ ∃ X, Rd_iter_d U n X ∧ M.mem t X := by
    rcases (hh t).mp ht with ht | ht
    · obtain_dep ⟨e, _, he⟩ := hω.1.1
      obtain_dep ⟨X, hx⟩ := rd_iter_exists_l hM U e
      exact ⟨e, he, X, hx, contains hx t ht⟩
    · exact ht
  have merge {n m X Y : M.Domain} (hn : M.mem n ω) (hm : M.mem m ω)
      (hx : Rd_iter_d U n X) (hy : Rd_iter_d U m Y) :
      ∃ k, M.mem k ω ∧ ∃ Z, Rd_iter_d U k Z ∧ M.MemberSubset X Z ∧ M.MemberSubset Y Z := by
    have on := KPi.n0_ordinal_l hM (hω.2 n hn)
    have om := KPi.n0_ordinal_l hM (hω.2 m hm)
    rcases Structure.IsOrdinal.trichotomy hKP.1 on om (KP.difference_exists_d hKP)
      (KP.intersection_exists_d hKP n m) with he | hnm | hmn
    · have he := hKP.1.eq_of_same_members n m he; subst m
      have he := rd_iter_unique_l hM hx hy; subst Y
      exact_pack ⟨n, hn, X, hx, fun _ h => h, fun _ h => h⟩
    · exact_pack ⟨m, hm, Y, hy, rd_iter_mono_l hM (om.transitive n hnm) hx hy, fun _ h => h⟩
    · exact_pack ⟨n, hn, X, hx, fun _ h => h, rd_iter_mono_l hM (on.transitive m hmn) hy hx⟩
  have closed : Rd_closed_d H := by
    intro k a b c ha hb hc t ht
    obtain_dep ⟨i, hi, X, hx, ha⟩ := part a ha
    obtain_dep ⟨j, hj, Y, hy, hb⟩ := part b hb
    obtain_dep ⟨l, hl, Z, hz, hc⟩ := part c hc
    obtain_dep ⟨n, hn, V, hv, hXV, hYV⟩ := merge hi hj hx hy
    obtain_dep ⟨m, hm, W, hw, hVW, hZW⟩ := merge hn hl hv hz
    obtain_dep ⟨s, hsm, hsω⟩ := hω.1.2 m hm
    obtain_dep ⟨S, hS⟩ := rd_iter_exists_l hM U s
    obtain_dep ⟨K, hK, hk⟩ := rd_iter_equation_l hM hS
    have hWK : M.MemberSubset W K := fun t ht => (hk t).mpr (Or.inr ⟨m, hsm.predecessor_mem, W, hw, ht⟩)
    exact (hh t).mpr (Or.inr ⟨s, hsω, S, hS, (hK t).mpr
      (Or.inr ⟨k, a, b, c, hWK a (hVW a (hXV a ha)), hWK b (hVW b (hYV b hb)), hWK c (hZW c hc), ht⟩)⟩)
  have he : C = H := hKP.1.eq_of_same_members C H (fun t => (hs t).trans
    ⟨fun h => h.elim id (fun ⟨k, a, b, c, ha, hb, hc, ht⟩ => closed k a b c ha hb hc t ht), Or.inl⟩)
  subst C
  exact ⟨closed, fun t ht => (hh t).mpr (Or.inl ht)⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Closure

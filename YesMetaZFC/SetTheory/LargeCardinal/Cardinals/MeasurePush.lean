import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SourceProjection
import YesMetaZFC.SetTheory.Filter.Projection

/-! # 任意两个载体之间的实际超滤推前 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}}

/-- 实际逆像由分离给出，因而后续函数列无需逐项选择逆像。 -/
theorem ed_pull_l (hZF : M.Models ZF) (X f A : M.Domain) :
    ∃ B, FilterZF.Pull_d X f A B := by
  let φ : UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 2) (rd_entry0_m (.bound 1) .newest (.bound 2)) }
  obtain_dep ⟨B, hB⟩ := ZF.separation_exists_d hZF φ
    ⟨Fin.cases f (fun _ => A), fun _ => X⟩ X
  refine ⟨B, fun x => (hB x).trans (and_congr_right fun _ => ?_)⟩
  simp only [schema_read, φ, Formula.satisfies_existsMem_iff, rd_entry0_sat_l hZF.1]
  rfl

/-- 全幂集上的实际推前方程，源和目标各用其原载体。 -/
set_predicate Ed_push_d / ed_push_m (X Y U f V) in M :=
  ⟪∀ A, A ∈ V ↔ A ⊆ Y ∧ ∃ B ∈ U, FilterZF.pull_sat_l(X,f,A,B)⟫

theorem Ed_push_d.member_l (hE : Extensional M) {X Y U f V A B : M.Domain}
    (h : Ed_push_d X Y U f V) (hA : M.MemberSubset A Y) (hB : FilterZF.Pull_d X f A B) :
    M.mem A V ↔ M.mem B U := by
  refine ⟨fun hA => ?_, fun hB' => (h A).mpr ⟨hA, B, hB', hB⟩⟩
  obtain_dep ⟨C, hC, hc⟩ := ((h A).mp hA).2
  exact hE.eq_of_same_members C B (fun x => (hc x).trans (hB x).symm) ▸ hC

/-- 任意实际函数的推前仍为全幂集上的超滤；所有集合和逆像都内部构造。 -/
theorem ed_push_measure_l (hZF : M.Models ZF) {X Y U f : M.Domain}
    (hU : FilterZF.Maximal_d (ℳ := M) X U) (hf : Fn0_d X Y f) :
    ∃ V, Ed_push_d X Y U f V ∧ FilterZF.Maximal_d (ℳ := M) Y V := by
  obtain_dep ⟨P, hP⟩ := ZF.exists_powerSet hZF Y
  obtain_dep ⟨Q, hQ⟩ := ZF.exists_powerSet hZF X
  let φ : UnarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2) (FilterZF.pull_m (.bound 4) (.bound 2) (.bound 1) .newest) }
  obtain_dep ⟨V, hV⟩ := ZF.separation_exists_d hZF φ
    ⟨Fin.cases f (Fin.cases U (fun _ => X)), fun _ => X⟩ P
  have spec : Ed_push_d X Y U f V := by
    intro A
    refine (hV A).trans ?_
    simp only [schema_read, hP A, φ, Formula.satisfies_existsMem_iff,
      FilterZF.pull_sat_l hZF.1]
    rfl
  have up {A B C D} (hAB : M.MemberSubset A B)
      (hC : FilterZF.Pull_d X f A C) (hD : FilterZF.Pull_d X f B D) :
      M.MemberSubset C D := fun x hx =>
    (hD x).mpr (((hC x).mp hx).imp_right fun ⟨y, hy, hxy⟩ => ⟨y, hAB y hy, hxy⟩)
  have hF : FilterZF.IsFilter_d (ℳ := M) Y V := by
    refine ⟨fun A hA => ((spec A).mp hA).1, ?_, ?_, ?_⟩
    · apply (spec Y).mpr
      refine ⟨fun _ hx => hx, X, hU.1.2.1, fun x => ?_⟩
      exact ⟨fun hx => ⟨hx, hf.2.1 x hx⟩, And.left⟩
    · intro A B hA hAB hB
      obtain_dep ⟨C, hCU, hC⟩ := ((spec A).mp hA).2
      obtain_dep ⟨D, hD⟩ := ed_pull_l hZF X f B
      exact (spec B).mpr ⟨hB, D, hU.1.2.2.1 C D hCU (up hAB hC hD)
        (fun x hx => ((hD x).mp hx).1), hD⟩
    · intro A B hA hB
      obtain_dep ⟨C, hCU, hC⟩ := ((spec A).mp hA).2
      obtain_dep ⟨D, hDU, hD⟩ := ((spec B).mp hB).2
      obtain_dep ⟨E, hE⟩ := KP.intersection_exists_d (ZF.modelsKP hZF) A B
      obtain_dep ⟨F, hF⟩ := ed_pull_l hZF X f E
      have bound : M.MemberSubset E Y := fun x hx => ((spec A).mp hA).1 x ((hE x).mp hx).1
      have inter : ∀ x, M.mem x F ↔ M.mem x C ∧ M.mem x D := by
        intro x
        refine ⟨?_, ?_⟩
        · rintro hx
          obtain_dep ⟨hx, y, hy, hxy⟩ := (hF x).mp hx
          exact ⟨(hC x).mpr ⟨hx, y, ((hE y).mp hy).1, hxy⟩,
            (hD x).mpr ⟨hx, y, ((hE y).mp hy).2, hxy⟩⟩
        · rintro ⟨hc, hd⟩
          obtain_dep ⟨hx, y, hy, hxy⟩ := (hC x).mp hc
          obtain_dep ⟨_, z, hz, hxz⟩ := (hD x).mp hd
          have eq := hf.2.2 x hx z (hf.bound_l hxz).2 y (hf.bound_l hxy).2 hxz hxy
          exact (hF x).mpr ⟨hx, y, (hE y).mpr ⟨hy, eq ▸ hz⟩, hxy⟩
      exact ⟨E, (spec E).mpr ⟨bound, F, FilterZF.inter_mem_d hU.1 hCU hDU inter, hF⟩,
        fun x hx => ((hE x).mp hx).1, fun x hx => ((hE x).mp hx).2⟩
  refine ⟨V, spec, FilterZF.maximal_of_decides_d (ZF.modelsKP hZF) hF ?_ ?_⟩
  · intro A hA
    obtain_dep ⟨B, hBU, hB⟩ := ((spec A).mp hA).2
    obtain_dep ⟨x, hx⟩ := hU.2.1 B hBU
    obtain_dep ⟨_, y, hy, _⟩ := (hB x).mp hx
    exact ⟨y, hy⟩
  · intro A B hA hB
    obtain_dep ⟨C, hC⟩ := ed_pull_l hZF X f A
    obtain_dep ⟨D, hD⟩ := ed_pull_l hZF X f B
    have comp : ∀ x, M.mem x D ↔ M.mem x X ∧ ¬ M.mem x C := by
      intro x
      refine ⟨?_, ?_⟩
      · rintro hx
        obtain_dep ⟨hx, y, hy, hxy⟩ := (hD x).mp hx
        refine ⟨hx, fun hc => ?_⟩
        obtain_dep ⟨_, z, hz, hxz⟩ := (hC x).mp hc
        have eq := hf.2.2 x hx z (hf.bound_l hxz).2 y (hf.bound_l hxy).2 hxz hxy
        exact ((hB y).mp hy).2 (eq ▸ hz)
      · rintro ⟨hx, hc⟩
        obtain_dep ⟨y, hy, hxy⟩ := hf.2.1 x hx
        exact (hD x).mpr ⟨hx, y, (hB y).mpr ⟨hy,
          fun ha => hc ((hC x).mpr ⟨hx, y, ha, hxy⟩)⟩, hxy⟩
    exact (FilterZF.maximal_decides_d (ZF.modelsKP hZF) hQ hU
      (fun x hx => ((hC x).mp hx).1) comp).elim
      (fun hc => Or.inl ((spec.member_l hZF.1 hA hC).mpr hc))
      (fun hd => Or.inr ((spec.member_l hZF.1 (fun x hx => ((hB x).mp hx).1) hD).mpr hd))

/-- 短交与逆像交换：推前保持原完备度，不增加任何选择要求。 -/
theorem ed_push_complete_l (hZF : M.Models ZF) {X Y L U f V : M.Domain}
    (hU : FilterZF.IsFilter_d (ℳ := M) X U) (hf : Fn0_d X Y f)
    (h : Ed_push_d X Y U f V) (hc : Ed_complete_d L X U) : Ed_complete_d L Y V := by
  intro μ hμ F hF
  let I := kp_pair_l (ZF.modelsKP hZF)
  let φ : BinarySchema 3 := { code := closedₛ .existsE (.conj
    (rd_entry0_m (.bound 2) .newest (.bound 5))
    (FilterZF.pull_m (.bound 3) (.bound 4) .newest (.bound 1))) }
  let ρ : Env M 3 := ⟨Fin.cases X (Fin.cases f (fun _ => F)), fun _ => X⟩
  have sat i B : φ.denote ρ i B ↔ ∃ A, Rd_entry_d i A F ∧ FilterZF.Pull_d X f A B := by
    simp only [φ, schema_eval, Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff, rd_entry0_sat_l hZF.1, FilterZF.pull_sat_l hZF.1]
    rfl
  -- 逆像唯一，所以替换公理直接给出整列逆像；此处不调用选择公理。
  obtain_dep ⟨G, hG, spec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := μ) (target := U)
    (fun i hi => by
      obtain_dep ⟨A, _, hiA⟩ := hF.2.1 i hi
      obtain_dep ⟨B, hB⟩ := ed_pull_l hZF X f A
      exact ⟨B, (sat i B).mpr ⟨A, hiA, hB⟩⟩)
    (fun i hi B C hB hC => by
      obtain_dep ⟨A, hiA, hB⟩ := (sat i B).mp hB
      obtain_dep ⟨A', hiA', hC⟩ := (sat i C).mp hC
      have eq := hF.2.2 i hi A' (hF.bound_l hiA').2 A (hF.bound_l hiA).2 hiA' hiA
      exact hZF.1.eq_of_same_members B C fun x => (hB x).trans ((eq ▸ hC) x).symm)
    (fun i B _ hB => by
      obtain_dep ⟨A, hiA, hB⟩ := (sat i B).mp hB
      exact (h.member_l hZF.1 ((h A).mp (hF.bound_l hiA).2).1 hB).mp (hF.bound_l hiA).2)
  obtain_dep ⟨E, hEU, hE⟩ := hc μ hμ G (fn0_of_function_l (ZF.modelsKP hZF) hG)
  let ψ : UnarySchema 3 := { code := closedₛ ed_all_m (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨A, hA⟩ := ZF.separation_exists_d hZF ψ
    ⟨Fin.cases F (Fin.cases V (fun _ => μ)), fun _ => Y⟩ Y
  have ha x : M.mem x A ↔ M.mem x Y ∧ Ed_all_d μ V F x :=
    (hA x).trans (and_congr_right fun _ => readₛ ed_all_sat_l hZF.1 ..)
  obtain_dep ⟨B, hB⟩ := ed_pull_l hZF X f A
  refine ⟨A, (h.member_l hZF.1 (fun x hx => ((ha x).mp hx).1) hB).mpr
    (hU.2.2.1 E B hEU ?_ (fun x hx => ((hB x).mp hx).1)), ha⟩
  intro x hx
  obtain_dep ⟨hxX, hxE⟩ := (hE x).mp hx
  obtain_dep ⟨y, hyX, hxy⟩ := hf.2.1 x hxX
  refine (hB x).mpr ⟨hxX, y, (ha y).mpr ⟨hyX, fun i hi C hCV hiC => ?_⟩, hxy⟩
  obtain_dep ⟨D, hDU, hiD⟩ := hG.2.2 i hi
  obtain_dep ⟨C', hiC', hd⟩ := (sat i D).mp ((spec i D).mp hiD).2
  have eq := hF.2.2 i hi C' (hF.bound_l hiC').2 C hCV hiC' hiC
  obtain_dep ⟨_, z, hz, hxz⟩ := (hd x).mp (hxE i hi D hDU hiD)
  have ez := hf.2.2 x hxX z (hf.bound_l hxz).2 y hyX hxz hxy
  exact eq ▸ ez ▸ hz

end YesMetaZFC.SetTheory.LargeCardinal

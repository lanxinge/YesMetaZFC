import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.HomogeneityIteration
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SmallIntersection

/-! # 任意小实际着色族的同时齐化

每个任务有自己的内部有限元数和实际正色集合。先读取规范 ω 齐化表中的
相应行，再按该行求值，形成任务到测度一齐性集的实际函数。最后只调用
同一个 U 的 κ 完备性取交；没有逐任务选取见证。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}}

/-- 不同内部元数的全部任务由同一个实际测度一集合同时齐化。 -/
theorem mh_simultaneous_l (hZF : M.Models ZF) {ω κ U S P μ J e A F : M.Domain}
    (hω : M.IsOmega ω) (hκ : M.IsOrdinal κ) (hU : FilterZF.Maximal_d (ℳ := M) κ U)
    (normal : Nm_normal_d κ U) (complete : Ed_complete_d κ κ U)
    (hS : Fseq_space_d (kp_pair_l (ZF.modelsKP hZF)) ω κ S) (hP : M.IsPowerSetOf P S)
    (hμ : M.mem μ κ) (index : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hZF)) e J μ)
    (arity : Fn0_d J ω A) (colors : Fn0_d J P F) :
    ∃ H, M.mem H U ∧ ∀ i n R, Rd_entry_d i n A → Rd_entry_d i R F →
      Mh_hom_d (kp_pair_l (ZF.modelsKP hZF)) n H R := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨V, Q, _, hQ, tables⟩ := mh_iteration_l hZF hω hκ hU normal hS hP
  let φ : BinarySchema 3 := {
    code := closedₛ .existsE (.existsE (.existsE
      (.conj (rd_entry0_m (.bound 4) (.bound 2) (.bound 6))
        (.conj (rd_entry0_m (.bound 2) (.bound 1) (.bound 7))
          (.conj (rd_entry0_m (.bound 4) .newest (.bound 5))
            (rd_entry0_m .newest (.bound 3) (.bound 1))))))) }
  let ρ : Env M 3 := ⟨Fin.cases F (Fin.cases A (fun _ => Q)), fun _ => U⟩
  have sat i H : φ.denote ρ i H ↔ ∃ n C R,
      Rd_entry_d i n A ∧ Rd_entry_d n C Q ∧ Rd_entry_d i R F ∧ Rd_entry_d R H C := by
    simp only [φ, schema_eval, Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff, rd_entry0_sat_l hZF.1]
    rfl
  have aSingle := (fn0_function_l (ZF.modelsKP hZF) arity).1.2
  have fSingle := (fn0_function_l (ZF.modelsKP hZF) colors).1.2
  have qSingle := (fn0_function_l (ZF.modelsKP hZF) hQ).1.2
  obtain_dep ⟨L, hL, read⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ
    (source := J) (target := U) (by
      intro i hi
      obtain_dep ⟨n, hn, hin⟩ := arity.2.1 i hi
      obtain_dep ⟨C, _, hnC⟩ := hQ.2.1 n hn
      obtain_dep ⟨R, hR, hiR⟩ := colors.2.1 i hi
      obtain_dep ⟨H, _, hRH⟩ := (tables n C hnC).1.2.1 R hR
      exact ⟨H, (sat i H).mpr ⟨n, C, R, hin, hnC, hiR, hRH⟩⟩)
    (by
      intro i _ H K hh hk
      obtain_dep ⟨n, C, R, hin, hnC, hiR, hRH⟩ := (sat i H).mp hh
      obtain_dep ⟨m, D, T, him, hmD, hiT, hTK⟩ := (sat i K).mp hk
      have eq := aSingle i n m hin him
      subst m
      have eq := qSingle n C D hnC hmD
      subst D
      have eq := fSingle i R T hiR hiT
      subst T
      exact (fn0_function_l (ZF.modelsKP hZF) (tables n C hnC).1).1.2 R H K hRH hTK)
    (by
      intro i H _ hh
      obtain_dep ⟨n, C, R, _, hnC, _, hRH⟩ := (sat i H).mp hh
      exact ((tables n C hnC).1.bound_l hRH).2)
  have selected i n R H (hin : Rd_entry_d i n A) (hiR : Rd_entry_d i R F)
      (hiH : Rd_entry_d i H L) : Mh_hom_d I n H R := by
    obtain_dep ⟨m, C, T, him, hmC, hiT, hTH⟩ := (sat i H).mp ((read i H).mp hiH).2
    have eq := aSingle i m n him hin
    subst m
    have eq := fSingle i T R hiT hiR
    subst T
    exact (tables n C hmC).2 R H hTH
  obtain_dep ⟨H, hHU, intersection⟩ := nm_indexed_intersection_l hZF hU.1.2.1 complete hμ index
    (fn0_of_function_l (ZF.modelsKP hZF) hL)
  refine ⟨H, hHU, fun i n R hin hiR => ?_⟩
  obtain_dep ⟨K, _, hiK⟩ := hL.2.2 i (arity.bound_l hin).1
  exact (selected i n R K hin hiR hiK).mono_l I
    (fun x hx => ((intersection x).mp hx).2 i K hiK)

end YesMetaZFC.SetTheory.LargeCardinal

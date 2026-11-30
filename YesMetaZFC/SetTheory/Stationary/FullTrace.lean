import YesMetaZFC.SetTheory.Stationary.FullSyntax
import YesMetaZFC.SetTheory.Stationary.SupportProjection
import YesMetaZFC.SetTheory.CountableChain

/-! # 平稳条件的实际下投影

把较小支撑上的闭包函数补为较大支撑上的全域函数，真实闭点的交迹遂
保持平稳。所有投影值由地面函数图的实际值域收集，不选择宿主交集函数。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

def Sp_trace_d (X A B : M.Domain) : Prop := ∀ t, M.mem t B ↔
  ∃ z, M.mem z A ∧ Sp_inter_d X z t

include I in
theorem sp_trace_exists_l (hZF : M.Models ZF) (X A : M.Domain) : ∃ B, Sp_trace_d (M := M) X A B := by
  obtain ⟨Q,power⟩ := ZF.exists_powerSet hZF X
  obtain ⟨f,proj⟩ := sp_projection_exists_l I hZF power A
  obtain ⟨B,range⟩ := ZF.exists_range_of_setFunction hZF I proj.function.1 proj.function.2.1
  exact ⟨B,fun t => (range t).trans ⟨fun ⟨z,h⟩ => ⟨z,(proj.graph z t).mp h⟩,
    fun ⟨z,h⟩ => ⟨z,(proj.graph z t).mpr h⟩⟩⟩

/-- 全域补值只为测试闭点，实际在小支撑上的全部函数值保持原图。 -/
theorem fs_function_extend_l (hZF : M.Models ZF) {ω X Y S T F : M.Domain}
    (hω : M.IsOmega ω) (space : Fseq_space_d I ω X S) (sub : M.MemberSubset X Y)
    (fn : M.IsSetFunctionFromTo I F S X) : ∃ H, M.IsSetFunctionFromTo I H T Y ∧
      ∀ s x, M.mem s T → M.PairMember I s x F → M.PairMember I s x H := by
  classical
  obtain ⟨o,empty,ho⟩ := hω.1.1
  have ff : M.IsSetFunctionFromTo I o o X :=
    ⟨(Structure.IsSequenceOfLength.empty I empty).2.1,
      (Structure.IsSequenceOfLength.empty I empty).2.2,fun i hi => (empty i hi).elim⟩
  obtain ⟨u,hu,_⟩ := fn.2.2 o ((space o).mpr ⟨o,ho,ff⟩)
  let ρ : Env M 3 := ⟨Fin.cases S (Fin.cases F (fun _ => u)),fun _ => u⟩
  let φ : BinarySchema 3 := {code := closedₛ (.disj
    (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 3))
    (.conj (.neg (.mem (.bound 1) (.bound 2))) (Formula.extensionalEq .newest (.bound 4))))}
  have sat s x : φ.denote ρ s x ↔ M.PairMember I s x F ∨ (¬ M.mem s S ∧ x = u) := by
    simp only [φ,schema_eval,Formula.satisfies_disj_iff,Formula.satisfies_orderedPairMem_iff I,
      Formula.satisfies_conj_iff,Formula.satisfies_neg_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_extensionalEq_iff_eq hZF.1]; rfl
  obtain ⟨H,hH,read⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := T) (target := Y)
    (fun s _ => by
      by_cases hs : M.mem s S
      · obtain ⟨x,_,sx⟩ := fn.2.2 s hs
        exact ⟨x,(sat s x).mpr (Or.inl sx)⟩
      · exact ⟨u,(sat s u).mpr (Or.inr ⟨hs,rfl⟩)⟩)
    (fun s _ x y hx hy => by
      rcases (sat s x).mp hx with sx | ⟨nx,ex⟩ <;> rcases (sat s y).mp hy with sy | ⟨ny,ey⟩
      · exact fn.1.2 s x y sx sy
      · exact (ny (fn.input_mem_of_pairMember sx)).elim
      · exact (nx (fn.input_mem_of_pairMember sy)).elim
      · exact ex.trans ey.symm)
    (fun s x _ hx => ((sat s x).mp hx).elim
      (fun edge => sub x (fn.output_mem_of_pairMember edge)) (fun h => h.2.symm ▸ sub u hu))
  exact ⟨H,hH,fun s x hs hx => (read s x).mpr ⟨hs,(sat s x).mpr (Or.inl hx)⟩⟩

theorem fs_trace_stationary_l (hZF : M.Models ZF) {ω X Y S T A B : M.Domain}
    (hω : M.IsOmega ω) (hA : Fs_stationary_d I ω Y T A) (sub : M.MemberSubset X Y)
    (space : Fseq_space_d I ω X S) (trace : Sp_trace_d (M := M) X A B) :
    Fs_stationary_d I ω X S B := by
  obtain ⟨z,hz⟩ := hA.2.2.1
  obtain ⟨t,cap⟩ := sp_inter_exists_l (ZF.modelsKP hZF) X z
  refine ⟨space,fun t ht => ?_,⟨t,(trace t).mpr ⟨z,hz,cap⟩⟩,fun F hF => ?_⟩
  · obtain ⟨z,_,cap⟩ := (trace t).mp ht
    exact fun x hx => ((cap x).mp hx).2
  · obtain ⟨H,hH,extend⟩ := fs_function_extend_l I hZF hω space sub (T := T) hF
    obtain ⟨z,hz,closed⟩ := hA.2.2.2 H hH
    obtain ⟨t,cap⟩ := sp_inter_exists_l (ZF.modelsKP hZF) X z
    refine ⟨t,(trace t).mpr ⟨z,hz,cap⟩,fun n s x hn fs sx => ?_⟩
    have fz := fs.mono_target_l I (fun y hy => ((cap y).mp hy).1)
    have fy := fz.mono_target_l I (hA.2.1 z hz)
    exact (cap x).mpr ⟨closed n s x hn fz (extend s x ((hA.1 s).mpr ⟨n,hn,fy⟩) sx),
      hF.output_mem_of_pairMember sx⟩

end YesMetaZFC.SetTheory.Stationary

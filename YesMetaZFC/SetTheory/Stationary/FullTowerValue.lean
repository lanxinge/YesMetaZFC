import YesMetaZFC.SetTheory.Stationary.FullTowerQuotient

/-! # 原始塔代表的实际求值图

求值公式只读取地面支撑、交迹和函数图。给定真实值域界时，用对象替换把较强
条件上的求值收集为函数；不从宿主存在性抽取逐点函数。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate ft_eval_native_d / ft_eval_m (X F z x) in M using I satisfies ft_eval_native_sat_l :=
  ⟪∃ x4, Sp_inter_d(X, z, x4) ∧ Formula.satisfies_orderedPairMem_iff(x4, x, F)⟫

theoremₛ ft_eval_sat_l {d} (ρ : Env M d) (X F z x : Term d) :
    Formula.satisfies ρ (ft_eval_m (𝒞 := 𝒞) X F z x) ↔
      ∃ t, Sp_inter_d (X.eval ρ) (z.eval ρ) t ∧ M.PairMember I t (x.eval ρ) (F.eval ρ) := by
  simp only [ft_eval_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    sp_inter_sat_l, Formula.satisfies_orderedPairMem_iff I, Definitional.Term.eval_weaken]
  rfl

theoremₛ ft_eval_function_l (hZF : M.Models ZF) {G : M.Domain → Prop} {r : Ft_rep_m I G} {q B}
    (total : ∀ z, M.mem z q → ∃ x, Ft_eval_d I r z x)
    (bound : ∀ z x, M.mem z q → Ft_eval_d I r z x → M.mem x B) :
    ∃ f, M.IsSetFunctionFromTo I f q B ∧
      ∀ z x, M.PairMember I z x f ↔ M.mem z q ∧ Ft_eval_d I r z x := by
  let ρ : Env M 2 := ⟨Fin.cases r.graph (fun _ => r.support), fun _ => q⟩
  let φ : BinarySchema 2 := {
    code := closedₛ ft_eval_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read z x : φ.denote ρ z x ↔ Ft_eval_d I r z x := readₛ ft_eval_sat_l I ..
  obtainₛ f, hf, graph := ⟪z ∈ q ↦ x ∈ B | read(z, x)⟫ using I
  case unique => exact fun z _ x y hx hy => r.eval_unique_l I hZF.1 hx hy
  exact ⟨f, hf, graph⟩

end YesMetaZFC.SetTheory.Stationary

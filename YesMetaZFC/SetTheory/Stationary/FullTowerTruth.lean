import YesMetaZFC.SetTheory.Stationary.FullPartition
import YesMetaZFC.SetTheory.Stationary.FullTowerRank
import YesMetaZFC.SetTheory.Stationary.FullTowerQuotient
import YesMetaZFC.SetTheory.Stationary.FullTowerFormula
import YesMetaZFC.SetTheory.CollectionChoice

/-! # 全塔泛型对实际地面公式的二择

把给定原公式的正负部分实际分离，由全平稳二分构造同支撑加强。决定该公式
的全部条件再由一个原公式分离，泛型命中的是这张真实稠密集。这里不使用
编码的宇宙自真值，也不把真值决定性作为泛型结构的附加字段。
-/

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

section
variable {n : Nat} (φ : UnarySchema n)

set_predicate Ft_decides_d / ft_decides_at_m (e:assign[n] A) in M using φ :=
  ⟪(∀ z ∈ A, pred_sat_l(e, z)) ∨ (∀ z ∈ A, ¬ pred_sat_l(e, z))⟫

/-- 将参数环境和待检验集合装入分离模式的绑定坐标。 -/
def ft_decides_m : Formula 1 (n+1) :=
  ft_decides_at_m φ (fun i => .bound i.succ) .newest

theorem ft_decides_closed_l : (ft_decides_m φ).FreeClosed :=
  ft_decides_at_m_freeClosed _ _ _ (fun _ => rfl) rfl

theorem ft_decides_sat_l (ρ : Env M n) (A : M.Domain) :
    Formula.satisfies (ρ.push A) (ft_decides_m φ) ↔ Ft_decides_d φ ρ A := by
  simpa [ft_decides_m, Env.push, Definitional.Term.eval, Definitional.Term.newest] using
    ft_decides_at_sat_l φ (ρ.push A) (fun i => .bound i.succ) .newest
end

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 原公式的真实正负分离至少有一个全平稳部分，从而得到决定它的加强。 -/
theorem ft_decides_refine_l (hZF : M.Models ZF) {ω δ V a : M.Domain}
    (hω : M.IsOmega ω) (hV : V_d I δ V) {n : Nat} (φ : UnarySchema n) (ρ : Env M n)
    (ha : Ft_cond_d I ω V a) : ∃ b,
      Ft_cond_d I ω V b ∧ M.MemberSubset b a ∧ Ft_le_d (M := M) b a ∧ Ft_decides_d φ ρ b := by
  obtain ⟨B, hB⟩ := ZF.separation_exists_d hZF φ ρ a
  obtain ⟨C, hC⟩ := KP.difference_exists_d (ZF.modelsKP hZF) B a
  obtain ⟨haV, X, S, hX, stationary⟩ := ha
  have hba : M.MemberSubset B a := fun z hz => ((hB z).mp hz).1
  have hca : M.MemberSubset C a := fun z hz => ((hC z).mp hz).1
  rcases fs_partition_l I hZF hω stationary hba hC with hb | hc
  · obtain ⟨cond, below⟩ := ft_stationary_refine_l I hZF hω hV ⟨haV, X, S, hX, stationary⟩ hX hba hb
    exact ⟨B, cond, hba, below, Or.inl (fun z hz => ((hB z).mp hz).2)⟩
  · obtain ⟨cond, below⟩ := ft_stationary_refine_l I hZF hω hV ⟨haV, X, S, hX, stationary⟩ hX hca hc
    exact ⟨C, cond, hca, below, Or.inr (fun z hz ht => ((hC z).mp hz).2 ((hB z).mpr ⟨hca z hz, ht⟩))⟩

/-- 决定条件的全体是模型内实际集合。 -/
theorem ft_decides_set_l (hZF : M.Models ZF) {n : Nat} (φ : UnarySchema n) (ρ : Env M n)
    (P a : M.Domain) : ∃ D, ∀ b, M.mem b D ↔ M.mem b P ∧ Ft_le_d (M := M) b a ∧ Ft_decides_d φ ρ b := by
  let ψ : UnarySchema (n+1) := {
    code := closedₛ[⟨by simp -implicitDefEqProofs, ft_decides_at_m_freeClosed _ _ _ (fun _ => rfl) rfl⟩] .conj (ft_le_m .newest (.bound 1)) (ft_decides_at_m φ (fun i => .bound i.succ.succ) .newest) }
  obtain ⟨D, hD⟩ := ZF.separation_exists_d hZF ψ (ρ.push a) P
  refine ⟨D, fun b => (hD b).trans (and_congr_right fun _ => ?_)⟩
  simp only [schema_read, ψ]
  refine (Formula.satisfies_conj_iff ..).trans (and_congr (ft_le_sat_l ..) ?_)
  simpa [Env.push, Definitional.Term.eval, Definitional.Term.newest] using
    ft_decides_at_sat_l φ ((ρ.push a).push b) (fun i => .bound i.succ.succ) .newest

omit I in
/-- 原始泛型命中真实二择稠密集；这里无需选择公理或任何测度正确性字段。 -/
theorem ft_generic_decides_l (hZF : M.Models ZF) {ω δ V P R a : M.Domain}
    (hω : M.IsOmega ω) (hV : V_d (kp_pair_l (ZF.modelsKP hZF)) δ V)
    (carrier : Ft_refines_d (kp_pair_l (ZF.modelsKP hZF)) ω V P)
    (order : ∀ b c, Entry_d M b c R ↔ M.mem b P ∧ M.mem c P ∧ Ft_le_d (M := M) b c)
    {G : M.Domain → Prop} (generic : Generic_d M P R P G) (ha : G a)
    {n : Nat} (φ : UnarySchema n) (ρ : Env M n) :
    ∃ b, G b ∧ Ft_le_d (M := M) b a ∧ Ft_decides_d φ ρ b := by
  obtain ⟨D, read⟩ := ft_decides_set_l hZF φ ρ P a
  have dense : Dense_d M P R P (fun b => M.mem b D) a := by
    intro q hq
    obtain ⟨b, hb, sub, below, decided⟩ := ft_decides_refine_l (kp_pair_l (ZF.modelsKP hZF)) hZF hω hV φ ρ
      (carrier.valid q hq.1)
    have hbp := carrier.subset q b hq.1 sub hb
    have hqa := ((order q a).mp hq.2.2).2.2
    exact ⟨b, ⟨hbp, fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) P (eq ▸ hbp),
      (order b q).mpr ⟨hbp, hq.1, below⟩⟩,
      (read b).mpr ⟨hbp, ft_le_trans_l hZF.1 below hqa, decided⟩⟩
  obtain ⟨b, hb, hd⟩ := generic.meets a ha D dense
  exact ⟨b, hb, ((read b).mp hd).2⟩

omit I in
/-- 原存在公式在一个条件上成立时，地面收集与选择实际产生见证函数图。 -/
theorem ft_witness_function_l (hZFC : M.Models ZFC) {n : Nat} {G : M.Domain → Prop}
    (φ : Formula 0 (n+1)) (hφ : φ.FreeClosed)
    (r : Fin n → Ft_rep_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) G) (o a : M.Domain)
    (total : ∀ z, M.mem z a → Ft_point_d (ZF.modelsKP (ZFC.models_zf_l hZFC)) (.existsE φ) r o z) :
    ∃ B f, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) f a B ∧
      ∀ z x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) z x f →
        ∃ w : Fin n → M.Domain,
          (∀ i, Ft_eval_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (r i) z (w i)) ∧
          Definitional.Semantics.satisfies Semantics.interpretation
            (⟨Fin.cases x w, fun _ => o⟩ : Env M (n+1)) φ := by
  let hKP := ZF.modelsKP (ZFC.models_zf_l hZFC)
  obtain ⟨B, f, hf, graph⟩ := ZFC.collect_choice_l (kp_pair_l hKP) hZFC
    (ft_witness_schema_m φ hφ) (ft_parameter_env_l hKP r o) a (by
      intro z hz
      obtain ⟨w, hw, x, hx⟩ := total z hz
      have eq : (⟨w, fun _ => o⟩ : Env M n).push x = (⟨Fin.cases x w, fun _ => o⟩ : Env M (n+1)) := by
        apply congrArg (fun b => (⟨b, fun _ => o⟩ : Env M (n+1)))
        exact funext (Fin.cases rfl (fun _ => rfl))
      exact ⟨x, (ft_witness_schema_sat_l hKP φ hφ r o z x).mpr ⟨w, hw, eq ▸ hx⟩⟩)
  exact ⟨B, f, hf, fun z x hzx => (ft_witness_schema_sat_l hKP φ hφ r o z x).mp (graph z x hzx)⟩

end YesMetaZFC.SetTheory.Stationary

import YesMetaZFC.SetTheory.Stationary.FullTowerValue
import YesMetaZFC.Model.SetTheory.EM.StandardTerm
import YesMetaZFC.SetTheory.Definitional.Project.PureLift
import YesMetaZFC.SetTheory.Stationary.FullPartition
import YesMetaZFC.SetTheory.Stationary.FullTowerRank
import YesMetaZFC.SetTheory.Stationary.FullTowerQuotient
import YesMetaZFC.SetTheory.CollectionChoice

section _merged_0_FullTowerFormula
/-! # 原始塔代表上的实际逐点公式

外部给定的纯原公式仅按语法嵌入分离 schema；有限个值变量由真实存在量词
绑定。这里不使用宇宙的编码自真值，也不把外部取值函数当作地模型中的图。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
universe u

/-- 有限个图值绑定后直接代入原公式。 -/
noncomputable def ft_point_m {n d : Nat} (φ : Formula 0 n) (X F : Fin n → Term d) (z : Term d) : Formula 1 d :=
  st_bind_m n (fun _ p w => .conj
    (st_conj_m (fun i => ft_eval_m (𝒞 := kpair_convention_l) ((X i).bind p) ((F i).bind p) (z.bind p) (w i)))
    ((pure_raise_m φ).bind w))

theorem ft_point_closed_l {n d : Nat} (φ : Formula 0 n) (hφ : φ.FreeClosed)
    (X F : Fin n → Term d) (z : Term d)
    (hX : ∀ i, (X i).freeSupport = []) (hF : ∀ i, (F i).freeSupport = []) (hz : z.freeSupport = []) :
    (ft_point_m φ X F z).FreeClosed := by
  apply st_bind_closed_l
  intro b p w hp hw
  have closed (a : Term d) (ha : a.freeSupport = []) : (a.bind p).freeSupport = [] :=
    (Definitional.Term.freeSupport_bind_of_closed p hp a).trans ha
  refine ⟨st_conj_closed_l _ (fun i => ?_),
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ hw _).mpr (pure_raise_closed_l φ hφ)⟩
  simp -implicitDefEqProofs [ft_eval_m, Definitional.Formula.FreeClosed,
    closed _ (hX i), closed _ (hF i), closed z hz, hw i]

theorem ft_point_sat_l {M : Structure.{u}} (hKP : M.Models KP) {n d : Nat} (ρ : Env M d)
    (φ : Formula 0 n) (X F : Fin n → Term d) (z : Term d) :
    Formula.satisfies ρ (ft_point_m φ X F z) ↔ ∃ w : Fin n → M.Domain,
      (∀ i, ∃ t, Sp_inter_d ((X i).eval ρ) (z.eval ρ) t ∧
        M.PairMember (kp_pair_l hKP) t (w i) ((F i).eval ρ)) ∧
      Definitional.Semantics.satisfies Semantics.interpretation (⟨w, ρ.free⟩ : Env M n) φ := by
  apply st_bind_sat_l
  intro b η p w hp he
  have pull (a : Term d) : (a.bind p).eval η = a.eval ρ := by
    cases a with
    | bound i => exact hp i
    | free i => exact congrFun he i
  change (_ ∧ _) ↔ _
  rw [st_conj_sat_l, Definitional.Semantics.satisfies_bind]
  refine and_congr (forall_congr' fun i => ?_) ?_
  · exact (ft_eval_sat_l (kp_pair_l hKP) η _ _ _ _).trans (by rw [pull, pull, pull])
  · have eq : Definitional.Env.substitute η w = (⟨fun i => (w i).eval η, ρ.free⟩ : Env M n) := by
      cases η
      cases ρ
      cases he
      rfl
    exact eq ▸ pure_raise_sat_l φ _

variable {M : Structure.{u}} (hKP : M.Models KP)
local_alias "I" => kp_pair_l hKP

noncomputable def Ft_point_d {n : Nat} {G : M.Domain → Prop} (φ : Formula 0 n)
    (r : Fin n → Ft_rep_m I G) (o z : M.Domain) : Prop := ∃ w : Fin n → M.Domain,
  (∀ i, Ft_eval_d I (r i) z (w i)) ∧
    Definitional.Semantics.satisfies Semantics.interpretation (⟨w, fun _ => o⟩ : Env M n) φ

noncomputable def ft_parameter_env_l {n : Nat} {G : M.Domain → Prop} (r : Fin n → Ft_rep_m I G) (o : M.Domain) : Env M (n+n) :=
  ⟨Fin.addCases (fun i => (r i).support) (fun i => (r i).graph), fun _ => o⟩

noncomputable def ft_point_schema_m {n : Nat} (φ : Formula 0 n) (hφ : φ.FreeClosed) : UnarySchema (n+n) where
  code := closedₛ[ft_point_closed_l φ hφ _ _ _ (fun _ => rfl) (fun _ => rfl) rfl] ft_point_m φ (fun i => .bound (Fin.castAdd n i).succ) (fun i => .bound (Fin.natAdd n i).succ) .newest

theorem ft_point_schema_sat_l {n : Nat} {G : M.Domain → Prop} (φ : Formula 0 n) (hφ : φ.FreeClosed)
    (r : Fin n → Ft_rep_m I G) (o z : M.Domain) :
    (ft_point_schema_m φ hφ).denote (ft_parameter_env_l hKP r o) z ↔ Ft_point_d hKP φ r o z := by
  have read := ft_point_sat_l hKP ((ft_parameter_env_l hKP r o).push z) φ
    (fun i => Term.bound (Fin.castAdd n i).succ) (fun i => Term.bound (Fin.natAdd n i).succ) .newest
  have xs i : (Term.bound (Fin.castAdd n i).succ).eval ((ft_parameter_env_l hKP r o).push z) = (r i).support := by
    change (Fin.addCases (fun j => (r j).support) (fun j => (r j).graph) (Fin.castAdd n i) : M.Domain) = _
    exact Fin.addCases_left i
  have fs i : (Term.bound (Fin.natAdd n i).succ).eval ((ft_parameter_env_l hKP r o).push z) = (r i).graph := by
    change (Fin.addCases (fun j => (r j).support) (fun j => (r j).graph) (Fin.natAdd n i) : M.Domain) = _
    exact Fin.addCases_right i
  simp only [schema_read, ft_point_schema_m]
  exact read.trans (exists_congr fun w => and_congr (forall_congr' fun i => by rw [xs i, fs i] <;> rfl) Iff.rfl)

noncomputable def ft_witness_m {n d : Nat} (φ : Formula 0 (n+1)) (X F : Fin n → Term d) (z x : Term d) : Formula 1 d :=
  st_bind_m n (fun _ p w => .conj
    (st_conj_m (fun i => ft_eval_m (𝒞 := kpair_convention_l) ((X i).bind p) ((F i).bind p) (z.bind p) (w i)))
    ((pure_raise_m φ).bind (Fin.cases (x.bind p) w)))

theorem ft_witness_closed_l {n d : Nat} (φ : Formula 0 (n+1)) (hφ : φ.FreeClosed)
    (X F : Fin n → Term d) (z x : Term d) (hX : ∀ i, (X i).freeSupport = [])
    (hF : ∀ i, (F i).freeSupport = []) (hz : z.freeSupport = []) (hx : x.freeSupport = []) :
    (ft_witness_m φ X F z x).FreeClosed := by
  apply st_bind_closed_l
  intro b p w hp hw
  have closed (a : Term d) (ha : a.freeSupport = []) : (a.bind p).freeSupport = [] :=
    (Definitional.Term.freeSupport_bind_of_closed p hp a).trans ha
  refine ⟨st_conj_closed_l _ (fun i => ?_),
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ (Fin.cases (closed x hx) hw) _).mpr (pure_raise_closed_l φ hφ)⟩
  exact ft_eval_m_freeClosed _ _ _ _ (closed _ (hX i)) (closed _ (hF i)) (closed z hz) (hw i)

theorem ft_witness_sat_l {n d : Nat} (ρ : Env M d) (φ : Formula 0 (n+1))
    (X F : Fin n → Term d) (z x : Term d) :
    Formula.satisfies ρ (ft_witness_m φ X F z x) ↔ ∃ w : Fin n → M.Domain,
      (∀ i, ∃ t, Sp_inter_d ((X i).eval ρ) (z.eval ρ) t ∧ M.PairMember I t (w i) ((F i).eval ρ)) ∧
      Definitional.Semantics.satisfies Semantics.interpretation
        (⟨Fin.cases (x.eval ρ) w, ρ.free⟩ : Env M (n+1)) φ := by
  apply st_bind_sat_l
  intro b η p w hp he
  have pull (a : Term d) : (a.bind p).eval η = a.eval ρ := by
    cases a with
    | bound i => exact hp i
    | free i => exact congrFun he i
  change (_ ∧ _) ↔ _
  rw [st_conj_sat_l, Definitional.Semantics.satisfies_bind]
  refine and_congr (forall_congr' fun i => ?_) ?_
  · exact (ft_eval_sat_l I η _ _ _ _).trans (by rw [pull, pull, pull])
  · have eq : Definitional.Env.substitute η (Fin.cases (x.bind p) w) =
        (⟨Fin.cases (x.eval ρ) (fun i => (w i).eval η), ρ.free⟩ : Env M (n+1)) := by
      have hb : (Definitional.Env.substitute η (Fin.cases (x.bind p) w)).bound =
          Fin.cases (x.eval ρ) (fun i => (w i).eval η) := funext (Fin.cases (pull x) (fun _ => rfl))
      exact (congrArg (fun b => (⟨b, η.free⟩ : Env M (n+1))) hb).trans
        (congrArg (fun f => (⟨Fin.cases (x.eval ρ) (fun i => (w i).eval η), f⟩ : Env M (n+1))) he)
    exact eq ▸ pure_raise_sat_l φ _

noncomputable def ft_witness_schema_m {n : Nat} (φ : Formula 0 (n+1)) (hφ : φ.FreeClosed) : BinarySchema (n+n) where
  code := closedₛ[ft_witness_closed_l φ hφ _ _ _ _ (fun _ => rfl) (fun _ => rfl) rfl rfl] ft_witness_m φ (fun i => .bound (Fin.castAdd n i).succ.succ)
    (fun i => .bound (Fin.natAdd n i).succ.succ) (.bound 1) .newest

theorem ft_witness_schema_sat_l {n : Nat} {G : M.Domain → Prop} (φ : Formula 0 (n+1)) (hφ : φ.FreeClosed)
    (r : Fin n → Ft_rep_m I G) (o z x : M.Domain) :
    (ft_witness_schema_m φ hφ).denote (ft_parameter_env_l hKP r o) z x ↔ ∃ w : Fin n → M.Domain,
      (∀ i, Ft_eval_d I (r i) z (w i)) ∧
        Definitional.Semantics.satisfies Semantics.interpretation (⟨Fin.cases x w, fun _ => o⟩ : Env M (n+1)) φ := by
  have read := ft_witness_sat_l hKP (((ft_parameter_env_l hKP r o).push z).push x) φ
    (fun i => Term.bound (Fin.castAdd n i).succ.succ) (fun i => Term.bound (Fin.natAdd n i).succ.succ) (.bound 1) .newest
  have xs i : (Term.bound (Fin.castAdd n i).succ.succ).eval (((ft_parameter_env_l hKP r o).push z).push x) = (r i).support := by
    change (Fin.addCases (fun j => (r j).support) (fun j => (r j).graph) (Fin.castAdd n i) : M.Domain) = _
    exact Fin.addCases_left i
  have fs i : (Term.bound (Fin.natAdd n i).succ.succ).eval (((ft_parameter_env_l hKP r o).push z).push x) = (r i).graph := by
    change (Fin.addCases (fun j => (r j).support) (fun j => (r j).graph) (Fin.natAdd n i) : M.Domain) = _
    exact Fin.addCases_right i
  simp only [schema_read, ft_witness_schema_m]
  exact read.trans (exists_congr fun w => and_congr (forall_congr' fun i => by rw [xs i, fs i] <;> rfl) Iff.rfl)

end YesMetaZFC.SetTheory.Stationary
end _merged_0_FullTowerFormula

section _merged_1_FullTowerTruth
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
noncomputable def ft_decides_m : Formula 1 (n+1) :=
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
  obtain_dep ⟨B, hB⟩ := ZF.separation_exists_d hZF φ ρ a
  obtain_dep ⟨C, hC⟩ := KP.difference_exists_d (ZF.modelsKP hZF) B a
  obtain_dep ⟨haV, X, S, hX, stationary⟩ := ha
  have hba : M.MemberSubset B a := fun z hz => ((hB z).mp hz).1
  have hca : M.MemberSubset C a := fun z hz => ((hC z).mp hz).1
  rcases fs_partition_l I hZF hω stationary hba hC with hb | hc
  · obtain_dep ⟨cond, below⟩ := ft_stationary_refine_l I hZF hω hV ⟨haV, X, S, hX, stationary⟩ hX hba hb
    exact ⟨B, cond, hba, below, Or.inl (fun z hz => ((hB z).mp hz).2)⟩
  · obtain_dep ⟨cond, below⟩ := ft_stationary_refine_l I hZF hω hV ⟨haV, X, S, hX, stationary⟩ hX hca hc
    exact ⟨C, cond, hca, below, Or.inr (fun z hz ht => ((hC z).mp hz).2 ((hB z).mpr ⟨hca z hz, ht⟩))⟩

/-- 决定条件的全体是模型内实际集合。 -/
theorem ft_decides_set_l (hZF : M.Models ZF) {n : Nat} (φ : UnarySchema n) (ρ : Env M n)
    (P a : M.Domain) : ∃ D, ∀ b, M.mem b D ↔ M.mem b P ∧ Ft_le_d (M := M) b a ∧ Ft_decides_d φ ρ b := by
  let ψ : UnarySchema (n+1) := {
    code := closedₛ[⟨by simp -implicitDefEqProofs, ft_decides_at_m_freeClosed _ _ _ (fun _ => rfl) rfl⟩] .conj (ft_le_m .newest (.bound 1)) (ft_decides_at_m φ (fun i => .bound i.succ.succ) .newest) }
  obtain_dep ⟨D, hD⟩ := ZF.separation_exists_d hZF ψ (ρ.push a) P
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
  obtain_dep ⟨D, read⟩ := ft_decides_set_l hZF φ ρ P a
  have dense : Dense_d M P R P (fun b => M.mem b D) a := by
    intro q hq
    obtain_dep ⟨b, hb, sub, below, decided⟩ := ft_decides_refine_l (kp_pair_l (ZF.modelsKP hZF)) hZF hω hV φ ρ
      (carrier.valid q hq.1)
    have hbp := carrier.subset q b hq.1 sub hb
    have hqa := ((order q a).mp hq.2.2).2.2
    exact ⟨b, ⟨hbp, fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) P (eq ▸ hbp),
      (order b q).mpr ⟨hbp, hq.1, below⟩⟩,
      (read b).mpr ⟨hbp, ft_le_trans_l hZF.1 below hqa, decided⟩⟩
  obtain_dep ⟨b, hb, hd⟩ := generic.meets a ha D dense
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
  obtain_dep ⟨B, f, hf, graph⟩ := ZFC.collect_choice_l (kp_pair_l hKP) hZFC
    (ft_witness_schema_m φ hφ) (ft_parameter_env_l hKP r o) a (by
      intro z hz
      obtain_dep ⟨w, hw, x, hx⟩ := total z hz
      have eq : (⟨w, fun _ => o⟩ : Env M n).push x = (⟨Fin.cases x w, fun _ => o⟩ : Env M (n+1)) := by
        apply congrArg (fun b => (⟨b, fun _ => o⟩ : Env M (n+1)))
        exact funext (Fin.cases rfl (fun _ => rfl))
      exact ⟨x, (ft_witness_schema_sat_l hKP φ hφ r o z x).mpr ⟨w, hw, eq ▸ hx⟩⟩)
  exact ⟨B, f, hf, fun z x hzx => (ft_witness_schema_sat_l hKP φ hφ r o z x).mp (graph z x hzx)⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_1_FullTowerTruth

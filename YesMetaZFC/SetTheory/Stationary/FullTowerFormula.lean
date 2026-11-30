import YesMetaZFC.SetTheory.Stationary.FullTowerValue
import YesMetaZFC.Model.SetTheory.EM.StandardTerm
import YesMetaZFC.SetTheory.Definitional.Project.PureLift

/-! # 原始塔代表上的实际逐点公式

外部给定的纯原公式仅按语法嵌入分离 schema；有限个值变量由真实存在量词
绑定。这里不使用宇宙的编码自真值，也不把外部取值函数当作地模型中的图。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
universe u

/-- 有限个图值绑定后直接代入原公式。 -/
def ft_point_m {n d : Nat} (φ : Formula 0 n) (X F : Fin n → Term d) (z : Term d) : Formula 1 d :=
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
local notation "I" => kp_pair_l hKP

def Ft_point_d {n : Nat} {G : M.Domain → Prop} (φ : Formula 0 n)
    (r : Fin n → Ft_rep_m I G) (o z : M.Domain) : Prop := ∃ w : Fin n → M.Domain,
  (∀ i, Ft_eval_d I (r i) z (w i)) ∧
    Definitional.Semantics.satisfies Semantics.interpretation (⟨w, fun _ => o⟩ : Env M n) φ

def ft_parameter_env_l {n : Nat} {G : M.Domain → Prop} (r : Fin n → Ft_rep_m I G) (o : M.Domain) : Env M (n+n) :=
  ⟨Fin.addCases (fun i => (r i).support) (fun i => (r i).graph), fun _ => o⟩

def ft_point_schema_m {n : Nat} (φ : Formula 0 n) (hφ : φ.FreeClosed) : UnarySchema (n+n) where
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

def ft_witness_m {n d : Nat} (φ : Formula 0 (n+1)) (X F : Fin n → Term d) (z x : Term d) : Formula 1 d :=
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

def ft_witness_schema_m {n : Nat} (φ : Formula 0 (n+1)) (hφ : φ.FreeClosed) : BinarySchema (n+n) where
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

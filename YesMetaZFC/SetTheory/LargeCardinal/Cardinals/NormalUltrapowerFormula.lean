import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapower
import YesMetaZFC.Model.SetTheory.EM.StandardTerm
import YesMetaZFC.SetTheory.Definitional.Project.PureLift
import YesMetaZFC.SetTheory.CollectionChoice

/-! # 普通超幂代表的实际地面真值公式

有限个原代表图值由量词逐个绑定，随后直接代入给定的原 AST。
真值集合由分离形成，存在见证由地面 Collection 与 Choice 收集。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u

def nu_point_m {n d : Nat} (φ : Formula 0 n) (F : Fin n → Term d) (ξ : Term d) : Formula 1 d :=
  st_bind_m n (fun _ p w => .conj
    (st_conj_m (fun i => rd_entry0_m (ξ.bind p) (w i) ((F i).bind p)))
    ((pure_raise_m φ).bind w))

theorem nu_point_closed_l {n d : Nat} (φ : Formula 0 n) (hφ : φ.FreeClosed)
    (F : Fin n → Term d) (ξ : Term d) (hF : ∀ i, (F i).freeSupport = []) (hξ : ξ.freeSupport = []) :
    (nu_point_m φ F ξ).FreeClosed := by
  apply st_bind_closed_l
  intro b p w hp hw
  have closed (a : Term d) (ha : a.freeSupport = []) : (a.bind p).freeSupport = [] :=
    (Definitional.Term.freeSupport_bind_of_closed p hp a).trans ha
  exact ⟨st_conj_closed_l _ (fun i => rd_entry0_m_freeClosed _ _ _ (closed ξ hξ) (hw i) (closed _ (hF i))),
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ hw _).mpr (pure_raise_closed_l φ hφ)⟩

theorem nu_point_sat_l {M : Structure.{u}} (hE : Extensional M) {n d : Nat} (ρ : Env M d)
    (φ : Formula 0 n) (F : Fin n → Term d) (ξ : Term d) :
    Formula.satisfies ρ (nu_point_m φ F ξ) ↔ ∃ w : Fin n → M.Domain,
      (∀ i, Rd_entry_d (ξ.eval ρ) (w i) ((F i).eval ρ)) ∧
      Definitional.Semantics.satisfies Semantics.interpretation (⟨w, ρ.free⟩ : Env M n) φ := by
  apply st_bind_sat_l
  intro b η p w hp he
  have pull (a : Term d) : (a.bind p).eval η = a.eval ρ := by
    cases a with
    | bound i => exact hp i
    | free i => exact congrFun he i
  change (_ ∧ _) ↔ _
  rw [st_conj_sat_l, Definitional.Semantics.satisfies_bind]
  refine and_congr (forall_congr' fun i => (rd_entry0_sat_l hE η _ _ _).trans (by rw [pull, pull])) ?_
  have eq : Definitional.Env.substitute η w = (⟨fun i => (w i).eval η, ρ.free⟩ : Env M n) := by
    cases η; cases ρ; cases he; rfl
  exact eq ▸ pure_raise_sat_l φ _

variable {M : Structure.{u}} (hKP : M.Models KP)
local notation "I" => kp_pair_l hKP

def Nu_point_d {n : Nat} {κ : M.Domain} (φ : Formula 0 n)
    (r : Fin n → Nu_rep_m I κ) (o ξ : M.Domain) : Prop := ∃ w : Fin n → M.Domain,
  (∀ i, Rd_entry_d ξ (w i) (r i).graph) ∧
    Definitional.Semantics.satisfies Semantics.interpretation (⟨w, fun _ => o⟩ : Env M n) φ

def nu_parameter_env_l {n : Nat} {κ : M.Domain} (r : Fin n → Nu_rep_m I κ) (o : M.Domain) : Env M n :=
  ⟨fun i => (r i).graph, fun _ => o⟩

def nu_point_schema_m {n : Nat} (φ : Formula 0 n) (hφ : φ.FreeClosed) : UnarySchema n where
  code := closedₛ[nu_point_closed_l φ hφ _ _ (fun _ => rfl) rfl] nu_point_m φ (fun i => .bound i.succ) .newest

theorem nu_point_schema_sat_l {n : Nat} {κ : M.Domain} (φ : Formula 0 n) (hφ : φ.FreeClosed)
    (r : Fin n → Nu_rep_m I κ) (o ξ : M.Domain) :
    (nu_point_schema_m φ hφ).denote (nu_parameter_env_l hKP r o) ξ ↔ Nu_point_d hKP φ r o ξ := by
  simp only [nu_point_schema_m, schema_read]
  exact nu_point_sat_l hKP.1 _ _ _ _

def nu_witness_m {n d : Nat} (φ : Formula 0 (n+1)) (F : Fin n → Term d) (ξ x : Term d) : Formula 1 d :=
  st_bind_m n (fun _ p w => .conj
    (st_conj_m (fun i => rd_entry0_m (ξ.bind p) (w i) ((F i).bind p)))
    ((pure_raise_m φ).bind (Fin.cases (x.bind p) w)))

theorem nu_witness_closed_l {n d : Nat} (φ : Formula 0 (n+1)) (hφ : φ.FreeClosed)
    (F : Fin n → Term d) (ξ x : Term d) (hF : ∀ i, (F i).freeSupport = [])
    (hξ : ξ.freeSupport = []) (hx : x.freeSupport = []) : (nu_witness_m φ F ξ x).FreeClosed := by
  apply st_bind_closed_l
  intro b p w hp hw
  have closed (a : Term d) (ha : a.freeSupport = []) : (a.bind p).freeSupport = [] :=
    (Definitional.Term.freeSupport_bind_of_closed p hp a).trans ha
  exact ⟨st_conj_closed_l _ (fun i => rd_entry0_m_freeClosed _ _ _ (closed ξ hξ) (hw i) (closed _ (hF i))),
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ (Fin.cases (closed x hx) hw) _).mpr (pure_raise_closed_l φ hφ)⟩

include hKP in
theorem nu_witness_sat_l {n d : Nat} (ρ : Env M d) (φ : Formula 0 (n+1))
    (F : Fin n → Term d) (ξ x : Term d) :
    Formula.satisfies ρ (nu_witness_m φ F ξ x) ↔ ∃ w : Fin n → M.Domain,
      (∀ i, Rd_entry_d (ξ.eval ρ) (w i) ((F i).eval ρ)) ∧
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
  refine and_congr (forall_congr' fun i => (rd_entry0_sat_l hKP.1 η _ _ _).trans (by rw [pull, pull])) ?_
  have eq : Definitional.Env.substitute η (Fin.cases (x.bind p) w) =
      (⟨Fin.cases (x.eval ρ) (fun i => (w i).eval η), ρ.free⟩ : Env M (n+1)) := by
    have hb : (Definitional.Env.substitute η (Fin.cases (x.bind p) w)).bound =
        Fin.cases (x.eval ρ) (fun i => (w i).eval η) := funext (Fin.cases (pull x) (fun _ => rfl))
    exact (congrArg (fun b => (⟨b, η.free⟩ : Env M (n+1))) hb).trans
      (congrArg (fun f => (⟨Fin.cases (x.eval ρ) (fun i => (w i).eval η), f⟩ : Env M (n+1))) he)
  exact eq ▸ pure_raise_sat_l φ _

def nu_witness_schema_m {n : Nat} (φ : Formula 0 (n+1)) (hφ : φ.FreeClosed) : BinarySchema n where
  code := closedₛ[nu_witness_closed_l φ hφ _ _ _ (fun _ => rfl) rfl rfl] nu_witness_m φ (fun i => .bound i.succ.succ) (.bound 1) .newest

theorem nu_witness_schema_sat_l {n : Nat} {κ : M.Domain} (φ : Formula 0 (n+1)) (hφ : φ.FreeClosed)
    (r : Fin n → Nu_rep_m I κ) (o ξ x : M.Domain) :
    (nu_witness_schema_m φ hφ).denote (nu_parameter_env_l hKP r o) ξ x ↔ ∃ w : Fin n → M.Domain,
      (∀ i, Rd_entry_d ξ (w i) (r i).graph) ∧
        Definitional.Semantics.satisfies Semantics.interpretation (⟨Fin.cases x w, fun _ => o⟩ : Env M (n+1)) φ := by
  simp only [nu_witness_schema_m, schema_read]
  exact nu_witness_sat_l hKP _ _ _ _ _

end YesMetaZFC.SetTheory.LargeCardinal

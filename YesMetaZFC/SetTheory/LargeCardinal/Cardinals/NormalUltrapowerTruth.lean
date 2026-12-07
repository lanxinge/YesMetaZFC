import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapower
import YesMetaZFC.Model.SetTheory.EM.StandardTerm
import YesMetaZFC.SetTheory.Definitional.Project.PureLift
import YesMetaZFC.SetTheory.CollectionChoice

section _merged_0_NormalUltrapowerFormula
/-! # 普通超幂代表的实际地面真值公式

有限个原代表图值由量词逐个绑定，随后直接代入给定的原 AST。
真值集合由分离形成，存在见证由地面 Collection 与 Choice 收集。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u

noncomputable def nu_point_m {n d : Nat} (φ : Formula 0 n) (F : Fin n → Term d) (ξ : Term d) : Formula 1 d :=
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
local_alias "I" => kp_pair_l hKP

noncomputable def Nu_point_d {n : Nat} {κ : M.Domain} (φ : Formula 0 n)
    (r : Fin n → Nu_rep_m I κ) (o ξ : M.Domain) : Prop := ∃ w : Fin n → M.Domain,
  (∀ i, Rd_entry_d ξ (w i) (r i).graph) ∧
    Definitional.Semantics.satisfies Semantics.interpretation (⟨w, fun _ => o⟩ : Env M n) φ

noncomputable def nu_parameter_env_l {n : Nat} {κ : M.Domain} (r : Fin n → Nu_rep_m I κ) (o : M.Domain) : Env M n :=
  ⟨fun i => (r i).graph, fun _ => o⟩

noncomputable def nu_point_schema_m {n : Nat} (φ : Formula 0 n) (hφ : φ.FreeClosed) : UnarySchema n where
  code := closedₛ[nu_point_closed_l φ hφ _ _ (fun _ => rfl) rfl] nu_point_m φ (fun i => .bound i.succ) .newest

theorem nu_point_schema_sat_l {n : Nat} {κ : M.Domain} (φ : Formula 0 n) (hφ : φ.FreeClosed)
    (r : Fin n → Nu_rep_m I κ) (o ξ : M.Domain) :
    (nu_point_schema_m φ hφ).denote (nu_parameter_env_l hKP r o) ξ ↔ Nu_point_d hKP φ r o ξ := by
  simp only [nu_point_schema_m, schema_read]
  exact nu_point_sat_l hKP.1 _ _ _ _

noncomputable def nu_witness_m {n d : Nat} (φ : Formula 0 (n+1)) (F : Fin n → Term d) (ξ x : Term d) : Formula 1 d :=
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

noncomputable def nu_witness_schema_m {n : Nat} (φ : Formula 0 (n+1)) (hφ : φ.FreeClosed) : BinarySchema n where
  code := closedₛ[nu_witness_closed_l φ hφ _ _ _ (fun _ => rfl) rfl rfl] nu_witness_m φ (fun i => .bound i.succ.succ) (.bound 1) .newest

theorem nu_witness_schema_sat_l {n : Nat} {κ : M.Domain} (φ : Formula 0 (n+1)) (hφ : φ.FreeClosed)
    (r : Fin n → Nu_rep_m I κ) (o ξ x : M.Domain) :
    (nu_witness_schema_m φ hφ).denote (nu_parameter_env_l hKP r o) ξ x ↔ ∃ w : Fin n → M.Domain,
      (∀ i, Rd_entry_d ξ (w i) (r i).graph) ∧
        Definitional.Semantics.satisfies Semantics.interpretation (⟨Fin.cases x w, fun _ => o⟩ : Env M (n+1)) φ := by
  simp only [nu_witness_schema_m, schema_read]
  exact nu_witness_sat_l hKP _ _ _ _ _

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_NormalUltrapowerFormula

section _merged_1_NormalUltrapowerTruth
/-! # 原测度真值的布尔运算与实际见证图

二择只应用于地面分离得到的真值集合；存在量词的代表由内部收集选择构造，
在所给大集之外用固定点补全为 κ 域图。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "hKP" => ZF.modelsKP hZF
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 只在地面集合代数上要求超滤性质，适用于地面正规测度和真泛型谓词。 -/
structure Nu_filter_d (κ : M.Domain) (U : M.Domain → Prop) : Prop where
  bounds : ∀ A, U A → M.MemberSubset A κ
  top : U κ
  directed : ∀ A B, U A → U B → ∃ C, U C ∧ M.MemberSubset C A ∧ M.MemberSubset C B
  proper : ∀ A, U A → ∃ x, M.mem x A
  decides : ∀ A B, M.MemberSubset A κ → (∀ x, M.mem x B ↔ M.mem x κ ∧ ¬ M.mem x A) → U A ∨ U B

include hZF in
theorem nu_filter_l {κ U : M.Domain} (hU : FilterZF.Maximal_d (ℳ := M) κ U) :
    Nu_filter_d κ (fun A => M.mem A U) := by
  refine ⟨hU.1.1,hU.1.2.1,hU.1.2.2.2,hU.2.1,fun A B hA hB => ?_⟩
  obtain_dep ⟨P,hP⟩ := ZF.exists_powerSet hZF κ
  exact FilterZF.maximal_decides_d hKP hP hU hA hB

noncomputable def Nu_holds_d {n : Nat} {κ : M.Domain} (U : M.Domain → Prop) (φ : Formula 0 n)
    (r : Fin n → Nu_rep_m I κ) (o : M.Domain) : Prop :=
  ∃ A, U A ∧ ∀ ξ, M.mem ξ A → Nu_point_d hKP φ r o ξ

theorem nu_point_decode_l {n : Nat} {κ : M.Domain} (φ : Formula 0 n)
    (r : Fin n → Nu_rep_m I κ) (o ξ : M.Domain) (w : Fin n → M.Domain)
    (hw : ∀ i, Rd_entry_d ξ (w i) (r i).graph) : Nu_point_d hKP φ r o ξ ↔
      Definitional.Semantics.satisfies Semantics.interpretation (⟨w, fun _ => o⟩ : Env M n) φ := by
  constructor
  · rintro ⟨v, hv, ht⟩
    exact (funext fun i => (r i).function.2 ξ (v i) (w i) (hv i) (hw i)) ▸ ht
  · exact fun ht => ⟨w, hw, ht⟩

theorem nu_values_total_l {n : Nat} {κ ξ : M.Domain} (r : Fin n → Nu_rep_m I κ) (hξ : M.mem ξ κ) :
    ∃ w : Fin n → M.Domain, ∀ i, Rd_entry_d ξ (w i) (r i).graph :=
  wt_collect_l (fun i => (r i).total_l I hξ)

theorem nu_point_neg_l {n : Nat} {κ ξ : M.Domain} (φ : Formula 0 n)
    (r : Fin n → Nu_rep_m I κ) (o : M.Domain) (hξ : M.mem ξ κ) :
    Nu_point_d hKP (.neg φ) r o ξ ↔ ¬ Nu_point_d hKP φ r o ξ := by
  obtain_dep ⟨w, hw⟩ := nu_values_total_l hZF r hξ
  exact (nu_point_decode_l hZF (.neg φ) r o ξ w hw).trans
    (not_congr (nu_point_decode_l hZF φ r o ξ w hw)).symm

variable {κ : M.Domain} {U : M.Domain → Prop} (hU : Nu_filter_d κ U)
include hU

theorem nu_holds_false_l {n : Nat} (r : Fin n → Nu_rep_m I κ) (o : M.Domain) :
    ¬ Nu_holds_d hZF U (.falsum : Formula 0 n) r o := by
  rintro ⟨A, hA, truth⟩
  obtain ⟨ξ, hξ⟩ := hU.proper A hA
  obtain_dep ⟨_, _, h⟩ := truth ξ hξ
  exact h

theorem nu_holds_true_l {n : Nat} (r : Fin n → Nu_rep_m I κ) (o : M.Domain) :
    Nu_holds_d hZF U (.truth : Formula 0 n) r o :=
  ⟨κ, hU.top, fun _ hξ => (nu_values_total_l hZF r hξ).imp fun _ hw => ⟨hw, True.intro⟩⟩

theorem nu_holds_and_l {n : Nat} (φ ψ : Formula 0 n) (r : Fin n → Nu_rep_m I κ) (o : M.Domain) :
    Nu_holds_d hZF U (.conj φ ψ) r o ↔ Nu_holds_d hZF U φ r o ∧ Nu_holds_d hZF U ψ r o := by
  constructor
  · rintro ⟨A, hA, truth⟩
    exact ⟨⟨A, hA, fun ξ hξ => (truth ξ hξ).elim fun w hw => ⟨w, hw.1, hw.2.1⟩⟩,
      ⟨A, hA, fun ξ hξ => (truth ξ hξ).elim fun w hw => ⟨w, hw.1, hw.2.2⟩⟩⟩
  · rintro ⟨⟨A, hA, ta⟩, ⟨B, hB, tb⟩⟩
    obtain_dep ⟨C, hC, ca, cb⟩ := hU.directed A B hA hB
    refine ⟨C, hC, fun ξ hξ => ?_⟩
    obtain_dep ⟨w, hw, hφ⟩ := ta ξ (ca ξ hξ)
    exact ⟨w, hw, hφ, (nu_point_decode_l hZF ψ r o ξ w hw).mp (tb ξ (cb ξ hξ))⟩

theorem nu_holds_neg_l {n : Nat} (φ : Formula 0 n) (hφ : φ.FreeClosed)
    (r : Fin n → Nu_rep_m I κ) (o : M.Domain) :
    Nu_holds_d hZF U (.neg φ) r o ↔ ¬ Nu_holds_d hZF U φ r o := by
  constructor
  · rintro ⟨A, hA, ta⟩ ⟨B, hB, tb⟩
    obtain_dep ⟨C, hC, ca, cb⟩ := hU.directed A B hA hB
    obtain ⟨ξ, hξ⟩ := hU.proper C hC
    exact (nu_point_neg_l hZF φ r o (hU.bounds C hC ξ hξ)).mp (ta ξ (ca ξ hξ)) (tb ξ (cb ξ hξ))
  · intro no
    obtain_dep ⟨A, ha⟩ := ZF.separation_exists_d hZF (nu_point_schema_m φ hφ) (nu_parameter_env_l hKP r o) κ
    have spec ξ : M.mem ξ A ↔ M.mem ξ κ ∧ Nu_point_d hKP φ r o ξ :=
      (ha ξ).trans (and_congr_right fun _ => nu_point_schema_sat_l hKP φ hφ r o ξ)
    obtain_dep ⟨B, hb⟩ := KP.difference_exists_d hKP A κ
    rcases hU.decides A B (fun ξ h => ((spec ξ).mp h).1) hb with hA | hB
    · exact (no ⟨A, hA, fun ξ hξ => ((spec ξ).mp hξ).2⟩).elim
    · exact ⟨B, hB, fun ξ hξ => (nu_point_neg_l hZF φ r o (hU.bounds B hB ξ hξ)).mpr
        (fun ht => ((hb ξ).mp hξ).2 ((spec ξ).mpr ⟨hU.bounds B hB ξ hξ, ht⟩))⟩

omit hU in
/-- 大集外补默认点，内部收集选择给整个 κ 上的真实代表图。 -/
theorem nu_witness_function_l (hZFC : M.Models ZFC) {n : Nat} (φ : Formula 0 (n+1)) (hφ : φ.FreeClosed)
    (r : Fin n → Nu_rep_m I κ) (o A : M.Domain)
    (truth : ∀ ξ, M.mem ξ A → Nu_point_d hKP (.existsE φ) r o ξ) :
    ∃ s : Nu_rep_m I κ, ∀ ξ x, M.mem ξ A → Rd_entry_d ξ x s.graph →
      ∃ w : Fin n → M.Domain, (∀ i, Rd_entry_d ξ (w i) (r i).graph) ∧
        Definitional.Semantics.satisfies Semantics.interpretation (⟨Fin.cases x w, fun _ => o⟩ : Env M (n+1)) φ := by
  let ψ : BinarySchema (n+2) := {
    code := closedₛ[⟨⟨⟨rfl, rfl⟩, nu_witness_closed_l φ hφ _ _ _ (fun _ => rfl) rfl rfl⟩,
      ⟨⟨rfl, rfl⟩, by simp -implicitDefEqProofs⟩⟩] .disj
      (.conj (.mem (.bound 1) (.bound 2)) (nu_witness_m φ (fun i => .bound i.succ.succ.succ.succ) (.bound 1) .newest))
      (.conj (.neg (.mem (.bound 1) (.bound 2))) (Formula.extensionalEq .newest (.bound 3))) }
  let ρ : Env M (n+2) := ⟨Fin.cases A (Fin.cases o (fun i => (r i).graph)), fun _ => o⟩
  have read ξ x : ψ.denote ρ ξ x ↔ (M.mem ξ A ∧ ∃ w : Fin n → M.Domain,
      (∀ i, Rd_entry_d ξ (w i) (r i).graph) ∧
      Definitional.Semantics.satisfies Semantics.interpretation (⟨Fin.cases x w, fun _ => o⟩ : Env M (n+1)) φ) ∨
      (¬M.mem ξ A ∧ x = o) := by
    simp only [ψ, schema_eval, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, nu_witness_sat_l hKP, Formula.satisfies_neg_iff,
      Formula.satisfies_extensionalEq_iff_eq hZF.1]
    rfl
  obtain_dep ⟨B, f, hf, spec⟩ := ZFC.collect_choice_l I hZFC ψ ρ κ (fun ξ _ => by
    by_cases hξ : M.mem ξ A
    · obtain_dep ⟨w, hw, x, hx⟩ := truth ξ hξ
      refine ⟨x, (read ξ x).mpr (.inl ⟨hξ, w, hw, ?_⟩)⟩
      have eq : (⟨w, fun _ => o⟩ : Env M n).push x = (⟨Fin.cases x w, fun _ => o⟩ : Env M (n+1)) := by
        apply congrArg (fun b => (⟨b, fun _ => o⟩ : Env M (n+1)))
        exact funext (Fin.cases rfl (fun _ => rfl))
      exact eq ▸ hx
    · exact ⟨o, (read ξ o).mpr (.inr ⟨hξ, rfl⟩)⟩)
  exact ⟨⟨f, hf.1, hf.2.1⟩, fun ξ x hξ h => ((read ξ x).mp (spec ξ x h)).elim And.right (fun h => (h.1 hξ).elim)⟩

theorem nu_holds_exists_l (hZFC : M.Models ZFC) {n : Nat} (φ : Formula 0 (n+1)) (hφ : φ.FreeClosed)
    (r : Fin n → Nu_rep_m I κ) (o : M.Domain) :
    Nu_holds_d hZF U (.existsE φ) r o ↔ ∃ s : Nu_rep_m I κ, Nu_holds_d hZF U φ (Fin.cases s r) o := by
  constructor
  · rintro ⟨A, hA, truth⟩
    obtain_dep ⟨s, values⟩ := nu_witness_function_l hZF hZFC φ hφ r o A truth
    refine ⟨s, A, hA, fun ξ hξ => ?_⟩
    obtain_dep ⟨x, hx⟩ := s.total_l I (hU.bounds A hA ξ hξ)
    obtain_dep ⟨w, hw, ht⟩ := values ξ x hξ hx
    exact ⟨Fin.cases x w, Fin.cases hx hw, ht⟩
  · rintro ⟨s, A, hA, truth⟩
    refine ⟨A, hA, fun ξ hξ => ?_⟩
    obtain_dep ⟨w, hw, ht⟩ := truth ξ hξ
    refine ⟨fun i => w i.succ, fun i => hw i.succ, w 0, ?_⟩
    have eq : (⟨fun i => w i.succ, fun _ => o⟩ : Env M n).push (w 0) = (⟨w, fun _ => o⟩ : Env M (n+1)) := by
      apply congrArg (fun b => (⟨b, fun _ => o⟩ : Env M (n+1)))
      exact funext (Fin.cases rfl (fun _ => rfl))
    exact eq.symm ▸ ht

omit hU in
theorem nu_holds_equiv_l {n : Nat} (φ ψ : Formula 0 n) (r : Fin n → Nu_rep_m I κ) (o : M.Domain)
    (same : ∀ w : Fin n → M.Domain,
      Definitional.Semantics.satisfies Semantics.interpretation (⟨w, fun _ => o⟩ : Env M n) φ ↔
      Definitional.Semantics.satisfies Semantics.interpretation (⟨w, fun _ => o⟩ : Env M n) ψ) :
    Nu_holds_d hZF U φ r o ↔ Nu_holds_d hZF U ψ r o := by
  have change {φ ψ : Formula 0 n} (same : ∀ w : Fin n → M.Domain,
      Definitional.Semantics.satisfies Semantics.interpretation (⟨w, fun _ => o⟩ : Env M n) φ →
      Definitional.Semantics.satisfies Semantics.interpretation (⟨w, fun _ => o⟩ : Env M n) ψ)
      (h : Nu_holds_d hZF U φ r o) : Nu_holds_d hZF U ψ r o := by
    obtain_dep ⟨a, ha, truth⟩ := h
    exact ⟨a, ha, fun z hz => (truth z hz).elim fun w hw => ⟨w, hw.1, same w hw.2⟩⟩
  exact ⟨change (fun w => (same w).mp), change (fun w => (same w).mpr)⟩



theorem nu_holds_or_l {n : Nat} (φ ψ : Formula 0 n) (hφ : φ.FreeClosed) (hψ : ψ.FreeClosed)
    (r : Fin n → Nu_rep_m I κ) (o : M.Domain) :
    Nu_holds_d hZF U (.disj φ ψ) r o ↔ Nu_holds_d hZF U φ r o ∨ Nu_holds_d hZF U ψ r o := by
  have dm (P Q : Prop) : (P ∨ Q) ↔ ¬ (¬ P ∧ ¬ Q) :=
    ⟨fun h hn => h.elim hn.1 hn.2, fun h => Classical.byContradiction
      (fun no => h ⟨fun hp => no (Or.inl hp), fun hq => no (Or.inr hq)⟩)⟩
  rw [nu_holds_equiv_l hZF (.disj φ ψ) (.neg (.conj (.neg φ) (.neg ψ))) r o (fun _ => dm _ _),
    nu_holds_neg_l hZF hU (.conj (.neg φ) (.neg ψ)) ⟨hφ, hψ⟩,
    nu_holds_and_l hZF hU,
    nu_holds_neg_l hZF hU φ hφ,
    nu_holds_neg_l hZF hU ψ hψ]
  exact (dm _ _).symm

theorem nu_holds_imp_l {n : Nat} (φ ψ : Formula 0 n) (hφ : φ.FreeClosed) (hψ : ψ.FreeClosed)
    (r : Fin n → Nu_rep_m I κ) (o : M.Domain) :
    Nu_holds_d hZF U (.imp φ ψ) r o ↔ (Nu_holds_d hZF U φ r o → Nu_holds_d hZF U ψ r o) := by
  have dm (P Q : Prop) : (P → Q) ↔ ¬ (P ∧ ¬ Q) :=
    ⟨fun h hn => hn.2 (h hn.1), fun h hp => Classical.byContradiction (fun hn => h ⟨hp, hn⟩)⟩
  rw [nu_holds_equiv_l hZF (.imp φ ψ) (.neg (.conj φ (.neg ψ))) r o (fun _ => dm _ _),
    nu_holds_neg_l hZF hU (.conj φ (.neg ψ)) ⟨hφ, hψ⟩,
    nu_holds_and_l hZF hU,
    nu_holds_neg_l hZF hU ψ hψ]
  exact (dm _ _).symm

theorem nu_holds_iff_l {n : Nat} (φ ψ : Formula 0 n) (hφ : φ.FreeClosed) (hψ : ψ.FreeClosed)
    (r : Fin n → Nu_rep_m I κ) (o : M.Domain) :
    Nu_holds_d hZF U (.iff φ ψ) r o ↔ (Nu_holds_d hZF U φ r o ↔ Nu_holds_d hZF U ψ r o) := by
  rw [nu_holds_equiv_l hZF (.iff φ ψ) (.conj (.imp φ ψ) (.imp ψ φ)) r o
    (fun _ => ⟨fun h => ⟨h.mp, h.mpr⟩, fun h => ⟨h.1, h.2⟩⟩), nu_holds_and_l hZF hU,
    nu_holds_imp_l hZF hU φ ψ hφ hψ,
    nu_holds_imp_l hZF hU ψ φ hψ hφ]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

theorem nu_holds_all_l (hZFC : M.Models ZFC) {n : Nat} (φ : Formula 0 (n+1)) (hφ : φ.FreeClosed)
    (r : Fin n → Nu_rep_m I κ) (o : M.Domain) :
    Nu_holds_d hZF U (.forallE φ) r o ↔ ∀ s : Nu_rep_m I κ, Nu_holds_d hZF U φ (Fin.cases s r) o := by
  have same (w : Fin n → M.Domain) :
      Definitional.Semantics.satisfies Semantics.interpretation (⟨w, fun _ => o⟩ : Env M n) (.forallE φ) ↔
      Definitional.Semantics.satisfies Semantics.interpretation (⟨w, fun _ => o⟩ : Env M n) (.neg (.existsE (.neg φ))) := by
    change (∀ x, _) ↔ ¬ ∃ x, ¬ _
    exact ⟨fun h ⟨x, hx⟩ => hx (h x), fun h x => Classical.byContradiction (fun hx => h ⟨x, hx⟩)⟩
  rw [nu_holds_equiv_l hZF _ _ r o same,
    nu_holds_neg_l hZF hU (.existsE (.neg φ)) hφ,
    nu_holds_exists_l hZF hU hZFC (.neg φ) hφ]
  simp only [not_exists, nu_holds_neg_l hZF hU φ hφ, Classical.not_not]

theorem nu_holds_mem_l {n : Nat} (r : Fin n → Nu_rep_m I κ) (o : M.Domain) (i j : Fin n) :
    Nu_holds_d hZF U (.mem (.bound i) (.bound j)) r o ↔ Nu_pred_atom_d I U M.mem (r i) (r j) := by
  constructor
  · rintro ⟨A, hA, truth⟩
    exact ⟨A, hA, fun ξ hξ => (truth ξ hξ).elim fun w hw => ⟨w i, w j, hw.1 i, hw.1 j, hw.2⟩⟩
  · rintro ⟨A, hA, truth⟩
    refine ⟨A, hA, fun ξ hξ => ?_⟩
    obtain_dep ⟨w, hw⟩ := nu_values_total_l hZF r (hU.bounds A hA ξ hξ)
    obtain_dep ⟨x, y, hx, hy, hxy⟩ := truth ξ hξ
    refine ⟨w, hw, ?_⟩
    change M.mem (w i) (w j)
    exact ((r i).function.2 ξ x (w i) hx (hw i)) ▸ ((r j).function.2 ξ y (w j) hy (hw j)) ▸ hxy

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_NormalUltrapowerTruth

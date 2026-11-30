import YesMetaZFC.Model.Forcing.Truth.PredicateSyntax

/-! # 从集合地面结构分离实际的力迫截面 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.Internal SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF) {c X D R : M.Domain}
local notation "I" => kp_pair_l (ZF.modelsKP Z)
variable (s : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X D R)
local notation "Sp" => smdl_structure_l I (R := R) (And.left (And.right (And.left s)))
local notation "N" => rt_model_l X (Exists.elim (And.left (And.right (And.left s))) (fun a ha => Nonempty.intro (Subtype.mk a ha)))

def pf_env_l {L : Structure.{u}} {n} (ρ : Env L n) (ω Q T z p : L.Domain) : Env L (n+5) :=
  fenv_l (ρ.push ω) Q T z p

theorem pf_scope_env_l {L : Structure.{u}} {n} (ρ : Env L n) (ω Q T z p x : L.Domain) :
    ((pf_env_l ρ ω Q T z p).push x).reindex pf_scope_l = pf_env_l (ρ.push x) ω Q T z p := by
  rw [Env.mk.injEq]
  exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))))),rfl⟩

/-- 关系结构的公式只在参数落入载体时读取。取分离公式时使用同一原载体和关系图。 -/
def Pf_read_d {n} (ω Q T z : (Sp).Domain) (φ : Formula 1 (n+5)) (ρ : Env Sp n) (p : M.Domain) : Prop :=
  let η : Env M (n+4) := (((image_env_l Subtype.val ρ).push ω.val).push Q.val).push T.val |>.push z.val
  Rr_truth_d I X R φ (η.push p).bound

theorem pf_read_l {n} (ω Q T z p : (Sp).Domain) {φ : Formula 1 (n+5)} (fc : φ.FreeClosed) (ρ : Env Sp n) :
    Pf_read_d Z s ω Q T z φ ρ p.val ↔ Formula.satisfies (pf_env_l ρ ω Q T z p) φ := by
  let η : Env M (n+4) := (((image_env_l Subtype.val ρ).push ω.val).push Q.val).push T.val |>.push z.val
  have eq : (η.push p.val).bound = fun i => ((pf_env_l ρ ω Q T z p).bound i).val :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))))
  unfold Pf_read_d
  change Rr_truth_d I X R φ (η.push p.val).bound ↔ _
  rw [eq]
  exact (rr_truth_native_l I (And.left (And.right (And.left s))) φ fc (pf_env_l ρ ω Q T z p).bound).trans
    (Formula.closed_env_l φ fc rfl)

theorem pf_read_defined_l {n} (ω Q T z : (Sp).Domain) {φ : Formula 1 (n+5)} (fc : φ.FreeClosed) (ρ : Env Sp n) :
    Defined_d M (Pf_read_d Z s ω Q T z φ ρ) := by
  let η : Env M (n+4) := (((image_env_l Subtype.val ρ).push ω.val).push Q.val).push T.val |>.push z.val
  let a : Fin (n+5) → Term (n+7) := Fin.cases .newest (fun i => .bound ⟨i.val+3,by omega⟩)
  let ψ : UnarySchema (n+6) := {
    code := closedₛ[rr_truth_closed_l _ fc _ _ a rfl rfl (Fin.cases rfl fun _ => rfl)] rr_truth_m (𝒞 := kpair_convention_l) φ (.bound 1) (.bound 2) a }
  refine ⟨n+6,ψ,(η.push R).push X,fun p => ?_⟩
  apply (UnarySchema.read_open _ _ ((η.push R).push X) p).trans
  refine (rr_truth_sat_l I (((η.push R).push X).push p) φ fc (.bound 1) (.bound 2) a).trans ?_
  have eq : (fun i => (a i).eval (((η.push R).push X).push p)) = (η.push p).bound :=
    funext (Fin.cases rfl fun _ => rfl)
  change Rr_truth_d I X R φ _ ↔ Rr_truth_d I X R φ _
  rw [eq]

theorem pf_pure_sat_l {n} (φ : Formula 1 n) (ρ : Env Sp n) :
    Formula.satisfies ρ (pf_pure_m φ) ↔ Formula.satisfies (⟨ρ.bound,ρ.free⟩ : Env N n) φ :=
  (spred_core_sat_l I (ZF.modelsKP Z) s _ _ ⟨ρ.bound,ρ.free⟩).trans (source_core_sat_l _ _)

theorem pf_neg_sat_l (xt : M.TransitiveSet X) {n} (ω Q T z p : (Sp).Domain)
    (φ : Formula 1 (n+5)) (ρ : Env Sp n) :
    Formula.satisfies (pf_env_l ρ ω Q T z p) (pf_neg_m φ) ↔
      ∀ q : (Sp).Domain, Below_d N Q T z q p → ¬ Formula.satisfies (pf_env_l ρ ω Q T z q) φ := by
  simp only [pf_neg_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,Formula.satisfies_neg_iff,
    pf_pure_sat_l Z s,below_sat_l N (rt_model_ext_l Z.1 xt _),Formula.satisfies_rename,
    pf_env_l,fenv_l,Env.reindex_push_unaryUnderOne]
  rfl

theorem pf_all_sat_l (xt : M.TransitiveSet X) {n} (ω Q T z p : (Sp).Domain)
    (φ : Formula 1 (n+6)) (ρ : Env Sp n) :
    Formula.satisfies (pf_env_l ρ ω Q T z p) (pf_all_m φ) ↔
      ∀ t : (Sp).Domain, Name_d N Q t → Formula.satisfies (pf_env_l (ρ.push t) ω Q T z p) φ := by
  simp only [pf_all_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,pf_pure_sat_l Z s,
    name_sat_l N (rt_model_ext_l Z.1 xt _),Formula.satisfies_rename,pf_scope_env_l]
  rfl

theorem pf_some_sat_l (xt : M.TransitiveSet X) {n} (ω Q T z p : (Sp).Domain)
    (φ : Formula 1 (n+6)) (ρ : Env Sp n) :
    Formula.satisfies (pf_env_l ρ ω Q T z p) (pf_some_m φ) ↔
      ∃ t : (Sp).Domain, Name_d N Q t ∧ Formula.satisfies (pf_env_l (ρ.push t) ω Q T z p) φ := by
  simp only [pf_some_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,pf_pure_sat_l Z s,
    name_sat_l N (rt_model_ext_l Z.1 xt _),Formula.satisfies_rename,pf_scope_env_l]
  rfl

theorem pf_tag_sat_l (xt : M.TransitiveSet X) {n} (ω Q T z p : (Sp).Domain)
    (t : Term n) (ρ : Env Sp n) :
    Formula.satisfies (pf_env_l ρ ω Q T z p) (pf_tag_m t) ↔ Wd_budget_d D ω.val (t.eval ρ).val p.val := by
  simp only [pf_tag_m,wd_budget_sat_l Z xt s,pf_env_l,Definitional.Term.eval_rename,fenv_param_l,
    Definitional.Term.eval_weaken]
  rfl

end YesMetaZFC.Model.Forcing.Internal

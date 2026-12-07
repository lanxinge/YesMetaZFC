import YesMetaZFC.Model.Forcing.Truth.PredicateSyntax

section _merged_0_PredicateRead
/-! # 从集合地面结构分离实际的力迫截面 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.Internal SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF) {c X D R : M.Domain}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable (s : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X D R)
local_alias "Sp" => smdl_structure_l I (R := R) (And.left (And.right (And.left s)))
local_alias "N" => rt_model_l X (Exists.elim (And.left (And.right (And.left s))) (fun a ha => Nonempty.intro (Subtype.mk a ha)))

noncomputable def pf_env_l {L : Structure.{u}} {n} (ρ : Env L n) (ω Q T z p : L.Domain) : Env L (n+5) :=
  fenv_l (ρ.push ω) Q T z p

theorem pf_scope_env_l {L : Structure.{u}} {n} (ρ : Env L n) (ω Q T z p x : L.Domain) :
    ((pf_env_l ρ ω Q T z p).push x).reindex pf_scope_l = pf_env_l (ρ.push x) ω Q T z p := by
  rw [Env.mk.injEq]
  exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))))),rfl⟩

/-- 关系结构的公式只在参数落入载体时读取。取分离公式时使用同一原载体和关系图。 -/
noncomputable def Pf_read_d {n} (ω Q T z : (Sp).Domain) (φ : Formula 1 (n+5)) (ρ : Env Sp n) (p : M.Domain) : Prop :=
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
end _merged_0_PredicateRead

section _merged_1_PredicateQuantifier
/-! # 同一外层泛型对局部名字量词的求值 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u v
variable {M : Structure.{u}} {Q T z : M.Domain} {G : M.Domain → Prop}

theorem pf_eval_congr_l {P S : M.Domain → Prop} {a : Prop}
    (g : Generic_d M Q T z G) (e : ∀ p, M.mem p Q → (P p ↔ S p)) (h : Eval_d M Q T z G P a) :
    Eval_d M Q T z G S a := by
  refine ⟨⟨fun p q hp hq hS => (e q hq.1).mp (h.1.1 p q hp hq ((e p hp).mpr hS)),?_⟩,?_⟩
  · intro p hp nz d
    exact (e p hp).mp (h.1.2 p hp nz (fun q hq => by
      obtain_dep ⟨r,hr,rs⟩ := d q hq
      exact ⟨r,hr,(e r hr.1).mpr rs⟩))
  · exact (exists_congr fun p => and_congr_right fun gp => (e p (g.proper p gp).1).symm).trans h.2

theorem pf_defined_guard_l (Z : M.Models ZF) {P S : M.Domain → Prop} (h : Defined_d M P)
    (e : ∀ p, M.mem p Q → (P p ↔ S p)) : Defined_d M (fun p => M.mem p Q ∧ S p) := by
  obtain_dep ⟨D,ds⟩ := defined_set_l M Z h Q
  let φ : UnarySchema 1 := {code := .mem 0 1}
  exact ⟨1,φ,⟨fun _ => D,fun _ => D⟩,fun p => (ds p).trans (and_congr_right (e p))⟩

/-- 量词可以遍历局部名字。决定集与反例集只需在实际偏序上有地面分离公式。 -/
theorem pf_eval_all_l (O : Cond_order_d M Q T z) (Z : M.Models ZF) (g : Generic_d M Q T z G)
    {K : Type v} {P : K → M.Domain → Prop} {A : K → Prop}
    (defAll : Defined_d M (fun p => M.mem p Q ∧ ∀ x, P x p))
    (defCounter : Defined_d M (fun p => M.mem p Q ∧ ∃ x, Neg_d M Q T z (P x) p))
    (h : ∀ x, Eval_d M Q T z G (P x) (A x)) : Eval_d M Q T z G (fun p => ∀ x, P x p) (∀ x, A x) := by
  refine ⟨⟨fun p q hp hq a x => (h x).1.1 p q hp hq (a x),?_⟩,?_⟩
  · intro p hp nz d x
    exact (h x).1.2 p hp nz (fun q hq => (d q hq).elim fun r hr => ⟨r,hr.1,hr.2 x⟩)
  · constructor
    · rintro ⟨p,gp,all⟩ x
      exact (h x).2.mp ⟨p,gp,all x⟩
    · intro a
      apply Classical.byContradiction
      intro no
      obtain_dep ⟨p,gp,hn⟩ := (generic_decide_l O Z g defAll).elim
        (fun ⟨p,gp,hp⟩ => False.elim (no ⟨p,gp,hp.2⟩)) id
      obtain_dep ⟨q,gq,_,x,counter⟩ := generic_pick_l Z g defCounter gp (by
        intro q hq
        apply Classical.byContradiction
        intro nd
        apply hn q hq
        refine ⟨hq.1,fun x => (h x).1.2 q hq.1 hq.2.1 ?_⟩
        intro r hr
        apply Classical.byContradiction
        intro nx
        exact nd ⟨r,hr,hr.1,x,fun s hs ps => nx ⟨s,hs,ps⟩⟩)
      obtain_dep ⟨r,gr,px⟩ := (h x).2.mpr (a x)
      obtain_dep ⟨s,gs,sq,sr⟩ := g.directed q r gq gr
      have hs := g.proper s gs
      exact counter s ⟨hs.1,hs.2,sq⟩ ((h x).1.1 r s (g.proper r gr).1 ⟨hs.1,hs.2,sr⟩ px)

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_PredicateQuantifier

section _merged_2_PredicateEvaluation
/-! # 带谓词名字商的全部外部有限公式真值 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.Internal SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF) {c X D R : M.Domain}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable (s : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X D R)
local_alias "Sp" => smdl_structure_l I (R := R) (And.left (And.right (And.left s)))
local_alias "N" => rt_model_l X (Exists.elim (And.left (And.right (And.left s))) (fun a ha => Nonempty.intro (Subtype.mk a ha)))
variable {Q T z : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) s.1.2.1).Domain} {G : M.Domain → Prop}

theorem pf_local_below_l (xt : M.TransitiveSet X) (ZN : (N).Models KP) (p q : (Sp).Domain) :
    Below_d N Q T z q p ↔ Below_d M Q.val T.val z.val q.val p.val := by
  have ei : Function.Injective (Subtype.val : (N).Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have ef (a : (N).Domain) y : M.mem y a.val ↔ ∃ b : (N).Domain, (N).mem b a ∧ b.val = y := by
    constructor
    · intro h
      exact ⟨⟨y,xt a.val a.property y h⟩,h,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ha
  exact and_congr Iff.rfl (and_congr (not_congr ei.eq_iff.symm)
    (image_entry_iff_l Subtype.val ei ef (KP.exists_pair ZN) Z.1 q p T))

variable (xt : M.TransitiveSet X) {ω : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) s.1.2.1).Domain}
variable (ZN : (rt_model_l X (s.1.2.1.elim fun a ha => ⟨⟨a,ha⟩⟩)).Models ZF)
  (O : Cond_order_d M Q.val T.val z.val)
  (ON : Cond_order_d (rt_model_l X (s.1.2.1.elim fun a ha => ⟨⟨a,ha⟩⟩)) Q T z)
  (g : Generic_d M Q.val T.val z.val G)
  (gN : Generic_d (rt_model_l X (s.1.2.1.elim fun a ha => ⟨⟨a,ha⟩⟩)) Q T z (G ∘ Subtype.val))
local_alias "E" => extension_l N ZN Q T z (G ∘ Subtype.val)

include xt ZN in
private theorem pf_neg_read_l {n} (φ : Formula 1 (n+5)) (fc : φ.FreeClosed) (ρ : Env Sp n)
    (p : M.Domain) (hp : M.mem p Q.val) : Pf_read_d Z s ω Q T z (pf_neg_m φ) ρ p ↔ Neg_d M Q.val T.val z.val (Pf_read_d Z s ω Q T z φ ρ) p := by
  let p₀ : (Sp).Domain := ⟨p,xt Q.val Q.property p hp⟩
  refine ((pf_read_l Z s ω Q T z p₀ (pf_neg_closed_l _ fc) ρ).trans
    (pf_neg_sat_l Z s xt ω Q T z p₀ φ ρ)).trans ⟨?_,?_⟩
  · intro h q hq hF
    let q₀ : (Sp).Domain := ⟨q,xt Q.val Q.property q hq.1⟩
    exact h q₀ ((pf_local_below_l Z s xt (ZF.modelsKP ZN) p₀ q₀).mpr hq)
      ((pf_read_l Z s ω Q T z q₀ fc ρ).mp hF)
  · intro h q hq hF
    exact h q.val ((pf_local_below_l Z s xt (ZF.modelsKP ZN) p₀ q).mp hq)
      ((pf_read_l Z s ω Q T z q fc ρ).mpr hF)

include xt ZN g in
private theorem pf_publish_l {P : (N).Domain → Prop} {P' : M.Domain → Prop} {a : Prop}
    (same : ∀ (p : (Sp).Domain), M.mem p.val Q.val → (P p ↔ P' p.val))
    (val : Eval_d N Q T z (G ∘ Subtype.val) P a) : Eval_d M Q.val T.val z.val G P' a := by
  let native (p : M.Domain) (hp : M.mem p Q.val) : (Sp).Domain := ⟨p,xt Q.val Q.property p hp⟩
  have read (p q : (Sp).Domain) := pf_local_below_l Z s (Q := Q) (T := T) (z := z) xt (ZF.modelsKP ZN) p q
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p q hp hq hh
    exact (same (native q hq.1) hq.1).mp (val.1.1 (native p hp) (native q hq.1) hp
      ((read (native p hp) (native q hq.1)).mpr hq) ((same (native p hp) hp).mpr hh))
  · intro p hp nz dense
    let p' := native p hp
    refine (same p' hp).mp (val.1.2 p' hp (fun e => nz (congrArg Subtype.val e)) ?_)
    intro q hq
    obtain_dep ⟨r,hr,hP⟩ := dense q.val ((read p' q).mp hq)
    let r' := native r hr.1
    exact ⟨r',(read q r').mpr hr,(same r' hr.1).mpr hP⟩
  · exact ⟨fun ⟨p,hp,h⟩ => val.2.mp ⟨native p (g.proper p hp).1,hp,
      (same (native p (g.proper p hp).1) (g.proper p hp).1).mpr h⟩,
      fun h => (val.2.mpr h).elim fun p hp => ⟨p.val,hp.1,(same p (g.proper p.val hp.1).1).mp hp.2⟩⟩

include xt ZN O g in
private theorem pf_eval_neg_l {n} {φ : Formula 1 (n+5)} (fc : φ.FreeClosed) (ρ : Env Sp n) {a : Prop}
    (h : Eval_d M Q.val T.val z.val G (Pf_read_d Z s ω Q T z φ ρ) a) : Eval_d M Q.val T.val z.val G (Pf_read_d Z s ω Q T z (pf_neg_m φ) ρ) (¬a) :=
  pf_eval_congr_l g (fun p hp => (pf_neg_read_l Z s xt ZN φ fc ρ p hp).symm)
    (eval_neg_l O Z g (pf_read_defined_l Z s ω Q T z fc ρ) h)

include xt g in
private theorem pf_eval_and_l {n} {φ ψ : Formula 1 (n+5)} (fc : φ.FreeClosed) (fd : ψ.FreeClosed)
    (ρ : Env Sp n) {a b : Prop} (h : Eval_d M Q.val T.val z.val G (Pf_read_d Z s ω Q T z φ ρ) a) (k : Eval_d M Q.val T.val z.val G (Pf_read_d Z s ω Q T z ψ ρ) b) :
    Eval_d M Q.val T.val z.val G (Pf_read_d Z s ω Q T z (.conj φ ψ) ρ) (a ∧ b) := by
  apply pf_eval_congr_l g _ (eval_conj_l g h k)
  intro p hp
  let p' : (Sp).Domain := ⟨p,xt Q.val Q.property p hp⟩
  exact (and_congr (pf_read_l Z s ω Q T z p' fc ρ) (pf_read_l Z s ω Q T z p' fd ρ)).trans
    ((Formula.satisfies_conj_iff _ _ _).symm.trans (pf_read_l Z s ω Q T z p' (φ := .conj φ ψ) ⟨fc,fd⟩ ρ).symm)

include xt ZN O g in
private theorem pf_eval_or_l {n} {φ ψ : Formula 1 (n+5)} (fc : φ.FreeClosed) (fd : ψ.FreeClosed)
    (ρ : Env Sp n) {a b : Prop} (h : Eval_d M Q.val T.val z.val G (Pf_read_d Z s ω Q T z φ ρ) a) (k : Eval_d M Q.val T.val z.val G (Pf_read_d Z s ω Q T z ψ ρ) b) :
    Eval_d M Q.val T.val z.val G (Pf_read_d Z s ω Q T z (pf_or_m φ ψ) ρ) (a ∨ b) := by
  have ha := pf_eval_neg_l Z s xt ZN O g fc ρ h
  have hb := pf_eval_neg_l Z s xt ZN O g fd ρ k
  have f := pf_neg_closed_l _ fc
  have d := pf_neg_closed_l _ fd
  have h := pf_eval_and_l Z s xt g f d ρ ha hb
  exact eval_congr_l (pf_eval_neg_l Z s xt ZN O g (φ := .conj (pf_neg_m φ) (pf_neg_m ψ)) ⟨f,d⟩ ρ h) (by
    classical
    simp only [not_and,Classical.not_not]
    exact Classical.or_iff_not_imp_left.symm)

include xt ZN O g in
private theorem pf_eval_imp_l {n} {φ ψ : Formula 1 (n+5)} (fc : φ.FreeClosed) (fd : ψ.FreeClosed)
    (ρ : Env Sp n) {a b : Prop} (h : Eval_d M Q.val T.val z.val G (Pf_read_d Z s ω Q T z φ ρ) a) (k : Eval_d M Q.val T.val z.val G (Pf_read_d Z s ω Q T z ψ ρ) b) :
    Eval_d M Q.val T.val z.val G (Pf_read_d Z s ω Q T z (pf_imp_m φ ψ) ρ) (a → b) := by
  have d := pf_neg_closed_l _ fd
  exact eval_congr_l (pf_eval_neg_l Z s xt ZN O g (φ := .conj φ (pf_neg_m ψ)) ⟨fc,d⟩ ρ
    (pf_eval_and_l Z s xt g fc d ρ h (pf_eval_neg_l Z s xt ZN O g fd ρ k))) (by
    classical
    exact ⟨fun h ha => Classical.byContradiction (fun no => h ⟨ha,no⟩),fun h ⟨ha,hb⟩ => hb (h ha)⟩)

include xt ZN O g in
private theorem pf_eval_quantifier_l {n} {φ : Formula 1 (n+6)} (fc : φ.FreeClosed) (ρ : Env Sp n)
    (a : (E).Domain → Prop)
    (h : ∀ t x, Qval_d N Q T z (G ∘ Subtype.val) t x → Eval_d M Q.val T.val z.val G (Pf_read_d Z s ω Q T z φ (ρ.push t)) (a x)) :
    Eval_d M Q.val T.val z.val G (Pf_read_d Z s ω Q T z (pf_all_m φ) ρ) (∀ x, a x) := by
  let K := {t : (Sp).Domain // Name_d N Q t}
  have spec p (hp : M.mem p Q.val) : Pf_read_d Z s ω Q T z (pf_all_m φ) ρ p ↔ ∀ t : K, Pf_read_d Z s ω Q T z φ (ρ.push t.val) p := by
    let p' : (Sp).Domain := ⟨p,xt Q.val Q.property p hp⟩
    refine ((pf_read_l Z s ω Q T z p' (pf_all_closed_l _ fc) ρ).trans
      (pf_all_sat_l Z s xt ω Q T z p' φ ρ)).trans ⟨?_,?_⟩
    · exact fun h t => (pf_read_l Z s ω Q T z p' fc (ρ.push t.val)).mpr (h t.val t.property)
    · exact fun h t ht => (pf_read_l Z s ω Q T z p' fc (ρ.push t)).mp (h ⟨t,ht⟩)
  have counter p (hp : M.mem p Q.val) :
      Pf_read_d Z s ω Q T z (pf_some_m (pf_neg_m φ)) ρ p ↔ ∃ t : K, Neg_d M Q.val T.val z.val (Pf_read_d Z s ω Q T z φ (ρ.push t.val)) p := by
    let p' : (Sp).Domain := ⟨p,xt Q.val Q.property p hp⟩
    have cn := pf_neg_closed_l _ fc
    refine ((pf_read_l Z s ω Q T z p' (pf_some_closed_l _ cn) ρ).trans
      (pf_some_sat_l Z s xt ω Q T z p' (pf_neg_m φ) ρ)).trans ⟨?_,?_⟩
    · rintro ⟨t,nt,ht⟩
      exact ⟨⟨t,nt⟩,(pf_neg_read_l Z s xt ZN φ fc (ρ.push t) p hp).mp ((pf_read_l Z s ω Q T z p' cn (ρ.push t)).mpr ht)⟩
    · rintro ⟨t,ht⟩
      exact ⟨t.val,t.property,(pf_read_l Z s ω Q T z p' cn (ρ.push t.val)).mp
        ((pf_neg_read_l Z s xt ZN φ fc (ρ.push t.val) p hp).mpr ht)⟩
  have defAll := pf_defined_guard_l Z (pf_read_defined_l Z s ω Q T z (pf_all_closed_l _ fc) ρ) spec
  have defCounter := pf_defined_guard_l Z (pf_read_defined_l Z s ω Q T z (pf_some_closed_l _ (pf_neg_closed_l _ fc)) ρ) counter
  have e (t : K) : Eval_d M Q.val T.val z.val G (Pf_read_d Z s ω Q T z φ (ρ.push t.val)) (∀ x, Qval_d N Q T z (G ∘ Subtype.val) t.val x → a x) := by
    obtain_dep ⟨x,tx⟩ := @name_value_l N Q T z (G ∘ Subtype.val) t.val t.property
    exact eval_congr_l (h t.val x tx) ⟨fun hx y ty => qval_unique_l tx ty ▸ hx,fun h => h x tx⟩
  have vals := pf_eval_congr_l g (fun p hp => (spec p hp).symm) (pf_eval_all_l O Z g defAll defCounter e)
  exact eval_congr_l vals ⟨fun h x => (value_name_l x).elim fun t ht => h ⟨t,ht.1⟩ x ht.2,fun h _ x _ => h x⟩

include xt ZN ON g gN in
private theorem pf_eval_mem0_l {n} (t v : Term n) (ct : t.freeSupport = []) (cv : v.freeSupport = [])
    (ρ : Env Sp n) (η : Env E n) (hρ : Env_val_d ZN ⟨ρ.bound,ρ.free⟩ η) :
    Eval_d M Q.val T.val z.val G (Pf_read_d Z s ω Q T z (pf_pure_m (mem_code_m t.weaken v.weaken)) ρ) ((E).mem (t.eval η) (v.eval η)) := by
  have hc := pf_pure_closed_l _ (mem_code_m_freeClosed t.weaken v.weaken (by simpa using ct) (by simpa using cv))
  let ρ₀ : Env N n := ⟨ρ.bound,ρ.free⟩
  refine pf_publish_l Z s xt ZN g (P := fun p => Mem_force_d N Q T z p (t.eval ρ₀) (v.eval ρ₀)) ?_
    ⟨regular_mem_l ON _ _,qval_mem_forcing_l ON ZN gN (hρ t) (hρ v)⟩
  intro p hp
  refine ((pf_read_l Z s ω Q T z p hc ρ).trans ((pf_pure_sat_l Z s _ _).trans ?_)).symm
  change Code_d N Q T z (mem_code_m t.weaken v.weaken) (ρ₀.push ω) p ↔ _
  refine (code_mem_l N ZN.1 Q T z t.weaken v.weaken (ρ₀.push ω) p).trans ?_
  cases t <;> cases v <;> exact Iff.rfl

include xt ZN ON g gN in
private theorem pf_eval_equal_l {n} (t v : Term n) (ct : t.freeSupport = []) (cv : v.freeSupport = [])
    (ρ : Env Sp n) (η : Env E n) (hρ : Env_val_d ZN ⟨ρ.bound,ρ.free⟩ η) :
    Eval_d M Q.val T.val z.val G (Pf_read_d Z s ω Q T z (pf_pure_m (eq_code_m t.weaken v.weaken)) ρ) (t.eval η = v.eval η) := by
  have hc := pf_pure_closed_l _ (eq_code_m_freeClosed t.weaken v.weaken (by simpa using ct) (by simpa using cv))
  let ρ₀ : Env N n := ⟨ρ.bound,ρ.free⟩
  refine pf_publish_l Z s xt ZN g (P := fun p => Eq_force_d N Q T z p (t.eval ρ₀) (v.eval ρ₀)) ?_
    ⟨regular_eq_l ON ZN (qval_name_l (hρ t)) (qval_name_l (hρ v)),qval_eq_l ON ZN gN (hρ t) (hρ v)⟩
  intro p hp
  refine ((pf_read_l Z s ω Q T z p hc ρ).trans ((pf_pure_sat_l Z s _ _).trans ?_)).symm
  change Code_d N Q T z (eq_code_m t.weaken v.weaken) (ρ₀.push ω) p ↔ _
  refine (code_eq_l N ZN.1 Q T z t.weaken v.weaken (ρ₀.push ω) p).trans ?_
  cases t <;> cases v <;> exact Iff.rfl

include xt ZN O g in
private theorem pf_eval_tag_l (U : (E).Domain → Prop)
    (down : ∀ t : (Sp).Domain, Name_d N Q t → Lower_d M Q.val T.val z.val (Wd_budget_d D ω.val t.val))
    (truth : ∀ t x, Qval_d N Q T z (G ∘ Subtype.val) t x → ((∃ p, G p ∧ Wd_budget_d D ω.val t.val p) ↔ U x))
    {n} (t : Term n) (ct : t.freeSupport = []) (ρ : Env Sp n) (η : Env E n) (hρ : Env_val_d ZN ⟨ρ.bound,ρ.free⟩ η) :
    Eval_d M Q.val T.val z.val G (Pf_read_d Z s ω Q T z (pf_neg_m (pf_neg_m (pf_tag_m t))) ρ) (U (t.eval η)) := by
  let C := pf_tag_m t
  have fc := pf_tag_closed_l t ct
  have read p (hp : M.mem p Q.val) : Pf_read_d Z s ω Q T z C ρ p ↔ Wd_budget_d D ω.val (t.eval ρ).val p := by
    let p' : (Sp).Domain := ⟨p,xt Q.val Q.property p hp⟩
    exact (pf_read_l Z s ω Q T z p' fc ρ).trans (pf_tag_sat_l Z s xt ω Q T z p' t ρ)
  have lower : Lower_d M Q.val T.val z.val (Pf_read_d Z s ω Q T z C ρ) := fun p q hp hq f => (read q hq.1).mpr
    (down _ (qval_name_l (hρ t)) p q hp hq ((read p hp).mp f))
  have first : Eval_d M Q.val T.val z.val G (Neg_d M Q.val T.val z.val (Pf_read_d Z s ω Q T z C ρ)) (¬ U (t.eval η)) :=
    ⟨regular_neg_l O lower,(generic_neg_l O Z g (pf_read_defined_l Z s ω Q T z fc ρ) lower).trans
      (not_congr ((exists_congr fun p => and_congr_right fun gp => read p (g.proper p gp).1).trans (truth _ _ (hρ t))))⟩
  have next := pf_eval_congr_l g (fun p hp => (pf_neg_read_l Z s xt ZN C fc ρ p hp).symm) first
  exact eval_congr_l (pf_eval_neg_l Z s xt ZN O g (pf_neg_closed_l _ fc) ρ next) Classical.not_not

include xt ZN O ON g gN in
/-- 决定集及量词反例集均在原地面中分离，实际滤子不必是带谓词结构的额外泛型。 -/
theorem pf_formula_eval_l (U : (E).Domain → Prop)
    (down : ∀ t : (Sp).Domain, Name_d N Q t → Lower_d M Q.val T.val z.val (Wd_budget_d D ω.val t.val))
    (truth : ∀ t x, Qval_d N Q T z (G ∘ Subtype.val) t x → ((∃ p, G p ∧ Wd_budget_d D ω.val t.val p) ↔ U x))
    {n} (φ : Pf_formula n) (fc : φ.FreeClosed) (ρ : Env Sp n) (η : Env (pf_expand_l E U) n)
    (hρ : Env_val_d ZN ⟨ρ.bound,ρ.free⟩ (⟨η.bound,η.free⟩ : Env E n)) :
    Eval_d M Q.val T.val z.val G (Pf_read_d Z s ω Q T z (pf_force_m φ) ρ) (Pf_sat_d η φ) := by
  induction φ <;> simp only [Definitional.Formula.FreeClosed] at fc
  case falsum =>
    refine pf_eval_congr_l g (P := fun _ => False) ?_ ⟨⟨fun _ _ _ _ h => h,fun p hp hz d => ?_⟩,?_⟩
    · intro p hp
      let q : (Sp).Domain := ⟨p,xt Q.val Q.property p hp⟩
      exact (pf_read_l Z s ω Q T z q (φ := .falsum) (by simp [Definitional.Formula.FreeClosed]) ρ).symm
    · exact (d p (below_refl_l O hp hz)).elim fun _ h => h.2
    · exact ⟨fun ⟨_,_,h⟩ => h,False.elim⟩
  case truth =>
    refine pf_eval_congr_l g (P := fun _ => True) ?_ ⟨⟨fun _ _ _ _ h => h,fun _ _ _ _ => trivial⟩,?_⟩
    · intro p hp
      let q : (Sp).Domain := ⟨p,xt Q.val Q.property p hp⟩
      exact (pf_read_l Z s ω Q T z q (φ := .truth) (by simp [Definitional.Formula.FreeClosed]) ρ).symm
    · exact ⟨fun _ => trivial,fun _ => g.inhabited.elim fun p gp => ⟨p,gp,trivial⟩⟩
  case mem t v =>
    change Eval_d M Q.val T.val z.val G (Pf_read_d Z s ω Q T z (pf_mem_m t v) ρ) _
    have A := pf_eval_mem0_l Z s (ω := ω) xt ZN ON g gN t v fc.1 fc.2 ρ ⟨η.bound,η.free⟩ hρ
    have B := pf_eval_equal_l Z s (ω := ω) xt ZN ON g gN t v fc.1 fc.2 ρ ⟨η.bound,η.free⟩ hρ
    have C := pf_eval_tag_l Z s xt ZN O g U down truth t fc.1 ρ ⟨η.bound,η.free⟩ hρ
    have m := pf_pure_closed_l _ (mem_code_m_freeClosed t.weaken v.weaken (by simpa using fc.1) (by simpa using fc.2))
    have e := pf_pure_closed_l _ (eq_code_m_freeClosed t.weaken v.weaken (by simpa using fc.1) (by simpa using fc.2))
    have p := pf_neg_closed_l _ (pf_neg_closed_l _ (pf_tag_closed_l t fc.1))
    have B' := pf_eval_and_l Z s xt g e p ρ B C
    exact pf_eval_or_l Z s xt ZN O g (ψ := .conj (pf_pure_m (eq_code_m t.weaken v.weaken))
      (pf_neg_m (pf_neg_m (pf_tag_m t)))) m ⟨e,p⟩ ρ A B'
  case atom a _ ts =>
    cases a
    exact pf_eval_equal_l Z s xt ZN ON g gN (ts 0) (ts 1) (fc 0) (fc 1) ρ ⟨η.bound,η.free⟩ hρ
  case neg φ ih => exact pf_eval_neg_l Z s xt ZN O g (pf_force_closed_l φ fc) ρ (ih fc ρ η hρ)
  case conj φ ψ ih jh =>
    exact pf_eval_and_l Z s xt g (pf_force_closed_l φ fc.1) (pf_force_closed_l ψ fc.2) ρ
      (ih fc.1 ρ η hρ) (jh fc.2 ρ η hρ)
  case disj φ ψ ih jh =>
    exact pf_eval_or_l Z s xt ZN O g (pf_force_closed_l φ fc.1) (pf_force_closed_l ψ fc.2) ρ
      (ih fc.1 ρ η hρ) (jh fc.2 ρ η hρ)
  case imp φ ψ ih jh =>
    exact pf_eval_imp_l Z s xt ZN O g (pf_force_closed_l φ fc.1) (pf_force_closed_l ψ fc.2) ρ
      (ih fc.1 ρ η hρ) (jh fc.2 ρ η hρ)
  case iff φ ψ ih jh =>
    have a := pf_force_closed_l φ fc.1
    have b := pf_force_closed_l ψ fc.2
    have ab := pf_eval_imp_l Z s xt ZN O g a b ρ (ih fc.1 ρ η hρ) (jh fc.2 ρ η hρ)
    have ba := pf_eval_imp_l Z s xt ZN O g b a ρ (jh fc.2 ρ η hρ) (ih fc.1 ρ η hρ)
    have c : (pf_imp_m (pf_force_m φ) (pf_force_m ψ)).FreeClosed := pf_neg_closed_l _ ⟨a,pf_neg_closed_l _ b⟩
    have d : (pf_imp_m (pf_force_m ψ) (pf_force_m φ)).FreeClosed := pf_neg_closed_l _ ⟨b,pf_neg_closed_l _ a⟩
    exact eval_congr_l (pf_eval_and_l Z s xt g c d ρ ab ba) ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩
  case forallE φ ih =>
    exact pf_eval_quantifier_l Z s xt ZN O g (pf_force_closed_l φ fc) ρ (fun x => Pf_sat_d (η.push x) φ)
      (fun t x tx => ih fc (ρ.push t) (η.push x) (env_val_push_l ZN hρ tx))
  case existsE φ ih =>
    have a := pf_force_closed_l φ fc
    have all := pf_eval_quantifier_l Z s xt ZN O g (pf_neg_closed_l _ a) ρ (fun x => ¬ Pf_sat_d (η.push x) φ)
      (fun t x tx => pf_eval_neg_l Z s xt ZN O g a (ρ.push t) (ih fc (ρ.push t) (η.push x) (env_val_push_l ZN hρ tx)))
    apply eval_congr_l (pf_eval_neg_l Z s xt ZN O g (pf_all_closed_l _ (pf_neg_closed_l _ a)) ρ all)
    classical
    exact Classical.not_forall_not

end YesMetaZFC.Model.Forcing.Internal
end _merged_2_PredicateEvaluation

import YesMetaZFC.Model.Forcing.Truth.BoundedCode
import YesMetaZFC.Model.SetTheory.ProjectBounded

/-! # 闭支撑的实际值域与有界力迫证书 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SmallGraph
universe u v
variable {M : Structure.{u}} {B R z S F : M.Domain} {U : M.Domain → Prop}

private noncomputable def fb_values_l (B : M.Domain) (U : M.Domain → Prop) (S : M.Domain) (x : SG_set.{v}) : Prop :=
  ∃ t, M.mem t S ∧ Val_d M B U t x

private noncomputable def fb_structure_l (b : ∃ x : SG_set.{v}, fb_values_l B U S x) : Structure where
  Domain := {x : SG_set.{v} // fb_values_l B U S x}
  nonempty := b.elim fun x h => ⟨⟨x,h⟩⟩
  mem x y := x.val ∈ y.val

section Eval
variable (O : Cond_order_d M B R z) (kp : M.Models KP) (sep : Sep_schema_d M)
variable (g : Generic_d M B R z U)
local_alias "W" => Fb_code_d M B R z S F

private theorem fb_defined_l {n} (C : Formula 1 (n+6)) (c : C.FreeClosed) (ρ : Env M n) :
    Defined_d M (W C ρ) :=
  let η := ((((ρ.push S).push F).push B).push R).push z
  ⟨n+5, ⟨closedₛ[c] C⟩, η, fun p => UnarySchema.read_open C c η p⟩

include O kp sep g in
private theorem fb_eval_neg_l {n} {C : Formula 1 (n+6)} {ρ : Env M n} {A : Prop}
    (c : C.FreeClosed) (h : Eval_d M B R z U (W C ρ) A) :
    Eval_d M B R z U (W (fb_neg_m C) ρ) (¬ A) := by
  have e := funext fun p => propext (fb_code_neg_l kp.1 C ρ (p := p) (B := B) (R := R) (z := z) (S := S) (F := F))
  rw [e]
  exact eval_neg_sep_l O g kp.1 sep (fb_defined_l C c ρ) h

include g in
private theorem fb_eval_conj_l {n} {C D : Formula 1 (n+6)} {ρ : Env M n} {A T : Prop}
    (h : Eval_d M B R z U (W C ρ) A) (k : Eval_d M B R z U (W D ρ) T) :
    Eval_d M B R z U (W (.conj C D) ρ) (A ∧ T) := by
  have e : W (.conj C D) ρ = fun p => W C ρ p ∧ W D ρ p :=
    funext fun _ => propext (Formula.satisfies_conj_iff _ _ _)
  rw [e]
  exact eval_conj_l g h k

include O kp sep g in
private theorem fb_eval_imp_l {n} {C D : Formula 1 (n+6)} {ρ : Env M n} {A T : Prop}
    (c : C.FreeClosed) (d : D.FreeClosed)
    (h : Eval_d M B R z U (W C ρ) A) (k : Eval_d M B R z U (W D ρ) T) :
    Eval_d M B R z U (W (fb_imp_m C D) ρ) (A → T) := by
  have cd : (Definitional.Formula.conj C (fb_neg_m D)).FreeClosed := ⟨c,fb_neg_m_freeClosed _ d⟩
  apply eval_congr_l (fb_eval_neg_l O kp sep g cd
    (fb_eval_conj_l g h (fb_eval_neg_l O kp sep g d k)))
  classical
  simp only [not_and,Classical.not_not]

variable (wf : _root_.WellFounded M.mem) (like : Setlike_d.{u,v} M) (supp : Supp_d M B S)
variable (table : Fb_eq_table_d M B R z S F) (avail : ∃ x : SG_set.{v}, fb_values_l B U S x)
local_alias "E" => fb_structure_l avail

private noncomputable def fb_value_l (t : M.Domain) (x : (E).Domain) : Prop :=
  M.mem t S ∧ Val_d M B U t x.val

local_alias "V" => fb_value_l avail

include O kp sep g wf like supp in
private theorem fb_eval_all_l {n} {C : Formula 1 (n+7)} {ρ : Env M n} {A : (E).Domain → Prop}
    (c : C.FreeClosed)
    (h : ∀ t (x : (E).Domain), V t x → Eval_d M B R z U (W C (ρ.push t)) (A x)) :
    Eval_d M B R z U (W (fb_all_m C) ρ) (∀ x, A x) := by
  have e : W (fb_all_m C) ρ = fun p => ∀ t, M.mem t S → W C (ρ.push t) p :=
    funext fun _ => propext (fb_code_all_l C ρ)
  rw [e]
  have hd := defined_congr_l (fb_defined_l (B := B) (R := R) (z := z) (S := S) (F := F)
    (fb_all_m C) (fb_all_m_freeClosed _ c) ρ) (fun p => Iff.of_eq (congrFun e p))
  let T : Formula 1 (n+6) := Formula.existsMem (.bound 5) ((fb_neg_m C).rename fb_quant_l)
  have tc : T.FreeClosed := by
    simp only [T,Formula.existsMem,Definitional.Formula.FreeClosed,Definitional.Formula.freeClosed_rename]
    exact ⟨⟨rfl,rfl⟩,fb_neg_m_freeClosed C c⟩
  have hc : Defined_d M (fun p => ∃ t, M.mem t S ∧ Neg_d M B R z (W C (ρ.push t)) p) :=
    defined_congr_l (fb_defined_l T tc ρ) (fun p => by
      simp only [T,Fb_code_d,Formula.satisfies_existsMem_iff,Formula.satisfies_rename,fb_env_quant_l]
      exact exists_congr fun t => and_congr_right fun _ => fb_code_neg_l kp.1 C (ρ.push t))
  have value t (ht : M.mem t S) : ∃ x : (E).Domain, V t x := by
    obtain_dep ⟨x,hx,_⟩ := val_exists_unique_l M wf like B U ⟨S,ht,supp⟩
    exact ⟨⟨x,t,ht,hx⟩,ht,hx⟩
  have eval : Eval_d M B R z U (fun p => ∀ t, M.mem t S → W C (ρ.push t) p)
      (∀ t, M.mem t S → ∃ x, V t x ∧ A x) := by
    apply eval_all_sep_l O g kp.1 sep hd hc
    intro t ht
    obtain_dep ⟨x,vx⟩ := value t ht
    exact eval_congr_l (h t x vx) ⟨fun a => ⟨x,vx,a⟩,
      fun ⟨y,vy,a⟩ => (Subtype.ext (val_unique_l vy.2 vx.2) : y = x) ▸ a⟩
  refine eval_congr_l eval ⟨?_,?_⟩
  · intro all x
    obtain_dep ⟨t,ht,vx⟩ := x.property
    obtain_dep ⟨y,vy,a⟩ := all t ht
    exact (Subtype.ext (val_unique_l vy.2 vx) : y = x) ▸ a
  · intro h t ht
    obtain_dep ⟨x,vx⟩ := value t ht
    exact ⟨x,vx,h x⟩

include O kp sep g wf supp table in
private theorem fb_eval_mem_l {n} (s t : Term n) {ρ : Env M n} {η : Env E n} (v : Val_env_d V ρ η) :
    Eval_d M B R z U (W (fb_atom_mem_m s t) ρ) ((E).mem (s.eval η) (t.eval η)) := by
  have e p := (fb_code_mem_l kp.1 (B := B) (R := R) (z := z) (S := S) (F := F) (p := p) ρ s t).trans
    (fb_mem_read_l M kp sep wf supp table (v s).1 (v t).1)
  rw [funext fun p => propext (e p)]
  exact ⟨regular_mem_l O _ _,val_mem_forcing_l O kp sep g (v s).2 (v t).2⟩

include O kp sep g wf supp table in
private theorem fb_eval_eq_l {n} (s t : Term n) {ρ : Env M n} {η : Env E n} (v : Val_env_d V ρ η) :
    Eval_d M B R z U (W (fb_atom_eq_m s t) ρ) (s.eval η = t.eval η) := by
  have e p := (fb_code_eq_l kp.1 (B := B) (R := R) (z := z) (S := S) (F := F) (p := p) ρ s t).trans
    ((and_congr_right fun pB => fb_eq_table_read_l M kp sep wf supp table (v s).1 (v t).1 pB).trans
      ⟨And.right,fun h => ⟨h.1,h⟩⟩)
  rw [funext fun p => propext (e p)]
  exact ⟨regular_eq_weak_l O kp sep ⟨S,(v s).1,supp⟩ ⟨S,(v t).1,supp⟩,
    (val_eq_forcing_l O kp sep g (v s).2 (v t).2).trans ⟨Subtype.ext,congrArg Subtype.val⟩⟩

private theorem fb_push_l {n} {ρ : Env M n} {η : Env E n} (v : Val_env_d V ρ η)
    {s : M.Domain} {x : (E).Domain} (sx : V s x) : Val_env_d V (ρ.push s) (η.push x) := by
  intro t
  cases t with
  | bound i => exact Fin.cases sx (fun i => v (.bound i)) i
  | free i => exact v (.free i)

include O kp sep g wf like supp table in
private theorem fb_eval_l (ext : Extensional E) {n} (C : Formula 1 n) (c : C.FreeClosed)
    (ρ : Env M n) (η : Env E n) (v : Val_env_d V ρ η) :
    Eval_d M B R z U (W (fb_code_m C) ρ) (Formula.satisfies η C) := by
  induction C <;> simp only [Definitional.Formula.FreeClosed] at c
  case falsum =>
    simp only [fb_code_m,Formula.satisfies_falsum_iff]
    exact ⟨⟨fun _ _ _ _ h => h,fun p pB pn h => by
      obtain_dep ⟨_,_,no⟩ := h p (below_refl_l O pB pn)
      exact no⟩,⟨fun ⟨_,_,h⟩ => h,False.elim⟩⟩
  case truth =>
    simp only [fb_code_m,Formula.satisfies_truth_iff]
    exact ⟨⟨fun _ _ _ _ _ => trivial,fun _ _ _ _ => trivial⟩,
      ⟨fun _ => trivial,fun _ => g.inhabited.imp fun _ h => ⟨h,trivial⟩⟩⟩
  case mem s t =>
    exact eval_congr_l (fb_eval_mem_l O kp sep g wf supp table avail s t v) (Formula.satisfies_mem_iff ..).symm
  case atom k _ ts =>
    cases k
    · exact eval_congr_l (fb_eval_eq_l O kp sep g wf supp table avail (ts 0) (ts 1) v)
        (Formula.satisfies_extensionalEq_iff_eq ext ..).symm
    · simp only [fb_code_m,Formula.satisfies_atom_subset_iff]
      apply fb_eval_all_l O kp sep g wf like supp avail
        (fb_imp_m_freeClosed _ _ (fb_atom_mem_m_freeClosed _ _ rfl (by simpa using c 0))
          (fb_atom_mem_m_freeClosed _ _ rfl (by simpa using c 1)))
      intro t x tx
      exact fb_eval_imp_l O kp sep g (fb_atom_mem_m_freeClosed _ _ rfl (by simpa using c 0))
        (fb_atom_mem_m_freeClosed _ _ rfl (by simpa using c 1))
        (by simpa only [Definitional.Term.eval_newest,Definitional.Term.eval_weaken] using
          fb_eval_mem_l O kp sep g wf supp table avail .newest (ts 0).weaken (fb_push_l avail v tx))
        (by simpa only [Definitional.Term.eval_newest,Definitional.Term.eval_weaken] using
          fb_eval_mem_l O kp sep g wf supp table avail .newest (ts 1).weaken (fb_push_l avail v tx))
  case neg C ih =>
    simp only [fb_code_m,Formula.satisfies_neg_iff]
    exact fb_eval_neg_l O kp sep g (fb_code_closed_l C c) (ih c ρ η v)
  case conj C D ih jh =>
    simp only [fb_code_m,Formula.satisfies_conj_iff]
    exact fb_eval_conj_l g (ih c.1 ρ η v) (jh c.2 ρ η v)
  case disj C D ih jh =>
    simp only [fb_code_m,Formula.satisfies_disj_iff]
    have nc := fb_neg_m_freeClosed _ (fb_code_closed_l C c.1)
    have nd := fb_neg_m_freeClosed _ (fb_code_closed_l D c.2)
    have cd : (Definitional.Formula.conj (fb_neg_m (fb_code_m C)) (fb_neg_m (fb_code_m D))).FreeClosed := ⟨nc,nd⟩
    apply eval_congr_l (fb_eval_neg_l O kp sep g cd (fb_eval_conj_l g
      (fb_eval_neg_l O kp sep g (fb_code_closed_l C c.1) (ih c.1 ρ η v))
      (fb_eval_neg_l O kp sep g (fb_code_closed_l D c.2) (jh c.2 ρ η v))))
    classical
    simp only [not_and,Classical.not_not]
    exact Classical.or_iff_not_imp_left.symm
  case imp C D ih jh =>
    simp only [fb_code_m,Formula.satisfies_imp_iff]
    exact fb_eval_imp_l O kp sep g (fb_code_closed_l C c.1) (fb_code_closed_l D c.2) (ih c.1 ρ η v) (jh c.2 ρ η v)
  case iff C D ih jh =>
    simp only [fb_code_m,Formula.satisfies_iff_iff]
    have l := fb_eval_imp_l O kp sep g (fb_code_closed_l C c.1) (fb_code_closed_l D c.2) (ih c.1 ρ η v) (jh c.2 ρ η v)
    have r := fb_eval_imp_l O kp sep g (fb_code_closed_l D c.2) (fb_code_closed_l C c.1) (jh c.2 ρ η v) (ih c.1 ρ η v)
    exact eval_congr_l (fb_eval_conj_l g l r) ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩
  case forallE C ih =>
    simp only [fb_code_m,Formula.satisfies_forall_iff]
    exact fb_eval_all_l O kp sep g wf like supp avail (fb_code_closed_l C c)
      (fun t x tx => ih c (ρ.push t) (η.push x) (fb_push_l avail v tx))
  case existsE C ih =>
    simp only [fb_code_m,Formula.satisfies_exists_iff]
    have cc := fb_code_closed_l C c
    have h := fb_eval_all_l O kp sep g wf like supp avail (fb_neg_m_freeClosed _ cc)
      (fun t x tx => fb_eval_neg_l O kp sep g cc (ih c (ρ.push t) (η.push x) (fb_push_l avail v tx)))
    apply eval_congr_l (fb_eval_neg_l O kp sep g (fb_all_m_freeClosed _ (fb_neg_m_freeClosed _ cc)) h)
    classical
    simp only [Classical.not_forall,Classical.not_not]

end Eval

/-- 支撑对取值传递封闭，故同一个有界真值证书可在全部实际名称的扩张中求值。 -/
theorem fb_delta_eval_l (O : Cond_order_d M B R z) (kp : M.Models KP) (sep : Sep_schema_d M)
    (g : Generic_d M B R z U) (wf : _root_.WellFounded M.mem) (like : Setlike_d.{u,v} M)
    (empty : ∃ t, Name_d M B t) (supp : Supp_d M B S) (tab : Fb_eq_table_d M B R z S F)
    {n} (C : Formula 1 n) (c : C.FreeClosed) (d : C.IsDelta0)
    (ρ : Env M n) (η : Env (ext_structure_l (name_domain_l M wf like B empty) U) n)
    (ns : ∀ t : Term n, M.mem (t.eval ρ) S)
    (vals : Val_env_d (E := ext_structure_l (name_domain_l M wf like B empty) U)
      (fun t x => Val_d M B U t x.val) ρ η) :
    Eval_d M B R z U (Fb_code_d M B R z S F (fb_code_m C) ρ) (Formula.satisfies η C) := by
  let N := name_domain_l M wf like B empty
  let E := ext_structure_l N U
  have avail : ∃ x : SG_set.{v}, fb_values_l B U S x :=
    ⟨(η.free 0).val,ρ.free 0,ns (.free 0),vals (.free 0)⟩
  let L := fb_structure_l avail
  let e (x : L.Domain) : E.Domain := ⟨x.val,(ext_iff_l M wf like B empty U x.val).mpr
    (x.property.elim fun t h => ⟨t,h.2⟩)⟩
  have ei : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun x : E.Domain => x.val) h)
  have full (x : L.Domain) (y : E.Domain) : E.mem y (e x) ↔ ∃ w : L.Domain, L.mem w x ∧ e w = y := by
    constructor
    · intro h
      obtain_dep ⟨t,tS,tx⟩ := x.property
      obtain_dep ⟨s,b,sb,_,sy⟩ := (val_mem_l M tx).mp h
      exact ⟨⟨y.val,s,(supp_entry_l M supp tS sb).1,sy⟩,h,Subtype.ext rfl⟩
    · rintro ⟨w,h,rfl⟩
      exact h
  have ext : Extensional L := by
    constructor
    intro a b same
    apply ei
    apply (ext_extensional_l N U).eq_of_same_members
    intro x
    exact (full a x).trans ((exists_congr fun w => and_congr_left fun _ => same w).trans (full b x).symm)
  let ξ : Env L n := ⟨fun i => ⟨(η.bound i).val,ρ.bound i,ns (.bound i),vals (.bound i)⟩,
    fun i => ⟨(η.free i).val,ρ.free i,ns (.free i),vals (.free i)⟩⟩
  have vx : Val_env_d (fun t (x : L.Domain) => M.mem t S ∧ Val_d M B U t x.val) ρ ξ := by
    intro t
    cases t with
    | bound i => exact ⟨ns (.bound i),vals (.bound i)⟩
    | free i => exact ⟨ns (.free i),vals (.free i)⟩
  exact eval_congr_l (fb_eval_l O kp sep g wf like supp tab avail ext C c ρ ξ vx)
    (delta0_image_l e ei full d ξ)

end YesMetaZFC.Model.Forcing.Internal

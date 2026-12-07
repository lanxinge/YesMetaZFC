import YesMetaZFC.SetTheory.Pmax.Parameter.HCFormula
import YesMetaZFC.Model.SetTheory.ProjectBounded
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative

/-! # 原有限公式在 HC 语言中的实现 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

/-- 有限档案的每个坐标都在同一 HC 载体中量化。 -/
noncomputable def kh_exists_n_m {d} : (n : Nat) → Kh_form_m (d+n) → Kh_form_m d
  | 0, φ => φ
  | n+1, φ => kh_exists_n_m n (.existsE φ)

theorem kh_exists_n_truth_l {d n} {A : M.Domain} {P : M.Domain → Prop}
    (ρ : Env M d) (φ : Kh_form_m (d+n)) :
    Kh_truth_d A P (kh_exists_n_m n φ) ρ.bound ↔
      ∃ v : Fin n → M.Domain, (∀ i, P (v i)) ∧ Kh_truth_d A P φ (rt_push_d ρ n v).bound := by
  induction n with
  | zero => exact ⟨fun h => ⟨Fin.elim0,fun i => i.elim0,h⟩,fun ⟨_,_,h⟩ => h⟩
  | succ n ih =>
    rw [kh_exists_n_m,ih]
    have push (η : Env M (d+n)) (x : M.Domain) :
        (η.push x).bound = Fin.cases x η.bound := funext (Fin.cases rfl fun _ => rfl)
    constructor
    · rintro ⟨v,hv,x,hx,h⟩
      refine ⟨Fin.cases x v,Fin.cases hx hv,?_⟩
      simpa only [rt_push_d,Fin.cases_zero,Fin.cases_succ,push] using h
    · rintro ⟨v,hv,h⟩
      exact ⟨fun i => v i.succ,fun i => hv i.succ,v 0,hv 0,by simpa only [rt_push_d,push] using h⟩

/-- 将一个已验证的 HC 子句放进较大的实际档案环境。 -/
noncomputable def kh_rename_m : {n m : Nat} → Kh_form_m n → (Fin n → Fin m) → Kh_form_m m
  | _, _, .falsum, _ => .falsum
  | _, _, .equal i j, f => .equal (f i) (f j)
  | _, _, .member i j, f => .member (f i) (f j)
  | _, _, .holds i, f => .holds (f i)
  | _, _, .neg φ, f => .neg (kh_rename_m φ f)
  | _, _, .conj φ ψ, f => .conj (kh_rename_m φ f) (kh_rename_m ψ f)
  | _, _, .existsE φ, f => .existsE (kh_rename_m φ (Fin.cases 0 fun i => (f i).succ))

theorem kh_rename_truth_l {m n} {A : M.Domain} {P : M.Domain → Prop}
    (φ : Kh_form_m n) (f : Fin n → Fin m) (v : Fin m → M.Domain) :
    Kh_truth_d A P (kh_rename_m φ f) v ↔ Kh_truth_d A P φ (v ∘ f) := by
  induction φ generalizing m with
  | falsum | equal | member | holds => rfl
  | neg _ ih => exact not_congr (ih f v)
  | conj _ _ ih jh => exact and_congr (ih f v) (jh f v)
  | existsE φ ih =>
    have eq (x : M.Domain) :
        (Fin.cases x v) ∘ (Fin.cases 0 fun i => (f i).succ) = Fin.cases x (v ∘ f) :=
      funext (Fin.cases rfl (fun i => by simp only [Function.comp_apply,Fin.cases_succ]))
    exact exists_congr fun x => and_congr_right fun _ =>
      (ih _ (Fin.cases x v)).trans (Iff.of_eq (congrArg (Kh_truth_d A P φ) (eq x)))

private noncomputable def kh_bound_l {n} (t : Term n) (closed : t.freeSupport = []) : Fin n :=
  match t with
  | .bound i => i
  | .free _ => nomatch closed

private theorem kh_bound_eval_l {n} (t : Term n) (hc : t.freeSupport = []) (ρ : Env M n) :
    ρ.bound (kh_bound_l t hc) = t.eval ρ := by
  cases t with
  | bound _ => rfl
  | free _ => cases hc

/-- 把自由闭合的原语言公式展开为 HC 谓词语言，量词在使用时由 HC 载体守卫。 -/
noncomputable def Kh_form_m.of_formula_l : {n : Nat} → (φ : Formula 1 n) → φ.FreeClosed → Kh_form_m n
  | _, .falsum, _ => .falsum
  | _, .truth, _ => .neg .falsum
  | _, .mem a b, h => .member (kh_bound_l a h.1) (kh_bound_l b h.2)
  | _, .atom .extensionalEq _ v, h => .equal (kh_bound_l (v 0) (h 0)) (kh_bound_l (v 1) (h 1))
  | _, .atom .subset _ v, h => .neg (.existsE (.conj
      (.member 0 (kh_bound_l (v 0) (h 0)).succ) (.neg (.member 0 (kh_bound_l (v 1) (h 1)).succ))))
  | _, .neg φ, h => .neg (of_formula_l φ h)
  | _, .conj φ ψ, h => .conj (of_formula_l φ h.1) (of_formula_l ψ h.2)
  | _, .disj φ ψ, h => .neg (.conj (.neg (of_formula_l φ h.1)) (.neg (of_formula_l ψ h.2)))
  | _, .imp φ ψ, h => .neg (.conj (of_formula_l φ h.1) (.neg (of_formula_l ψ h.2)))
  | _, .iff φ ψ, h => .conj
      (.neg (.conj (of_formula_l φ h.1) (.neg (of_formula_l ψ h.2))))
      (.neg (.conj (of_formula_l ψ h.2) (.neg (of_formula_l φ h.1))))
  | _, .forallE φ, h => .neg (.existsE (.neg (of_formula_l φ h)))
  | _, .existsE φ, h => .existsE (of_formula_l φ h)

private noncomputable def kh_restrict_l (P : M.Domain → Prop) (ex : Nonempty {x // P x}) : Structure.{u} where
  Domain := {x // P x}
  mem a b := M.mem a.val b.val
  nonempty := ex

private theorem kh_restrict_ext_l (ext : Extensional M) {P : M.Domain → Prop}
    (tr : ∀ x, P x → ∀ y, M.mem y x → P y) (ex : Nonempty {x // P x}) :
    Extensional (kh_restrict_l P ex) := by
  refine ⟨fun a b h => ?_⟩
  apply Subtype.ext
  apply ext.eq_of_same_members
  intro y
  exact ⟨fun ya => (h ⟨y,tr a.val a.property y ya⟩).mp ya,
    fun yb => (h ⟨y,tr b.val b.property y yb⟩).mpr yb⟩

/-- 原公式的展开在同一传递限制上逐公式等价。 -/
private theorem kh_source_truth_l (A : M.Domain) {P : M.Domain → Prop}
    (ext : Extensional M) (tr : ∀ x, P x → ∀ y, M.mem y x → P y)
    (ex : Nonempty {x // P x}) {n} (φ : Formula 1 n) (hc : φ.FreeClosed)
    (ρ : Env (kh_restrict_l P ex) n) :
    Kh_truth_d A P (Kh_form_m.of_formula_l φ hc) (fun i => (ρ.bound i).val) ↔ Formula.satisfies ρ φ := by
  classical
  have ext₀ := kh_restrict_ext_l ext tr ex
  have slots {m} (ρ : Env (kh_restrict_l P ex) m) (x : M.Domain) (hx : P x) :
      Fin.cases x (fun i => (ρ.bound i).val) = (fun i => ((ρ.push ⟨x,hx⟩).bound i).val) :=
    funext (Fin.cases rfl (fun _ => rfl))
  have implies (U V : Prop) : ¬ (U ∧ ¬ V) ↔ (U → V) :=
    ⟨fun h u => Classical.byContradiction fun nv => h ⟨u,nv⟩,fun h ⟨u,nv⟩ => nv (h u)⟩
  induction φ <;> simp only [Definitional.Formula.FreeClosed] at hc
  case falsum => exact (Formula.satisfies_falsum_iff ..).symm
  case truth => exact ⟨fun _ => (Formula.satisfies_truth_iff ρ).mpr trivial,fun _ h => h⟩
  case mem a b =>
    simp only [Kh_form_m.of_formula_l,Kh_truth_d,kh_bound_eval_l,Formula.satisfies_mem_iff]
    rfl
  case atom k h v =>
    cases k
    · simp only [Kh_form_m.of_formula_l,Kh_truth_d,kh_bound_eval_l]
      exact (show _ ↔ (v 0).eval ρ = (v 1).eval ρ from ⟨Subtype.ext,congrArg Subtype.val⟩).trans
        (Formula.satisfies_extensionalEq_iff_eq ext₀ ρ (v 0) (v 1)).symm
    · simp only [Kh_form_m.of_formula_l,Kh_truth_d,Fin.cases_zero,Fin.cases_succ,kh_bound_eval_l,
        Formula.satisfies_atom_subset_iff]
      exact ⟨fun no a ha => Classical.byContradiction fun hb => no ⟨a.val,a.property,ha,hb⟩,
        fun h ⟨a,ha,ha',hb⟩ => hb (h ⟨a,ha⟩ ha')⟩
  case neg φ ih =>
    exact (not_congr (ih hc ρ)).trans (Formula.satisfies_neg_iff ..).symm
  case conj φ ψ ih jh =>
    exact (and_congr (ih hc.1 ρ) (jh hc.2 ρ)).trans (Formula.satisfies_conj_iff ..).symm
  case disj φ ψ ih jh =>
    simp only [Kh_form_m.of_formula_l,Kh_truth_d,ih hc.1 ρ,jh hc.2 ρ,
      Formula.satisfies_disj_iff]
    exact ⟨fun h => (Classical.em (Formula.satisfies ρ φ)).elim Or.inl
      (fun no => .inr (Classical.byContradiction fun no' => h ⟨no,no'⟩)),
      fun h ⟨no,no'⟩ => h.elim no no'⟩
  case imp φ ψ ih jh =>
    simp only [Kh_form_m.of_formula_l,Kh_truth_d,ih hc.1 ρ,jh hc.2 ρ,Formula.satisfies_imp_iff]
    exact implies ..
  case iff φ ψ ih jh =>
    simp only [Kh_form_m.of_formula_l,Kh_truth_d,ih hc.1 ρ,jh hc.2 ρ,Formula.satisfies_iff_iff]
    exact (and_congr (implies ..) (implies ..)).trans iff_iff_implies_and_implies.symm
  case existsE φ ih =>
    simp only [Kh_form_m.of_formula_l,Kh_truth_d,Formula.satisfies_exists_iff]
    exact ⟨fun ⟨x,hx,h⟩ => ⟨⟨x,hx⟩,(ih hc (ρ.push ⟨x,hx⟩)).mp (slots ρ x hx ▸ h)⟩,
      fun ⟨x,h⟩ => ⟨x.val,x.property,(slots ρ x.val x.property).symm ▸ (ih hc (ρ.push x)).mpr h⟩⟩
  case forallE φ ih =>
    simp only [Kh_form_m.of_formula_l,Kh_truth_d,Formula.satisfies_forall_iff]
    exact ⟨fun h x => Classical.byContradiction fun no =>
      h ⟨x.val,x.property,fun hx => no ((ih hc (ρ.push x)).mp (slots ρ x.val x.property ▸ hx))⟩,
      fun h ⟨x,hx,no⟩ => no ((slots ρ x hx).symm ▸ (ih hc (ρ.push ⟨x,hx⟩)).mpr (h ⟨x,hx⟩))⟩

/-- 在实际成员图上读取纯公式的 HC 编译，任意量词都保留在同一个遗传载体中。 -/
theorem kh_smem_truth_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (ext : Extensional M) (A : M.Domain) {X c R : M.Domain} (src : Smem_d I c X R)
    (tr : M.TransitiveSet X) {n} (φ : Formula 1 n) (hc : φ.FreeClosed)
    (ρ : Env (smdl_structure_l I (R := R) src.1.2.1) n) :
    Kh_truth_d A (fun x => M.mem x X) (Kh_form_m.of_formula_l φ hc) (fun i => (ρ.bound i).val) ↔
      Formula.satisfies ρ φ := by
  obtain_dep ⟨a,ha⟩ := src.1.2.1
  let ne : Nonempty {x : M.Domain // M.mem x X} := ⟨⟨a,ha⟩⟩
  let η : Env (rt_model_l X ne) n := ⟨ρ.bound,ρ.free⟩
  exact (kh_source_truth_l A ext tr ne φ hc η).trans (smem_formula_l I src ne φ η)

/-- 有界公式可在实际 HC 载体上直接用背景满足关系读取。 -/
theorem kh_delta0_truth_l (ext : Extensional M) (A : M.Domain) {P : M.Domain → Prop}
    (tr : ∀ x, P x → ∀ y, M.mem y x → P y) {n} (φ : Formula 1 n) (hc : φ.FreeClosed)
    (δ : φ.IsDelta0) (v : Fin n → M.Domain) (own : ∀ i, P (v i)) {a} (ha : P a) :
    Kh_truth_d A P (Kh_form_m.of_formula_l φ hc) v ↔
      Formula.satisfies (⟨v,fun _ => a⟩ : Env M n) φ := by
  let ex : Nonempty {x // P x} := ⟨⟨a,ha⟩⟩
  let ρ : Env (kh_restrict_l P ex) n := ⟨fun i => ⟨v i,own i⟩,fun _ => ⟨a,ha⟩⟩
  have cover (x : (kh_restrict_l P ex).Domain) y :
      M.mem y x.val ↔ ∃ t : (kh_restrict_l P ex).Domain, M.mem t.val x.val ∧ t.val = y :=
    ⟨fun h => ⟨(⟨y,tr x.val x.property y h⟩ : {x // P x}),h,rfl⟩,
      fun ⟨t,h,e⟩ => e ▸ h⟩
  exact (kh_source_truth_l A ext tr ex φ hc ρ).trans
    (delta0_image_l (fun x : (kh_restrict_l P ex).Domain => x.val) (fun _ _ h => Subtype.ext h) cover δ ρ)

end YesMetaZFC.SetTheory.Pmax

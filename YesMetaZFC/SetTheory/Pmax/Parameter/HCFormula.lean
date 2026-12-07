import YesMetaZFC.SetTheory.Pmax.Parameter.HCRealPredicateTemplate

/-! # HC 的完整有限隶属语言及其守卫编译 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Relative
universe u
variable {M : Structure.{u}}

/-- 带一元谓词 A 的完整一阶隶属语言取否定、合取与存在为基。 -/
inductive Kh_form_m : Nat → Type where
  | falsum {n} : Kh_form_m n
  | equal {n} : Fin n → Fin n → Kh_form_m n
  | member {n} : Fin n → Fin n → Kh_form_m n
  | holds {n} : Fin n → Kh_form_m n
  | neg {n} : Kh_form_m n → Kh_form_m n
  | conj {n} : Kh_form_m n → Kh_form_m n → Kh_form_m n
  | existsE {n} : Kh_form_m (n+1) → Kh_form_m n

noncomputable def Kh_truth_d (A : M.Domain) (P : M.Domain → Prop) : {n : Nat} → Kh_form_m n → (Fin n → M.Domain) → Prop
  | _, .falsum, _ => False
  | _, .equal i j, v => v i = v j
  | _, .member i j, v => M.mem (v i) (v j)
  | _, .holds i, v => M.mem (v i) A
  | _, .neg φ, v => ¬ Kh_truth_d A P φ v
  | _, .conj φ ψ, v => Kh_truth_d A P φ v ∧ Kh_truth_d A P ψ v
  | _, .existsE φ, v => ∃ x, P x ∧ Kh_truth_d A P φ (Fin.cases x v)

noncomputable def kc_rt_rename_m : {n m : Nat} → Rt_form_m n → (Fin n → Fin m) → Rt_form_m m
  | _, _, .falsum, _ => .falsum
  | _, _, .equal i j, t => .equal (t i) (t j)
  | _, _, .member i j, t => .member (t i) (t j)
  | _, _, .holds i, t => .holds (t i)
  | _, _, .bounded φ h d, t =>
    .bounded (φ.bind (fun i => .bound (t i)))
      ((Definitional.Formula.freeClosed_bind_iff_of_closed _ (fun _ => rfl) _).mpr h) (d.bind_l _)
  | _, _, .neg φ, t => .neg (kc_rt_rename_m φ t)
  | _, _, .conj φ ψ, t => .conj (kc_rt_rename_m φ t) (kc_rt_rename_m ψ t)
  | _, _, .existsR φ, t => .existsR (kc_rt_rename_m φ (Fin.cases 0 fun i => (t i).succ))
  | _, _, .forallR φ, t => .forallR (kc_rt_rename_m φ (Fin.cases 0 fun i => (t i).succ))

theorem kc_rt_rename_truth_l {n m : Nat} (φ : Rt_form_m n) (t : Fin n → Fin m) (A B : M.Domain)
    (v : Fin m → M.Domain) : Rt_truth_d A B (kc_rt_rename_m φ t) v ↔ Rt_truth_d A B φ (v ∘ t) := by
  induction φ generalizing m with
  | falsum => rfl
  | equal _ _ => rfl
  | member _ _ => rfl
  | holds _ => rfl
  | bounded φ hc _ => exact Formula.satisfies_bind (⟨v,fun _ => A⟩ : Env M m) (fun i => .bound (t i)) φ
  | neg _ ih => exact not_congr (ih ..)
  | conj _ _ ih jh => exact and_congr (ih ..) (jh ..)
  | @existsR n φ ih =>
    have slots (x : M.Domain) : (Fin.cases x v) ∘ (Fin.cases 0 (fun i => (t i).succ)) = Fin.cases x (v ∘ t) :=
      funext (Fin.cases rfl (fun i => by simp only [Function.comp_apply,Fin.cases_succ]))
    exact exists_congr fun x => and_congr_right fun _ => (ih _ (Fin.cases x v)).trans
      (Iff.of_eq (congrArg (Rt_truth_d A B φ) (slots x)))
  | @forallR n φ ih =>
    have slots (x : M.Domain) : (Fin.cases x v) ∘ (Fin.cases 0 (fun i => (t i).succ)) = Fin.cases x (v ∘ t) :=
      funext (Fin.cases rfl (fun i => by simp only [Function.comp_apply,Fin.cases_succ]))
    exact forall_congr' fun x => forall_congr' fun _ => (ih _ (Fin.cases x v)).trans
      (Iff.of_eq (congrArg (Rt_truth_d A B φ) (slots x)))

noncomputable def kc_hc_compile_m : {n m : Nat} → Kh_form_m n → Fin m → Fin m → (Fin n → Fin m) → Rt_form_m m
  | _, _, .falsum, _, _, _ => .falsum
  | _, _, .equal i j, f, g, v => kc_rt_rename_m kc_eq_t (fun k => [f,g,v i,v j].get k)
  | _, _, .member i j, f, g, v => kc_rt_rename_m kc_mem_t (fun k => [f,g,v i,v j].get k)
  | _, _, .holds i, f, g, v => kc_rt_rename_m kc_pred_t (fun k => [f,g,v i].get k)
  | _, _, .neg φ, f, g, v => .neg (kc_hc_compile_m φ f g v)
  | _, _, .conj φ ψ, f, g, v => .conj (kc_hc_compile_m φ f g v) (kc_hc_compile_m ψ f g v)
  | _, _, .existsE φ, f, g, v => .existsR (.conj
    (kc_rt_rename_m kc_valid_t (fun k => [f.succ,g.succ,0].get k))
    (kc_hc_compile_m φ f.succ g.succ (Fin.cases 0 fun i => (v i).succ)))

end YesMetaZFC.SetTheory.Pmax

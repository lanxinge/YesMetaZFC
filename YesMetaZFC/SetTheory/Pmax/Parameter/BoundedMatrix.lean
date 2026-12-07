import YesMetaZFC.SetTheory.InnerModel.Relative.RealTemplateSyntax

/-! # 带非平稳理想与实数参数谓词的有界矩阵 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project
universe u

/-- 否定、合取和有界存在生成带两个一元谓词的有界语言。 -/
inductive Co_matrix_m : Nat → Type where
  | falsum {n} : Co_matrix_m n
  | equal {n} : Fin n → Fin n → Co_matrix_m n
  | member {n} : Fin n → Fin n → Co_matrix_m n
  | ns {n} : Fin n → Co_matrix_m n
  | real {n} : Fin n → Co_matrix_m n
  | neg {n} : Co_matrix_m n → Co_matrix_m n
  | conj {n} : Co_matrix_m n → Co_matrix_m n → Co_matrix_m n
  | existsMem {n} : Fin n → Co_matrix_m (n+1) → Co_matrix_m n

variable {M : Structure.{u}}

noncomputable def Co_matrix_truth_d (J A : M.Domain) : {n : Nat} → Co_matrix_m n → (Fin n → M.Domain) → Prop
  | _, .falsum, _ => False
  | _, .equal i j, v => v i = v j
  | _, .member i j, v => M.mem (v i) (v j)
  | _, .ns i, v => M.mem (v i) J
  | _, .real i, v => M.mem (v i) A
  | _, .neg φ, v => ¬ Co_matrix_truth_d J A φ v
  | _, .conj φ ψ, v => Co_matrix_truth_d J A φ v ∧ Co_matrix_truth_d J A ψ v
  | _, .existsMem i φ, v => ∃ x, M.mem x (v i) ∧ Co_matrix_truth_d J A φ (Fin.cases x v)

noncomputable def co_matrix_lower_m : {n d : Nat} → Co_matrix_m n → Term d → Term d → (Fin n → Term d) → Formula 1 d
  | _, _, .falsum, _, _, _ => .falsum
  | _, _, .equal i k, _, _, v => Formula.extensionalEq (v i) (v k)
  | _, _, .member i k, _, _, v => .mem (v i) (v k)
  | _, _, .ns i, J, _, v => .mem (v i) J
  | _, _, .real i, _, A, v => .mem (v i) A
  | _, _, .neg φ, J, A, v => .neg (co_matrix_lower_m φ J A v)
  | _, _, .conj φ ψ, J, A, v => .conj (co_matrix_lower_m φ J A v) (co_matrix_lower_m ψ J A v)
  | _, _, .existsMem i φ, J, A, v => Formula.existsMem (v i)
    (co_matrix_lower_m φ J.weaken A.weaken (Fin.cases .newest (fun k => (v k).weaken)))

theorem co_matrix_delta_l {n d} (φ : Co_matrix_m n) (J A : Term d) (v : Fin n → Term d) :
    (co_matrix_lower_m φ J A v).IsDelta0 := by
  induction φ generalizing d with
  | falsum => exact .falsum
  | equal => exact .atom ..
  | member | ns | real => exact .mem ..
  | neg _ ih => exact .neg (ih ..)
  | conj _ _ ih kh => exact .conj (ih ..) (kh ..)
  | existsMem _ _ ih => exact .existsMem _ (ih ..)

theorem co_matrix_closed_l {n d} (φ : Co_matrix_m n) (J A : Term d) (v : Fin n → Term d)
    (j : J.freeSupport = []) (a : A.freeSupport = []) (h : ∀ i, (v i).freeSupport = []) :
    (co_matrix_lower_m φ J A v).FreeClosed := by
  induction φ generalizing d with
  | falsum => trivial
  | equal i k => exact Fin.cases (h i) (Fin.cases (h k) (fun i => i.elim0))
  | member i k => exact ⟨h i,h k⟩
  | ns i => exact ⟨h i,j⟩
  | real i => exact ⟨h i,a⟩
  | neg _ ih => exact ih J A v j a h
  | conj _ _ ih kh => exact ⟨ih J A v j a h,kh J A v j a h⟩
  | existsMem i _ ih =>
    exact ⟨⟨rfl,by simpa using h i⟩,ih _ _ _ (by simpa using j) (by simpa using a)
      (Fin.cases rfl (fun k => by simpa using h k))⟩

theorem co_matrix_sat_l (ext : Extensional M) {n d} (φ : Co_matrix_m n) (ρ : Env M d)
    (J A : Term d) (v : Fin n → Term d) :
    Formula.satisfies ρ (co_matrix_lower_m φ J A v) ↔
      Co_matrix_truth_d (J.eval ρ) (A.eval ρ) φ (fun i => (v i).eval ρ) := by
  induction φ generalizing d with
  | falsum => exact Formula.satisfies_falsum_iff _
  | equal => exact Formula.satisfies_extensionalEq_iff_eq ext _ _ _
  | member | ns | real => exact Formula.satisfies_mem_iff _ _ _
  | neg _ ih => exact (Formula.satisfies_neg_iff _ _).trans (not_congr (ih ..))
  | conj _ _ ih kh => exact (Formula.satisfies_conj_iff ..).trans (and_congr (ih ..) (kh ..))
  | @existsMem n i φ ih =>
    refine (Formula.satisfies_existsMem_iff ..).trans (exists_congr fun x => and_congr_right fun _ => ?_)
    let w : Fin (n+1) → Term (d+1) := Fin.cases .newest (fun k => (v k).weaken)
    have eq : (fun i => (w i).eval (ρ.push x)) = Fin.cases x (fun i => (v i).eval ρ) :=
      funext (Fin.cases rfl (fun _ => by simp only [w,Fin.cases_succ,Definitional.Term.eval_weaken]))
    simpa only [eq,Definitional.Term.eval_weaken] using ih (ρ.push x) J.weaken A.weaken w

/-- 在传递载体上固定两个谓词的精确迹，便固定任意有界矩阵的两侧真值。 -/
theorem co_matrix_trace_l {D J A J' A' : M.Domain} (tr : M.TransitiveSet D)
    (ns : ∀ x, M.mem x D → (M.mem x J ↔ M.mem x J'))
    (real : ∀ x, M.mem x D → (M.mem x A ↔ M.mem x A'))
    {n} (φ : Co_matrix_m n) (v : Fin n → M.Domain) (vD : ∀ i, M.mem (v i) D) :
    Co_matrix_truth_d J A φ v ↔ Co_matrix_truth_d J' A' φ v := by
  induction φ with
  | falsum | equal | member => rfl
  | ns i => exact ns _ (vD i)
  | real i => exact real _ (vD i)
  | neg _ ih => exact not_congr (ih v vD)
  | conj _ _ ih kh => exact and_congr (ih v vD) (kh v vD)
  | existsMem i _ ih =>
    exact exists_congr fun x => and_congr_right fun hx =>
      ih (Fin.cases x v) (Fin.cases (tr _ (vD i) _ hx) vD)

/-- 满成员嵌入也逐公式保持带两个实际谓词参数的有界真值。 -/
theorem co_matrix_image_l {N : Structure} (ext : Extensional M) (ext' : Extensional N)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {J A : M.Domain} {n : Nat} (φ : Co_matrix_m n) (v : Fin n → M.Domain) :
    Co_matrix_truth_d J A φ v ↔ Co_matrix_truth_d (e J) (e A) φ (e ∘ v) := by
  let ρ : Env M (n+2) := ⟨Fin.cases J (Fin.cases A v),fun _ => A⟩
  let τ (i : Fin n) : Term (n+2) := .bound i.succ.succ
  exact (co_matrix_sat_l ext φ ρ (.bound 0) (.bound 1) τ).symm.trans
    ((delta0_image_l e ei ef (co_matrix_delta_l φ (.bound 0) (.bound 1) τ) ρ).trans
      (co_matrix_sat_l ext' φ (image_env_l e ρ) (.bound 0) (.bound 1) τ))

end YesMetaZFC.SetTheory.Pmax

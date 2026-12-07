import YesMetaZFC.Model.SetTheory.Internal.Hereditary
import YesMetaZFC.Model.SetTheory.Internal.FiniteSource
import YesMetaZFC.SetTheory.Definitional.Project.Hierarchy.Substitution

/-! # 带集合参数的有限实数量词模板 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal
universe u v

/-- 公式的自由槽与绑定槽均为实数。布尔联结词可由否定和合取生成。 -/
inductive Rt_form_m : Nat → Type where
  | falsum {n} : Rt_form_m n
  | equal {n} : Fin n → Fin n → Rt_form_m n
  | member {n} : Fin n → Fin n → Rt_form_m n
  | holds {n} : Fin n → Rt_form_m n
  | bounded {n} (φ : Formula 1 n) : φ.FreeClosed → φ.IsDelta0 → Rt_form_m n
  | neg {n} : Rt_form_m n → Rt_form_m n
  | conj {n} : Rt_form_m n → Rt_form_m n → Rt_form_m n
  | existsR {n} : Rt_form_m (n+1) → Rt_form_m n
  | forallR {n} : Rt_form_m (n+1) → Rt_form_m n

variable {M : Structure.{u}}

noncomputable def Rt_truth_d (A B : M.Domain) : {n : Nat} → Rt_form_m n → (Fin n → M.Domain) → Prop
  | _, .falsum, _ => False
  | _, .equal i j, v => v i = v j
  | _, .member i j, v => M.mem (v i) (v j)
  | _, .holds i, v => M.mem (v i) A
  | _, .bounded φ _ _, v => Formula.satisfies ⟨v,fun _ => A⟩ φ
  | _, .neg φ, v => ¬ Rt_truth_d A B φ v
  | _, .conj φ ψ, v => Rt_truth_d A B φ v ∧ Rt_truth_d A B ψ v
  | _, .existsR φ, v => ∃ x, M.mem x B ∧ Rt_truth_d A B φ (Fin.cases x v)
  | _, .forallR φ, v => ∀ x, M.mem x B → Rt_truth_d A B φ (Fin.cases x v)

/-- 两个背景词在进入绑定槽时同时弱化，实参数沿原顺序移位。 -/
noncomputable def rt_lower_m : {n d : Nat} → Rt_form_m n → Term d → Term d → (Fin n → Term d) → Formula 1 d
  | _, _, .falsum, _, _, _ => .falsum
  | _, _, .equal i j, _, _, v => Formula.extensionalEq (v i) (v j)
  | _, _, .member i j, _, _, v => .mem (v i) (v j)
  | _, _, .holds i, A, _, v => .mem (v i) A
  | _, _, .bounded φ _ _, _, _, v => φ.bind v
  | _, _, .neg φ, A, B, v => .neg (rt_lower_m φ A B v)
  | _, _, .conj φ ψ, A, B, v => .conj (rt_lower_m φ A B v) (rt_lower_m ψ A B v)
  | _, _, .existsR φ, A, B, v => Formula.existsMem B
      (rt_lower_m φ A.weaken B.weaken (Fin.cases .newest (fun i => (v i).weaken)))
  | _, _, .forallR φ, A, B, v => Formula.forallMem B
      (rt_lower_m φ A.weaken B.weaken (Fin.cases .newest (fun i => (v i).weaken)))

theorem rt_lower_delta_l {n d : Nat} (φ : Rt_form_m n) (a b : Term d) (v : Fin n → Term d) :
    (rt_lower_m φ a b v).IsDelta0 := by
  induction φ generalizing d with
  | falsum => exact .falsum
  | equal i j => exact .atom _ _ _
  | member i j => exact .mem _ _
  | holds i => exact .mem _ _
  | bounded φ _ h => exact h.bind_l _
  | neg φ ih => exact .neg (ih ..)
  | conj φ ψ ih jh => exact .conj (ih ..) (jh ..)
  | existsR φ ih => exact .existsMem _ (ih ..)
  | forallR φ ih => exact .forallMem _ (ih ..)

theorem rt_lower_closed_l {n d : Nat} (φ : Rt_form_m n) (a b : Term d) (v : Fin n → Term d)
    (ha : a.freeSupport = []) (hb : b.freeSupport = []) (hv : ∀ i, (v i).freeSupport = []) :
    (rt_lower_m φ a b v).FreeClosed := by
  induction φ generalizing d with
  | falsum => exact trivial
  | equal i j => exact Fin.cases (hv i) (Fin.cases (hv j) (fun i => Fin.elim0 i))
  | member i j => exact ⟨hv i,hv j⟩
  | holds i => exact ⟨hv i,ha⟩
  | bounded φ h _ => exact (Definitional.Formula.freeClosed_bind_iff_of_closed _ hv φ).mpr h
  | neg φ ih => exact ih a b v ha hb hv
  | conj φ ψ ih jh => exact ⟨ih a b v ha hb hv,jh a b v ha hb hv⟩
  | existsR φ ih =>
    exact ⟨⟨rfl,by simpa using hb⟩,ih _ _ _ (by simpa using ha) (by simpa using hb) (Fin.cases rfl (fun i => by simpa using hv i))⟩
  | forallR φ ih =>
    exact ⟨⟨rfl,by simpa using hb⟩,ih _ _ _ (by simpa using ha) (by simpa using hb) (Fin.cases rfl (fun i => by simpa using hv i))⟩

theorem rt_lower_sat_l (hE : Extensional M) {n d : Nat} (φ : Rt_form_m n) (ρ : Env M d)
    (a b : Term d) (v : Fin n → Term d) :
    Formula.satisfies ρ (rt_lower_m φ a b v) ↔ Rt_truth_d (a.eval ρ) (b.eval ρ) φ (fun i => (v i).eval ρ) := by
  induction φ generalizing d with
  | falsum => exact Formula.satisfies_falsum_iff _
  | equal i j => exact Formula.satisfies_extensionalEq_iff_eq hE _ _ _
  | member i j => exact Formula.satisfies_mem_iff _ _ _
  | holds i => exact Formula.satisfies_mem_iff _ _ _
  | bounded φ hc _ =>
    exact (Formula.satisfies_bind ρ v φ).trans (Formula.closed_env_l φ hc rfl)
  | neg φ ih => exact (Formula.satisfies_neg_iff _ _).trans (not_congr (ih ..))
  | conj φ ψ ih jh => exact (Formula.satisfies_conj_iff _ _ _).trans (and_congr (ih ..) (jh ..))
  | @existsR n φ ih =>
    refine (Formula.satisfies_existsMem_iff ..).trans (exists_congr fun x => and_congr_right fun _ => ?_)
    let w : Fin (n+1) → Term (d+1) := Fin.cases .newest (fun j => (v j).weaken)
    have val : (fun i => (w i).eval (ρ.push x)) =
        Fin.cases x (fun i => (v i).eval ρ) := funext (Fin.cases rfl (fun _ => by
          simp only [w,Fin.cases_succ,Definitional.Term.eval_weaken]))
    simpa only [val,Definitional.Term.eval_weaken] using ih (ρ.push x) a.weaken b.weaken w
  | @forallR n φ ih =>
    refine (Formula.satisfies_forallMem_iff ..).trans (forall_congr' fun x => forall_congr' fun _ => ?_)
    let w : Fin (n+1) → Term (d+1) := Fin.cases .newest (fun j => (v j).weaken)
    have val : (fun i => (w i).eval (ρ.push x)) =
        Fin.cases x (fun i => (v i).eval ρ) := funext (Fin.cases rfl (fun _ => by
          simp only [w,Fin.cases_succ,Definitional.Term.eval_weaken]))
    simpa only [val,Definitional.Term.eval_weaken] using ih (ρ.push x) a.weaken b.weaken w

/-- 只需固定实数量词的实际域，整个模板的真假便沿满成员嵌入保持。 -/
theorem rt_truth_image_l {N : Structure.{v}} (hM : Extensional M) (hN : Extensional N)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, N.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {n : Nat} (φ : Rt_form_m n) (A B : M.Domain) (v : Fin n → M.Domain) :
    Rt_truth_d A B φ v ↔ Rt_truth_d (e A) (e B) φ (e ∘ v) := by
  let ρ : Env M (n+2) := ⟨Fin.cases A (Fin.cases B v),fun _ => A⟩
  let τ (i : Fin n) : Term (n+2) := .bound i.succ.succ
  exact (rt_lower_sat_l hM φ ρ (.bound 0) (.bound 1) τ).symm.trans
    ((delta0_image_l e ei ef (rt_lower_delta_l φ (.bound 0) (.bound 1) τ) ρ).trans
      (rt_lower_sat_l hN φ (image_env_l e ρ) (.bound 0) (.bound 1) τ))

/-- 固定集合谓词与实数域占前两槽，其余槽只保存输入的实数。 -/
noncomputable def rt_arguments_l {X : Type v} {n : Nat} (a b : X) (v : Fin n → X) : Fin (n+2) → X :=
  Fin.cases a (Fin.cases b v)

variable (z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP z)

/-- 一个模板只编译一次。编号、真假判定及新的量词赋值由原内部编译器产生。 -/
theorem rt_form_code_l {ω X c R A B : M.Domain} (hw : M.IsOmega ω) (src : Smem_d I c X R)
    (tr : M.TransitiveSet X) (aX : M.mem A X) (bX : M.mem B X) {d : Nat} (φ : Rt_form_m d) :
    ∃ a n F k, Sformula_d I ω a n F k ∧
      ∀ (v : Fin d → M.Domain) (f : M.Domain), (∀ i, M.mem (v i) X) →
        M.IsSetFunctionFromTo I f ω X →
        (∀ i : Fin (d+2), ∀ j, Num_d i.val j → Rd_entry_d j (rt_arguments_l A B v i) f) →
        (Satisfies_d I ω c a f ↔ Rt_truth_d A B φ v) := by
  let τ (i : Fin d) : Term (d+2) := .bound i.succ.succ
  let ψ := rt_lower_m φ (.bound (0 : Fin (d+2))) (.bound (1 : Fin (d+2))) τ
  have hc : ψ.FreeClosed := rt_lower_closed_l φ _ _ τ rfl rfl (fun _ => rfl)
  obtain_dep ⟨a,n,F,k,w,code,wn,read⟩ := source_compile_l I z hw ψ hc
  obtain_dep ⟨E,space⟩ := ZF.exists_functionSpace z I ω X
  refine_pack ⟨a,n,F,k,code,fun v f vX fn args => ?_⟩
  let N := smdl_structure_l I (R := R) src.1.2.1
  let ξ : Env N (d+2) := ⟨rt_arguments_l ⟨A,aX⟩ ⟨B,bX⟩ (fun i => ⟨v i,vX i⟩),fun _ => ⟨A,aX⟩⟩
  have vals i : (ξ.bound i).val = rt_arguments_l A B v i :=
    Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) i
  have fE := (space f).mpr fn
  exact (satisfies_decode_l I z.1 src.1 code space).trans ((read X R src.1.2.1 E space f fE ξ
    (fun i => (vals i).symm ▸ args i (w i) (wn i))).trans
    ((smem_delta_image_l I src tr (rt_lower_delta_l φ _ _ τ) ξ).trans
      (rt_lower_sat_l z.1 φ (image_env_l Subtype.val ξ) _ _ τ)))

end YesMetaZFC.SetTheory.InnerModel.Relative

import YesMetaZFC.SetTheory.Pmax.Parameter.HCFormula
import YesMetaZFC.SetTheory.Pmax.Parameter.HCCover

/-! # 小模型内部的 HC 公式及实际满足关系 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

/-- 原模型内用可数传递覆盖守卫量词。 -/
noncomputable def kh_counted_m {n} (ω x : Term n) : Formula 1 n :=
  .existsE (.existsE (kc_cover_m ω.weaken.weaken (.bound 1) .newest x.weaken.weaken))

theorem kh_counted_closed_l {n} (ω x : Term n) (hw : ω.freeSupport = []) (hx : x.freeSupport = []) :
    (kh_counted_m ω x).FreeClosed := by
  exact kc_cover_m_freeClosed _ _ _ _ (by simpa using hw) rfl rfl (by simpa using hx)

noncomputable def Kh_form_m.native_l : {n d : Nat} → Kh_form_m n → (Fin n → Term d) → Term d → Term d → Formula 1 d
  | _, _, .falsum, _, _, _ => .falsum
  | _, _, .equal i j, v, _, _ => Formula.extensionalEq (v i) (v j)
  | _, _, .member i j, v, _, _ => .mem (v i) (v j)
  | _, _, .holds i, v, _, A => .mem (v i) A
  | _, _, .neg φ, v, ω, A => .neg (φ.native_l v ω A)
  | _, _, .conj φ ψ, v, ω, A => .conj (φ.native_l v ω A) (ψ.native_l v ω A)
  | _, _, .existsE φ, v, ω, A => .existsE (.conj (kh_counted_m ω.weaken .newest)
      (φ.native_l (Fin.cases .newest (fun i => (v i).weaken)) ω.weaken A.weaken))

theorem Kh_form_m.native_closed_l {n d} (φ : Kh_form_m n) (v : Fin n → Term d) (ω A : Term d)
    (hv : ∀ i, (v i).freeSupport = []) (hw : ω.freeSupport = []) (hA : A.freeSupport = []) :
    (φ.native_l v ω A).FreeClosed := by
  induction φ generalizing d with
  | falsum => exact trivial
  | equal i j => exact (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨hv i,hv j⟩
  | member i j => exact ⟨hv i,hv j⟩
  | holds i => exact ⟨hv i,hA⟩
  | neg _ ih => exact ih v ω A hv hw hA
  | conj _ _ ih jh => exact ⟨ih v ω A hv hw hA,jh v ω A hv hw hA⟩
  | existsE _ ih =>
    exact ⟨kh_counted_closed_l _ _ (by simpa using hw) rfl,
      ih _ _ _ (Fin.cases rfl (fun i => by simpa using hv i)) (by simpa using hw) (by simpa using hA)⟩

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem kh_counted_native_sat_l {D c R : M.Domain} (sm : Smem_d I c D R) (tr : M.TransitiveSet D)
    {n} (ρ : Env (smdl_structure_l I (R := R) sm.1.2.1) n) (ω x : Term n) :
    Formula.satisfies ρ (kh_counted_m ω x) ↔ Kh_counted_in_d D (ω.eval ρ).val (x.eval ρ).val := by
  have sat (T h : (smdl_structure_l I (R := R) sm.1.2.1).Domain) :
      Formula.satisfies ((ρ.push T).push h) (kc_cover_m ω.weaken.weaken (.bound 1) .newest x.weaken.weaken) ↔
        Kc_cover_d (ω.eval ρ).val T.val h.val (x.eval ρ).val := by
    refine (smem_delta_image_l I sm tr (kc_cover_delta_l ..) _).trans ?_
    let e : (smdl_structure_l I (R := R) sm.1.2.1).Domain → M.Domain := Subtype.val
    let ξ := (ρ.push T).push h
    have read := kc_cover_sat_l Z.1 (image_env_l e ξ)
      ω.weaken.weaken (.bound 1) .newest x.weaken.weaken
    rw [eval_image_env_l e ξ ω.weaken.weaken,eval_image_env_l e ξ (.bound 1),
      eval_image_env_l e ξ .newest,eval_image_env_l e ξ x.weaken.weaken] at read
    simpa only [ξ,e,Definitional.Term.eval_weaken,Term.eval_bound_one_push,
      Definitional.Term.eval_newest,Term.eval_bound_zero_push] using read
  simp only [kh_counted_m, Kh_counted_in_d,Formula.satisfies_exists_iff,sat]
  exact ⟨fun ⟨T,h,ok⟩ => ⟨T.val,T.property,h.val,h.property,ok⟩,
    fun ⟨T,tD,h,hD,ok⟩ => ⟨⟨T,tD⟩,⟨h,hD⟩,ok⟩⟩

/-- 编译后的 HC 公式能在同一实际传递行中直接交给分离模式。 -/
theorem Kh_form_m.native_sat_l {D c R : M.Domain} (sm : Smem_d I c D R) (tr : M.TransitiveSet D)
    {n d} (φ : Kh_form_m n) (ρ : Env (smdl_structure_l I (R := R) sm.1.2.1) d)
    (v : Fin n → Term d) (ω A : Term d) :
    Formula.satisfies ρ (φ.native_l v ω A) ↔
      Kh_truth_d (A.eval ρ).val (Kh_counted_in_d D (ω.eval ρ).val) φ (fun i => ((v i).eval ρ).val) := by
  have ext := smem_ext_l I sm.1 sm.2 tr Z.1
  have mem {m} (ρ : Env (smdl_structure_l I (R := R) sm.1.2.1) m) (a b : Term m) :
      Formula.satisfies ρ (.mem a b) ↔ M.mem (a.eval ρ).val (b.eval ρ).val :=
    (Formula.satisfies_mem_iff ..).trans (smem_member_l I sm.1 sm.2 ..)
  induction φ generalizing d with
  | falsum => exact Formula.satisfies_falsum_iff ..
  | equal i j =>
    exact (Formula.satisfies_extensionalEq_iff_eq ext ρ ..).trans ⟨congrArg Subtype.val,Subtype.ext⟩
  | member i j => exact mem ρ (v i) (v j)
  | holds i => exact mem ρ (v i) A
  | neg _ ih => exact (Formula.satisfies_neg_iff ..).trans (not_congr (ih ρ v ω A))
  | conj _ _ ih jh => exact (Formula.satisfies_conj_iff ..).trans (and_congr (ih ρ v ω A) (jh ρ v ω A))
  | existsE ψ ih =>
    let v' := Fin.cases (motive := fun _ => Term (d+1)) .newest (fun i => (v i).weaken)
    have one (x : (smdl_structure_l I (R := R) sm.1.2.1).Domain) :
        Formula.satisfies (ρ.push x) (.conj (kh_counted_m ω.weaken .newest)
          (ψ.native_l v' ω.weaken A.weaken)) ↔
          Kh_counted_in_d D (ω.eval ρ).val x.val ∧
          Kh_truth_d (A.eval ρ).val (Kh_counted_in_d D (ω.eval ρ).val) ψ
            (Fin.cases x.val (fun i => ((v i).eval ρ).val)) := by
      have slots : (fun i => ((v' i).eval (ρ.push x)).val) =
          Fin.cases x.val (fun i => ((v i).eval ρ).val) :=
        funext (Fin.cases rfl (fun i => congrArg Subtype.val (Definitional.Term.eval_weaken ..)))
      exact (Formula.satisfies_conj_iff ..).trans (and_congr
        (by simpa only [Definitional.Term.eval_weaken,Definitional.Term.eval_newest] using
          kh_counted_native_sat_l Z sm tr (ρ.push x) ω.weaken .newest)
        (by simpa only [Definitional.Term.eval_weaken,slots] using
          ih (ρ.push x) v' ω.weaken A.weaken))
    exact (Formula.satisfies_exists_iff ..).trans ⟨fun ⟨x,h⟩ => ⟨x.val,(one x).mp h⟩,
      fun ⟨x,hx,h⟩ => ⟨⟨x,hx.mem_l tr⟩,(one ⟨x,hx.mem_l tr⟩).mpr ⟨hx,h⟩⟩⟩

end YesMetaZFC.SetTheory.Pmax

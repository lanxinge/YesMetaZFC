import YesMetaZFC.Model.SetTheory.LevyReflection.Parameters
import YesMetaZFC.SetTheory.Definitional.Project.Predicate

section _merged_0_WitnessSyntax
/-! # 全部有限参数下的见证界公式

用实际 ω 赋值图承载有限参数组，收集时只读取指定的有限坐标。见证界的定义
量化任意参数赋值；公式中的有限量词块精确实现这一量化。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

noncomputable def lr_and_m {d} : {k : Nat} → (Fin k → Formula 1 d) → Formula 1 d
  | 0, _ => .truth
  | k+1, f => .conj (f 0) (lr_and_m (fun i : Fin k => f i.succ))

@[simp] theorem lr_and_closed_l {d k} (f : Fin k → Formula 1 d) (h : ∀ i, (f i).FreeClosed) :
    (lr_and_m f).FreeClosed := by
  induction k with
  | zero => simp only [lr_and_m, Definitional.Formula.FreeClosed]
  | succ k ih =>
    simp only [lr_and_m, Definitional.Formula.FreeClosed]
    exact ⟨h 0, ih (fun i => f i.succ) (fun i => h i.succ)⟩

theorem lr_and_sat_l {d k} (ρ : Env M d) (f : Fin k → Formula 1 d) :
    Formula.satisfies ρ (lr_and_m f) ↔ ∀ i, Formula.satisfies ρ (f i) := by
  induction k with
  | zero => exact (Formula.satisfies_truth_iff ρ).trans ⟨fun _ i => Fin.elim0 i, fun _ => trivial⟩
  | succ k ih =>
    rw [lr_and_m, Formula.satisfies_conj_iff, ih]
    exact ⟨fun h => Fin.cases h.1 h.2, fun h => ⟨h 0, fun i => h i.succ⟩⟩

noncomputable def Lr_bound_d {n} (φ : UnarySchema n) (X Y : M.Domain) : Prop :=
  ∀ ρ : Env M n, (∀ i, M.mem (ρ.bound i) X) → (∃ x, φ.denote ρ x) → ∃ x, M.mem x Y ∧ φ.denote ρ x

theorem Lr_bound_d.mono_l {n} {φ : UnarySchema n} {X Y A B} (h : Lr_bound_d φ X Y)
    (hA : M.MemberSubset A X) (hB : M.MemberSubset Y B) : Lr_bound_d φ A B := by
  intro ρ hρ hx
  obtain_dep ⟨x, hxY, hx⟩ := h ρ (fun i => hA _ (hρ i)) hx
  exact ⟨x, hB x hxY, hx⟩

theorem lr_pred_sat_l {n d} (φ : UnarySchema n) (ρ : Env M d) (p : Fin n → M.Domain) (x : M.Domain) :
    Formula.satisfies ((lr_env_l ρ p).push x)
      (pred_m φ (fun i => (Term.bound ⟨i.val, by omega⟩ : Term (d+n)).weaken) .newest) ↔
        φ.denote ⟨p, ρ.free⟩ x := by
  have hh := pred_sat_l M φ ((lr_env_l ρ p).push x)
    (fun i => (Term.bound ⟨i.val, by omega⟩ : Term (d+n)).weaken) .newest
  simp only [Definitional.Term.eval_weaken, Definitional.Term.eval_newest] at hh
  have he : (⟨fun i => (lr_env_l ρ p).bound ⟨i.val, by omega⟩,
      ((lr_env_l ρ p).push x).free⟩ : Env M n) = ⟨p, ρ.free⟩ := by
    rw [Env.mk.injEq]
    exact ⟨funext (lr_env_bound_l ρ p), lr_env_free_l ρ p⟩
  exact hh.trans (he ▸ Iff.rfl)

noncomputable def lr_bound_m {n d} (φ : UnarySchema n) (X Y : Term d) : Formula 1 d :=
  let ψ := pred_m φ (fun i => (Term.bound ⟨i.val, by omega⟩ : Term (d+n)).weaken) .newest
  lr_all_m n X (.imp (.existsE ψ) (Formula.existsMem (lr_shift_l n Y) ψ))

@[simp] theorem lr_bound_closed_l {n d} (φ : UnarySchema n) (X Y : Term d)
    (hX : X.freeSupport = []) (hY : Y.freeSupport = []) : (lr_bound_m φ X Y).FreeClosed := by
  apply lr_all_closed_l _ _ _ hX
  simp -implicitDefEqProofs only [Definitional.Formula.FreeClosed, Formula.existsMem]
  exact ⟨pred_m_freeClosed _ _ _ (fun _ => rfl) rfl,
    ⟨⟨rfl, by simpa using hY⟩, pred_m_freeClosed _ _ _ (fun _ => rfl) rfl⟩⟩

theorem lr_bound_sat_l {n d} (φ : UnarySchema n) (ρ : Env M d) (X Y : Term d) :
    Formula.satisfies ρ (lr_bound_m φ X Y) ↔ Lr_bound_d φ (X.eval ρ) (Y.eval ρ) := by
  rw [lr_bound_m, lr_all_sat_l]
  simp only [Formula.satisfies_imp_iff, Formula.satisfies_exists_iff, Formula.satisfies_existsMem_iff,
    lr_shift_sat_l, lr_pred_sat_l]
  constructor
  · intro h η hη hx
    exact h η.bound hη hx
  · exact fun h p hp => h ⟨p, ρ.free⟩ hp

noncomputable def Lr_fiber_d {n} (φ : UnarySchema n) (v : Fin n → M.Domain) (X f Y : M.Domain) : Prop :=
  ∀ ρ : Env M n, (∀ i, M.mem (ρ.bound i) X) → (∀ i, M.PairMember I (v i) (ρ.bound i) f) →
    (∃ x, φ.denote ρ x) → ∃ x, M.mem x Y ∧ φ.denote ρ x

noncomputable def lr_fiber_m {n d} (φ : UnarySchema n) (v : Fin n → Term d) (X f Y : Term d) : Formula 1 d :=
  let a : Fin n → Term (d+n) := fun i => .bound ⟨i.val, by omega⟩
  let ψ := pred_m φ (fun i => (a i).weaken) .newest
  lr_all_m n X (.imp
    (lr_and_m (fun i => Formula.orderedPairMem 𝒞 (lr_shift_l n (v i)) (a i) (lr_shift_l n f)))
    (.imp (.existsE ψ) (Formula.existsMem (lr_shift_l n Y) ψ)))

@[simp] theorem lr_fiber_closed_l {n d} (φ : UnarySchema n) (v : Fin n → Term d) (X f Y : Term d)
    (hv : ∀ i, (v i).freeSupport = []) (hX : X.freeSupport = []) (hf : f.freeSupport = [])
    (hY : Y.freeSupport = []) : (lr_fiber_m (𝒞 := 𝒞) φ v X f Y).FreeClosed := by
  apply lr_all_closed_l _ _ _ hX
  simp -implicitDefEqProofs only [Definitional.Formula.FreeClosed, Formula.existsMem]
  refine ⟨lr_and_closed_l _ (fun i => ?_), ?_, ?_⟩
  · exact Formula.orderedPairMem_freeClosed _ _ _ _ (by simpa using hv i) rfl (by simpa using hf)
  · exact pred_m_freeClosed _ _ _ (fun _ => rfl) rfl
  · exact ⟨⟨rfl, by simpa using hY⟩, pred_m_freeClosed _ _ _ (fun _ => rfl) rfl⟩

theorem lr_fiber_sat_l {n d} (φ : UnarySchema n) (ρ : Env M d) (v : Fin n → Term d) (X f Y : Term d) :
    Formula.satisfies ρ (lr_fiber_m (𝒞 := 𝒞) φ v X f Y) ↔
      Lr_fiber_d I φ (fun i => (v i).eval ρ) (X.eval ρ) (f.eval ρ) (Y.eval ρ) := by
  have he : Formula.satisfies ρ (lr_fiber_m (𝒞 := 𝒞) φ v X f Y) ↔
      ∀ p : Fin n → M.Domain, (∀ i, M.mem (p i) (X.eval ρ)) →
        (∀ i, M.PairMember I ((v i).eval ρ) (p i) (f.eval ρ)) →
          (∃ x, φ.denote ⟨p, ρ.free⟩ x) → ∃ x, M.mem x (Y.eval ρ) ∧ φ.denote ⟨p, ρ.free⟩ x := by
    rw [lr_fiber_m, lr_all_sat_l]
    simp only [Formula.satisfies_imp_iff, lr_and_sat_l, Formula.satisfies_orderedPairMem_iff I,
      lr_shift_sat_l, Formula.satisfies_exists_iff, Formula.satisfies_existsMem_iff]
    simp only [Definitional.Term.eval, lr_env_bound_l]
    apply forall_congr'
    intro p
    apply imp_congr_right
    intro hp
    apply imp_congr_right
    intro hf
    exact imp_congr (exists_congr (lr_pred_sat_l φ ρ p))
      (exists_congr fun x => and_congr Iff.rfl (lr_pred_sat_l φ ρ p x))
  refine he.trans ⟨?_, fun h p hp hf => h ⟨p, ρ.free⟩ hp hf⟩
  intro h η hη hf hx
  exact h η.bound hη hf hx

end YesMetaZFC.SetTheory
end _merged_0_WitnessSyntax

section _merged_1_Collection
/-! # ZF 中全部有限参数组的统一见证界

以 X^ω 中的实际赋值图为收集域。每个图的指定有限坐标唯一确定参数，故可收集
各纤维的一件见证，再取并。没有使用对象理论选择公理或外部标准性。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
include I

theorem ZF.lr_bound_exists_l (hZF : M.Models ZF) {ω} (hω : M.IsOmega ω)
    (A : M.Domain) {n} (φ : UnarySchema n) : ∃ Y, Lr_bound_d φ A Y := by
  classical
  obtain ⟨a⟩ := M.nonempty
  obtain_dep ⟨X, hAX⟩ := KP.exists_insert (modelsKP hZF) A a
  have hX : ∃ x, M.mem x X := ⟨a, (hAX a).mpr (Or.inr rfl)⟩
  obtain_dep ⟨v, hv⟩ := Classical.axiomOfChoice (fun i : Fin n => num_exists_l (modelsKP hZF) i.val)
  have hvω i := num_mem_l hZF.1 hω (hv i)
  have hinj : Function.Injective v := fun i j hij => Fin.ext
    (num_injective_l (modelsKP hZF) (hv i) (hij.symm ▸ hv j))
  obtain_dep ⟨E, hE⟩ := exists_functionSpace hZF I ω X
  let ρ : Env M (n+1) := ⟨Fin.cases X v, fun _ => X⟩
  let ψ : BinarySchema (n+1) := {
    code := closedₛ lr_fiber_m (𝒞 := 𝒞) φ (fun i => .bound ⟨i.val+3, by omega⟩) (.bound 2) (.bound 1) .newest }
  have hψ f Y : ψ.denote ρ f Y ↔ Lr_fiber_d I φ v X f Y := readₛ lr_fiber_sat_l I φ _ _ _ _ _
  obtain ⟨C, hC⟩ := collection_exists_d hZF ψ ρ E (by
    intro f hf
    have hf := (hE f).mp hf
    obtain_dep ⟨p, hp⟩ := Classical.axiomOfChoice (fun i => hf.2.2 (v i) (hvω i))
    let η : Env M n := ⟨p, ρ.free⟩
    have same (δ : Env M n) (hd : ∀ i, M.PairMember I (v i) (δ.bound i) f) (x : M.Domain) :
        φ.denote δ x ↔ φ.denote η x :=
      Iff.of_eq (congrArg (Definitional.ClosedFormula.denote (M := M) φ.code)
        (funext (Fin.cases rfl (fun i => (hf.1.2 (v i) (p i) (δ.bound i) (hp i).2 (hd i)).symm))))
    by_cases hex : ∃ x, φ.denote η x
    · obtain_dep ⟨x, hx⟩ := hex
      obtain_dep ⟨Y, hY⟩ := KP.exists_pair (modelsKP hZF) x x
      exact ⟨Y, (hψ f Y).mpr (fun δ _ hd _ => ⟨x, (hY x).mpr (Or.inl rfl), (same δ hd x).mpr hx⟩)⟩
    · obtain_dep ⟨Y, _⟩ := KP.exists_empty (modelsKP hZF)
      exact ⟨Y, (hψ f Y).mpr (fun δ _ hd ⟨x, hx⟩ => (hex ⟨x, (same δ hd x).mp hx⟩).elim)⟩)
  obtain_dep ⟨Y, hY⟩ := KP.exists_union (modelsKP hZF) C
  refine ⟨Y, fun η hη hx => ?_⟩
  have hηX i := (hAX (η.bound i)).mpr (Or.inl (hη i))
  obtain_dep ⟨f, hf, hp⟩ := senv_params_l I hZF hE hX v η.bound hinj hvω hηX
  obtain_dep ⟨Z, hZ, hz⟩ := hC f hf
  obtain_dep ⟨x, hxZ, hφ⟩ := (hψ f Z).mp hz η hηX hp hx
  exact ⟨x, (hY x).mpr ⟨Z, hZ, hxZ⟩, hφ⟩

end YesMetaZFC.SetTheory
end _merged_1_Collection

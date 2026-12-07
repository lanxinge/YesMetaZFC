import YesMetaZFC.SetTheory.Definitional.Project.Predicate

/-! # 有界高度的可定义类树分支模式 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def mb_class_comp_m {n d} (R : BinarySchema n) (e : Fin n → Term d) (x y : Term d) : Formula 1 d :=
  .disj (Formula.extensionalEq x y) (.disj (binary_pred_m R e x y) (binary_pred_m R e y x))

noncomputable def mb_class_levels_m {n d} (T : UnarySchema n) (R H : BinarySchema n)
    (e : Fin n → Term d) (κ : Term d) : Formula 1 d :=
  .conj (.forallE (.imp (pred_m T (fun i => (e i).weaken) .newest)
    (Formula.existsMem κ.weaken (binary_pred_m H (fun i => (e i).weaken.weaken) (.bound 1) .newest))))
    (.forallE (.forallE (Formula.forallMem κ.weaken.weaken (by
      let a := fun i => (e i).weaken.weaken.weaken
      exact .imp (.conj (pred_m T a (.bound 2)) (.conj (pred_m T a (.bound 1))
        (.conj (binary_pred_m H a (.bound 2) .newest) (.conj (binary_pred_m H a (.bound 1) .newest)
          (mb_class_comp_m R a (.bound 2) (.bound 1)))))) (Formula.extensionalEq (.bound 2) (.bound 1))))))

noncomputable def mb_class_chain_m {n d} (T : UnarySchema n) (R : BinarySchema n) (e : Fin n → Term d) (B : Term d) : Formula 1 d :=
  .conj (Formula.forallMem B (pred_m T (fun i => (e i).weaken) .newest))
    (.conj (Formula.forallMem B (Formula.forallMem B.weaken (mb_class_comp_m R (fun i => (e i).weaken.weaken) (.bound 1) .newest)))
      (.forallE (.imp (.conj (pred_m T (fun i => (e i).weaken) .newest)
        (Formula.forallMem B.weaken (mb_class_comp_m R (fun i => (e i).weaken.weaken) (.bound 1) .newest)))
        (.mem .newest B.weaken))))

/-- 树节点、序关系和高度都是任意有限参数的原公式。 -/
noncomputable def mb_class_branch_m {n d} (T : UnarySchema n) (R H : BinarySchema n)
    (e : Fin n → Term d) (κ : Term d) : Formula 1 d :=
  .imp (mb_class_levels_m T R H e κ) (.existsE (mb_class_chain_m T R (fun i => (e i).weaken) .newest))

theorem mb_class_branch_closed_l {n d} (T : UnarySchema n) (R H : BinarySchema n)
    (e : Fin n → Term d) (κ : Term d) (he : ∀ i, (e i).freeSupport = []) (hk : κ.freeSupport = []) :
    (mb_class_branch_m T R H e κ).FreeClosed := by
  simp -implicitDefEqProofs [mb_class_branch_m,mb_class_levels_m,mb_class_chain_m,mb_class_comp_m,
    Definitional.Formula.FreeClosed,he,hk]

noncomputable def Mb_class_comp_d {n} (R : BinarySchema n) (ρ : Env M n) (x y : M.Domain) : Prop :=
  x = y ∨ R.denote ρ x y ∨ R.denote ρ y x

noncomputable def Mb_class_levels_d {n} (T : UnarySchema n) (R H : BinarySchema n) (ρ : Env M n) (κ : M.Domain) : Prop :=
  (∀ x, T.denote ρ x → ∃ i, M.mem i κ ∧ H.denote ρ x i) ∧
  ∀ x y i, M.mem i κ → T.denote ρ x → T.denote ρ y → H.denote ρ x i → H.denote ρ y i →
    Mb_class_comp_d R ρ x y → x = y

noncomputable def Mb_class_chain_d {n} (T : UnarySchema n) (R : BinarySchema n) (ρ : Env M n) (B : M.Domain) : Prop :=
  (∀ x, M.mem x B → T.denote ρ x) ∧
  (∀ x, M.mem x B → ∀ y, M.mem y B → Mb_class_comp_d R ρ x y) ∧
  ∀ x, T.denote ρ x → (∀ y, M.mem y B → Mb_class_comp_d R ρ x y) → M.mem x B

theorem mb_class_branch_sat_l (ext : Extensional M) {n d} (ρ : Env M d) (T : UnarySchema n) (R H : BinarySchema n)
    (e : Fin n → Term d) (κ : Term d) :
    Formula.satisfies ρ (mb_class_branch_m T R H e κ) ↔
      let η : Env M n := ⟨fun i => (e i).eval ρ,ρ.free⟩
      Mb_class_levels_d T R H η (κ.eval ρ) → ∃ B, Mb_class_chain_d T R η B := by
  simp only [mb_class_branch_m,mb_class_levels_m,mb_class_chain_m,mb_class_comp_m,
    Formula.satisfies_imp_iff,Formula.satisfies_conj_iff,Formula.satisfies_disj_iff,
    Formula.satisfies_forall_iff,Formula.satisfies_forallMem_iff,Formula.satisfies_existsMem_iff,
    Formula.satisfies_exists_iff,Formula.satisfies_mem_iff,Formula.satisfies_extensionalEq_iff_eq ext,
    pred_sat_l M,binary_pred_sat_l,Definitional.Term.eval_weaken, Definitional.Term.eval_newest,
    Definitional.Project.Term.eval_bound_one_push, Definitional.Project.Term.eval_bound_two_push,
    Mb_class_levels_d,Mb_class_chain_d,Mb_class_comp_d]
  exact imp_congr (and_congr Iff.rfl ⟨fun h x y i hi hx hy ix iy c => h x y i hi ⟨hx,hy,ix,iy,c⟩,
    fun h x y i hi p => h x y i hi p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2⟩)
    (exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl
      ⟨fun h x hx tag => h x ⟨hx,tag⟩,fun h x p => h x p.1 p.2⟩))

/-- 记录以 κ 为高度界的全部可定义类分支实例。 -/
noncomputable def Mb_branch_schema_d (M : Structure) (κ : M.Domain) : Prop :=
  ∀ {n} (T : UnarySchema n) (R H : BinarySchema n) (ρ : Env M n),
    Mb_class_levels_d T R H ρ κ → ∃ B, Mb_class_chain_d T R ρ B

end YesMetaZFC.SetTheory.Pmax

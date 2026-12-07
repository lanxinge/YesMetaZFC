import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerTruth

/-! # 普通超幂原始商的真实 Łoś 与 ZFC 模型性

对外部给定的全部纯原公式归纳。否定和存在量词分别消费已经构造的真值集合二择
与地面见证函数；量词中的任意商元素只在 Prop 内消去代表。先证明完整真值
对应，再由地面外延性推出商的真实外延性，最后逐条运输 ZFC 原句。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
/-- 任意完整代表商满足同一 Łoś 归纳。旧测度商和真实泛型商共用地面的见证函数。 -/
theorem nu_los_representatives_l {κ : M.Domain} {U : M.Domain → Prop} (hU : Nu_filter_d κ U)
    {Q : Structure.{u}} (q : Nu_rep_m I κ → Q.Domain) (onto : Function.Surjective q)
    (mem : ∀ f g, Q.mem (q f) (q g) ↔ Nu_pred_atom_d I U M.mem f g)
    {n : Nat} (φ : Formula 0 n) (hφ : φ.FreeClosed)
    (r : Fin n → Nu_rep_m I κ) (ρ : Env Q n)
    (values : ∀ i, ρ.bound i = q (r i)) (o : M.Domain) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ φ ↔ Nu_holds_d hZF U φ r o := by
  induction φ <;> simp only [Definitional.Formula.FreeClosed] at hφ
  case truth => exact ⟨fun _ => nu_holds_true_l hZF hU r o, fun _ => True.intro⟩
  case falsum => exact ⟨False.elim, fun h => nu_holds_false_l hZF hU r o h⟩
  case mem s t =>
    cases s with
    | free i => cases hφ.1
    | bound i =>
      cases t with
      | free j => cases hφ.2
      | bound j =>
        change Q.mem (ρ.bound i) (ρ.bound j) ↔ _
        rw [values i, values j]
        exact (mem (r i) (r j)).trans (nu_holds_mem_l hZF hU r o i j).symm
  case atom s h ts => exact (Nat.not_lt_zero _ h).elim
  case neg φ ih =>
    exact (not_congr (ih hφ r ρ values)).trans (nu_holds_neg_l hZF hU φ hφ r o).symm
  case conj φ ψ ih jh =>
    exact (and_congr (ih hφ.1 r ρ values) (jh hφ.2 r ρ values)).trans (nu_holds_and_l hZF hU φ ψ r o).symm
  case disj φ ψ ih jh =>
    exact (or_congr (ih hφ.1 r ρ values) (jh hφ.2 r ρ values)).trans
      (nu_holds_or_l hZF hU φ ψ hφ.1 hφ.2 r o).symm
  case imp φ ψ ih jh =>
    exact (imp_congr (ih hφ.1 r ρ values) (jh hφ.2 r ρ values)).trans
      (nu_holds_imp_l hZF hU φ ψ hφ.1 hφ.2 r o).symm
  case iff φ ψ ih jh =>
    exact (iff_congr (ih hφ.1 r ρ values) (jh hφ.2 r ρ values)).trans
      (nu_holds_iff_l hZF hU φ ψ hφ.1 hφ.2 r o).symm
  case existsE φ ih =>
    apply Iff.trans ?_ (nu_holds_exists_l hZF hU hZFC φ hφ r o).symm
    change (∃ a, Definitional.Semantics.satisfies Semantics.interpretation (ρ.push a) φ) ↔ _
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨s,rfl⟩ := onto a
      exact ⟨s,(ih hφ (Fin.cases s r) (ρ.push (q s)) (Fin.cases rfl values)).mp ha⟩
    · rintro ⟨s,hs⟩
      exact ⟨q s,(ih hφ (Fin.cases s r) (ρ.push (q s)) (Fin.cases rfl values)).mpr hs⟩
  case forallE φ ih =>
    apply Iff.trans ?_ (nu_holds_all_l hZF hU hZFC φ hφ r o).symm
    change (∀ a, Definitional.Semantics.satisfies Semantics.interpretation (ρ.push a) φ) ↔ _
    constructor
    · intro h s
      exact (ih hφ (Fin.cases s r) (ρ.push (q s)) (Fin.cases rfl values)).mp (h _)
    · intro h a
      obtain ⟨s,rfl⟩ := onto a
      exact (ih hφ (Fin.cases s r) (ρ.push (q s)) (Fin.cases rfl values)).mpr (h s)

variable {κ U : M.Domain} (hU : FilterZF.Maximal_d (ℳ := M) κ U)
local_alias "N" => nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (And.left hU) (ZFC.models_zf_l hZFC)
include hU

theorem nu_los_l {n : Nat} (φ : Formula 0 n) (hφ : φ.FreeClosed)
    (r : Fin n → Nu_rep_m I κ) (ρ : Env (N) n)
    (values : ∀ i, ρ.bound i = nu_class_l I hU.1 (r i)) (o : M.Domain) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ φ ↔ Nu_holds_d hZF (fun A => M.mem A U) φ r o :=
  nu_los_representatives_l hZFC (nu_filter_l hZF hU) (nu_class_l I hU.1)
    (fun a => Quotient.exists_rep a) (fun _ _ => Iff.rfl) φ hφ r ρ values o

/-- 原始商真正外延：纯语言的同前驱公式经 Łoś 回到地面实际相等。 -/
theorem nu_extensional_l : Extensional (N) := by
  refine ⟨fun q p same => ?_⟩
  induction q using Quotient.inductionOn with
  | h s =>
    induction p using Quotient.inductionOn with
    | h t =>
      obtain ⟨o⟩ := M.nonempty
      let r : Fin 2 → Nu_rep_m I κ := Fin.cases s (Fin.cases t Fin.elim0)
      let ρ : Env (N) 2 := ⟨fun i => nu_class_l I hU.1 (r i), fun _ => nu_class_l I hU.1 s⟩
      let φ : Formula 0 2 := st_eq_m (.bound 0) (.bound 1)
      have raw : Definitional.Semantics.satisfies Semantics.interpretation ρ φ :=
        (source_core_sat_l (Formula.extensionalEq (.bound 0) (.bound 1)) ρ).mpr same
      have holds := (nu_los_l hZFC hU φ (st_eq_closed_l _ _ rfl rfl) r ρ
        (fun _ => rfl) o).mp raw
      obtain_dep ⟨a, ha, truth⟩ := holds
      apply Quotient.sound (s := nu_setoid_l I hU.1)
      refine ⟨a, ha, fun z hz => ?_⟩
      obtain_dep ⟨w, hw, h⟩ := truth z hz
      exact ⟨w 0, w 1, hw 0, hw 1, (st_eq_sat_l hZF.1 (⟨w, fun _ => o⟩ : Env M 2) (.bound 0) (.bound 1)).mp h⟩

/-- 普通超幂原始商实际满足地面 ZFC；此结论不以任何 N 模型性为输入。 -/
theorem nu_models_zfc_l : (N).Models ZFC := by
  refine ⟨nu_extensional_l hZFC hU, ?_⟩
  intro sentence hs free
  obtain ⟨o⟩ := M.nonempty
  let r : Fin 0 → Nu_rep_m I κ := Fin.elim0
  let ρ : Env (N) 0 := ⟨Fin.elim0, free⟩
  let φ := source_core_l sentence.formula
  have hφ := source_core_closed_l sentence.formula sentence.freeClosed
  have ground : Definitional.Semantics.satisfies Semantics.interpretation
      (⟨Fin.elim0, fun _ => o⟩ : Env M 0) φ :=
    (source_core_sat_l sentence.formula _).mpr (hZFC.2 sentence hs (fun _ => o))
  have holds : Nu_holds_d hZF (fun A => M.mem A U) φ r o :=
    ⟨κ, hU.1.2.1, fun _ _ => ⟨Fin.elim0, fun i => Fin.elim0 i, ground⟩⟩
  exact (source_core_sat_l sentence.formula ρ).mp
    ((nu_los_l hZFC hU φ hφ r ρ (fun i => Fin.elim0 i) o).mpr holds)

theorem nu_models_kpi_l : (N).Models KPi :=
  ZF.models_kpi_l (ZFC.models_zf_l (nu_models_zfc_l hZFC hU))

/-- 常值关系式 J 对全部有限参数原公式初等，不选择一个宿主 J 函数。 -/
theorem nu_elementary_l {n : Nat} (φ : Formula 0 n) (hφ : φ.FreeClosed)
    (ρ : Env M n) (η : Env (N) n)
    (images : ∀ i, Nu_image_d I hU.1 (ρ.bound i) (η.bound i)) :
    Definitional.Semantics.satisfies Semantics.interpretation η φ ↔
      Definitional.Semantics.satisfies Semantics.interpretation ρ φ := by
  obtain_dep ⟨r, hr⟩ := wt_collect_l (α := Nu_rep_m I κ)
    (P := fun i r => Nu_const_d I (ρ.bound i) r ∧ nu_class_l I hU.1 r = η.bound i) images
  obtain ⟨o⟩ := M.nonempty
  apply (nu_los_l hZFC hU φ hφ r η (fun i => (hr i).2.symm) o).trans
  constructor
  · rintro ⟨a, ha, truth⟩
    obtain_dep ⟨z, hz⟩ := hU.2.1 a ha
    obtain_dep ⟨w, hw, ht⟩ := truth z hz
    have same : w = ρ.bound := funext fun i =>
      (r i).function.2 z (w i) (ρ.bound i) (hw i) ((hr i).1 z (hU.1.1 a ha z hz))
    exact (pure_closed_env_l φ hφ same).mp ht
  · intro ht
    exact ⟨κ, hU.1.2.1, fun z hz => ⟨ρ.bound,
      fun i => (hr i).1 z hz,
      (pure_closed_env_l φ hφ (ρ := (⟨ρ.bound, fun _ => o⟩ : Env M n)) (η := ρ) rfl).mpr ht⟩⟩

/-- 项目原公式先纯展开，再由同一真实 J 的初等性读取。 -/
theorem nu_project_elementary_l {n : Nat} (φ : Formula 1 n) (hφ : φ.FreeClosed)
    (ρ : Env M n) (η : Env (N) n)
    (images : ∀ i, Nu_image_d I hU.1 (ρ.bound i) (η.bound i)) :
    Formula.satisfies η φ ↔ Formula.satisfies ρ φ :=
  (source_core_sat_l φ η).symm.trans
    ((nu_elementary_l hZFC hU (source_core_l φ)
      (source_core_closed_l φ hφ) ρ η images).trans (source_core_sat_l φ ρ))

end YesMetaZFC.SetTheory.LargeCardinal

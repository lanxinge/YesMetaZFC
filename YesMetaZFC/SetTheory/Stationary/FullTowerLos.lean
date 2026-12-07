import YesMetaZFC.SetTheory.Stationary.FullTowerForcing

/-! # 原始全塔商的真实 Łoś 与 ZFC 模型性

对外部给定的全部纯原公式归纳。否定和存在量词分别消费已经构造的二择稠密集
与地面见证函数；量词中的任意商元素只在 Prop 内消去代表。先证明完整真值
对应，再由地面外延性推出商的真实外延性，最后逐条运输 ZFC 原句。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω δ V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω) (hV : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ V)
  (carrier : Ft_refines_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
local_alias "N" => ft_structure_l (ZFC.models_zf_l hZFC) order generic
include hω hV carrier order generic

/-- 覆盖全部外部有限参数纯公式；不限制复杂度，也不假设商良基。 -/
theorem ft_los_l {n : Nat} (φ : Formula 0 n) (hφ : φ.FreeClosed)
    (r : Fin n → Ft_rep_m I G) (ρ : Env (N) n)
    (values : ∀ i, ρ.bound i = ft_class_l hZF order generic (r i)) (o : M.Domain) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ φ ↔ Ft_holds_d hZF φ r o := by
  induction φ <;> simp only [Definitional.Formula.FreeClosed] at hφ
  case truth => exact ⟨fun _ => ft_holds_true_l hZF order generic r o, fun _ => True.intro⟩
  case falsum => exact ⟨False.elim, fun h => ft_holds_false_l hZF carrier generic r o h⟩
  case mem s t =>
    cases s with
    | free i => cases hφ.1
    | bound i =>
      cases t with
      | free j => cases hφ.2
      | bound j =>
        change ft_member_d hZF order generic (ρ.bound i) (ρ.bound j) ↔ _
        rw [values i, values j]
        exact (ft_holds_mem_l hZF order generic r o i j).symm
  case atom s h ts => exact (Nat.not_lt_zero _ h).elim
  case neg φ ih =>
    exact (not_congr (ih hφ r ρ values)).trans (ft_holds_neg_l hZF hω hV carrier order generic φ hφ r o).symm
  case conj φ ψ ih jh =>
    exact (and_congr (ih hφ.1 r ρ values) (jh hφ.2 r ρ values)).trans (ft_holds_and_l hZF order generic φ ψ r o).symm
  case disj φ ψ ih jh =>
    exact (or_congr (ih hφ.1 r ρ values) (jh hφ.2 r ρ values)).trans
      (ft_holds_or_l hZF hω hV carrier order generic φ ψ hφ.1 hφ.2 r o).symm
  case imp φ ψ ih jh =>
    exact (imp_congr (ih hφ.1 r ρ values) (jh hφ.2 r ρ values)).trans
      (ft_holds_imp_l hZF hω hV carrier order generic φ ψ hφ.1 hφ.2 r o).symm
  case iff φ ψ ih jh =>
    exact (iff_congr (ih hφ.1 r ρ values) (jh hφ.2 r ρ values)).trans
      (ft_holds_iff_l hZF hω hV carrier order generic φ ψ hφ.1 hφ.2 r o).symm
  case existsE φ ih =>
    apply Iff.trans ?_ (ft_holds_exists_l hZF hZFC φ hφ r o).symm
    change (∃ q, Definitional.Semantics.satisfies Semantics.interpretation (ρ.push q) φ) ↔ _
    constructor
    · rintro ⟨q, hq⟩
      induction q using Quotient.inductionOn with
      | h s =>
        exact ⟨s, (ih hφ (Fin.cases s r) (ρ.push (ft_class_l hZF order generic s))
          (Fin.cases rfl (fun i => values i))).mp hq⟩
    · rintro ⟨s, hs⟩
      exact ⟨ft_class_l hZF order generic s, (ih hφ (Fin.cases s r)
        (ρ.push (ft_class_l hZF order generic s)) (Fin.cases rfl (fun i => values i))).mpr hs⟩
  case forallE φ ih =>
    apply Iff.trans ?_ (ft_holds_all_l hZF hω hV carrier order generic hZFC φ hφ r o).symm
    change (∀ q, Definitional.Semantics.satisfies Semantics.interpretation (ρ.push q) φ) ↔ _
    constructor
    · intro h s
      exact (ih hφ (Fin.cases s r) (ρ.push (ft_class_l hZF order generic s))
        (Fin.cases rfl (fun i => values i))).mp (h _)
    · intro h q
      induction q using Quotient.inductionOn with
      | h s => exact (ih hφ (Fin.cases s r) (ρ.push (ft_class_l hZF order generic s))
          (Fin.cases rfl (fun i => values i))).mpr (h s)

/-- 原始商真正外延：纯语言的同前驱公式经 Łoś 回到地面实际相等。 -/
theorem ft_extensional_l : Extensional (N) := by
  refine ⟨fun q p same => ?_⟩
  induction q using Quotient.inductionOn with
  | h s =>
    induction p using Quotient.inductionOn with
    | h t =>
      obtain ⟨o⟩ := M.nonempty
      let r : Fin 2 → Ft_rep_m I G := Fin.cases s (Fin.cases t Fin.elim0)
      let ρ : Env (N) 2 := ⟨fun i => ft_class_l hZF order generic (r i), fun _ => ft_class_l hZF order generic s⟩
      let φ : Formula 0 2 := st_eq_m (.bound 0) (.bound 1)
      have raw : Definitional.Semantics.satisfies Semantics.interpretation ρ φ :=
        (source_core_sat_l (Formula.extensionalEq (.bound 0) (.bound 1)) ρ).mpr same
      have holds := (ft_los_l hZFC hω hV carrier order generic φ (st_eq_closed_l _ _ rfl rfl) r ρ
        (fun _ => rfl) o).mp raw
      obtain_dep ⟨a, ha, cover, truth⟩ := holds
      apply Quotient.sound (s := ft_setoid_l hZF order generic)
      refine ⟨a, ha, cover 0, cover 1, fun z hz => ?_⟩
      obtain_dep ⟨w, hw, h⟩ := truth z hz
      exact ⟨w 0, w 1, hw 0, hw 1, (st_eq_sat_l hZF.1 (⟨w, fun _ => o⟩ : Env M 2) (.bound 0) (.bound 1)).mp h⟩

/-- 原始全塔商实际满足地面 ZFC；此结论不以任何 N 模型性为输入。 -/
theorem ft_models_zfc_l : (N).Models ZFC := by
  refine ⟨ft_extensional_l hZFC hω hV carrier order generic, ?_⟩
  intro sentence hs free
  obtain ⟨o⟩ := M.nonempty
  let r : Fin 0 → Ft_rep_m I G := Fin.elim0
  let ρ : Env (N) 0 := ⟨Fin.elim0, free⟩
  let φ := source_core_l sentence.formula
  have hφ := source_core_closed_l sentence.formula sentence.freeClosed
  have ground : Definitional.Semantics.satisfies Semantics.interpretation
      (⟨Fin.elim0, fun _ => o⟩ : Env M 0) φ :=
    (source_core_sat_l sentence.formula _).mpr (hZFC.2 sentence hs (fun _ => o))
  obtain_dep ⟨a, ha⟩ := generic.inhabited
  have holds : Ft_holds_d hZF φ r o :=
    ⟨a, ha, fun i => Fin.elim0 i, fun _ _ => ⟨Fin.elim0, fun i => Fin.elim0 i, ground⟩⟩
  exact (source_core_sat_l sentence.formula ρ).mp
    ((ft_los_l hZFC hω hV carrier order generic φ hφ r ρ (fun i => Fin.elim0 i) o).mpr holds)

theorem ft_models_kpi_l : (N).Models KPi :=
  ZF.models_kpi_l (ZFC.models_zf_l (ft_models_zfc_l hZFC hω hV carrier order generic))

/-- 常值关系式 J 对全部有限参数原公式初等，不选择一个宿主 J 函数。 -/
theorem ft_elementary_l {n : Nat} (φ : Formula 0 n) (hφ : φ.FreeClosed)
    (ρ : Env M n) (η : Env (N) n)
    (images : ∀ i, Ft_image_d hZF order generic (ρ.bound i) (η.bound i)) :
    Definitional.Semantics.satisfies Semantics.interpretation η φ ↔
      Definitional.Semantics.satisfies Semantics.interpretation ρ φ := by
  obtain_dep ⟨r, hr⟩ := wt_collect_l (α := Ft_rep_m I G)
    (P := fun i r => Ft_const_d I (ρ.bound i) r ∧ ft_class_l hZF order generic r = η.bound i) images
  obtain ⟨o⟩ := M.nonempty
  apply (ft_los_l hZFC hω hV carrier order generic φ hφ r η (fun i => (hr i).2.symm) o).trans
  constructor
  · rintro ⟨a, ha, cover, truth⟩
    obtain_dep ⟨_,_,_,_,hs⟩ := carrier.valid a (generic.proper a ha).1
    obtain_dep ⟨z, hz⟩ := hs.2.2.1
    obtain_dep ⟨w, hw, ht⟩ := truth z hz
    have same : w = ρ.bound := funext fun i =>
      (r i).eval_unique_l I hZF.1 (hw i) ((hr i).1.eval_l hZF (cover i) hz)
    exact (pure_closed_env_l φ hφ same).mp ht
  · intro ht
    obtain_dep ⟨a, ha, cover⟩ := ft_common_reps_l hZF order generic r
    exact ⟨a, ha, cover, fun z hz => ⟨ρ.bound,
      fun i => (hr i).1.eval_l hZF (cover i) hz,
      (pure_closed_env_l φ hφ (ρ := (⟨ρ.bound, fun _ => o⟩ : Env M n)) (η := ρ) rfl).mpr ht⟩⟩

/-- 项目原公式先纯展开，再由同一真实 J 的初等性读取。 -/
theorem ft_project_elementary_l {n : Nat} (φ : Formula 1 n) (hφ : φ.FreeClosed)
    (ρ : Env M n) (η : Env (N) n)
    (images : ∀ i, Ft_image_d hZF order generic (ρ.bound i) (η.bound i)) :
    Formula.satisfies η φ ↔ Formula.satisfies ρ φ :=
  (source_core_sat_l φ η).symm.trans
    ((ft_elementary_l hZFC hω hV carrier order generic (source_core_l φ)
      (source_core_closed_l φ hφ) ρ η images).trans (source_core_sat_l φ ρ))

end YesMetaZFC.SetTheory.Stationary

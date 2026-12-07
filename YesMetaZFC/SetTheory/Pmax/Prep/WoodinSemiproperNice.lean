import YesMetaZFC.Model.Forcing.Truth.ClosedReading
import YesMetaZFC.SetTheory.Pmax.Prep.LevyCardinals
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinBudget
import YesMetaZFC.Model.Forcing.Stage.AntichainChoice
import YesMetaZFC.Model.Forcing.Check.Order
import YesMetaZFC.SetTheory.Card.SmallUnion
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # §7.3a Woodin 半适当反射的 nice 名称阵列与反链混合回拉

为 `PMAX_MAXIMALITY.md` §7.3 提供名称基础设施：
1. `Ns_predense_fam_d`：任意 `κ`-平稳集皆能与族中某个成员存在平稳交的 `NS_κ⁺` 预稠密族，
   及沿双射 `∈`-同构的保真传递引理 `prep_iso_stationary_l`、`iso_ns_predense_fam_l`；
2. `Lcoll_nice_sub_d`：`Coll(ω₁, < B)` 中关于 `κ` 子集的 nice 名称，及其在
   `V_δ` 秩窗口中的驻留与沿因子分解 `lcoll_factor_agree_l` 的一致性 `lcoll_nice_sub_factor_l`；
3. `Ns_nice_fam_name_d`、`Ns_nice_array_d` 与 `Ns_array_pred_d`：ω×η 阶 nice 名称阵列
   及可传入 `woodin_budget_l`（`wd_budget_other_entry_l`）的标签编码谓词；
4. `lcoll_nice_sub_from_ext_l` 与 `ns_nice_array_from_ext_l`：在 `M[G]` 扩张中通过
   极大不相容反链 `A_perp` 混合把任意可数个 `NS_{e(κ)}⁺` 预稠密族回拉为落入 `V_η` 的 nice 阵列。
-/

namespace YesMetaZFC.SetTheory.Pmax.Prep
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.LargeCardinal
open YesMetaZFC.SetTheory.InnerModel
universe u
variable {M : Structure.{u}}

section NsPredense

/-- `κ` 以下子集族 `A ⊆ 𝒫(κ)` 是 `NS_κ⁺` 中的预稠密族：
对每个平稳集 `T ⊆ κ`，存在 `B ∈ A` 与平稳集 `Z ⊆ T ∩ B`。 -/
set_predicate Ns_predense_fam_d / ns_predense_fam_m (κ A) in M :=
  ⟪(∀ B ∈ A, B ⊆ κ) ∧ ∀ T, T ⊆ κ → Oc_stationary_d(κ, T) → ∃ B' Z, B' ∈ A ∧ Oc_stationary_d(κ, Z) ∧ Z ⊆ T ∧ Z ⊆ B'⟫

/-- 沿双射 `∈`-同构保持普通序数平稳性（`Oc_stationary_d`）。 -/
theorem prep_iso_stationary_l {E₁ E₂ : Structure.{u}} (φ : E₁.Domain → E₂.Domain)
    (hMem : ∀ x y, E₁.mem x y ↔ E₂.mem (φ x) (φ y))
    (hSurj : Function.Surjective φ) {κ S : E₁.Domain} :
    Oc_stationary_d (φ κ) (φ S) ↔ Oc_stationary_d κ S := by
  let ψ : E₂.Domain → E₁.Domain := fun y => Classical.choose (hSurj y)
  have hψ (y : E₂.Domain) : φ (ψ y) = y := Classical.choose_spec (hSurj y)
  have hMemR (x : E₁.Domain) (y : E₂.Domain) : E₁.mem x (ψ y) ↔ E₂.mem (φ x) y := by
    rw [hMem x (ψ y), hψ y]
  have hMemL (x : E₂.Domain) (y : E₁.Domain) : E₁.mem (ψ x) y ↔ E₂.mem x (φ y) := by
    rw [hMem (ψ x) y, hψ x]
  have hMemLL (x y : E₂.Domain) : E₁.mem (ψ x) (ψ y) ↔ E₂.mem x y := by
    rw [hMem (ψ x) (ψ y), hψ x, hψ y]
  have hψ_acc (C₂ : E₂.Domain) (β : E₁.Domain) :
      Oc_acc_d (ψ C₂) β ↔ Oc_acc_d C₂ (φ β) := by
    refine and_congr ?_ ?_
    · exact ⟨fun ⟨x, hx₁, hx₂⟩ => ⟨φ x, (hMem x β).mp hx₁, (hMemR x C₂).mp hx₂⟩,
        fun ⟨y, hy₁, hy₂⟩ => ⟨ψ y, (hMemL y β).mpr hy₁, (hMemLL y C₂).mpr hy₂⟩⟩
    · refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
      · obtain_dep ⟨z, hzx, hxb, hzC⟩ := h (ψ x) ((hMemL x β).mpr hx)
        exact ⟨φ z, (hMem z β).mp hzx, (hMemL x z).mp hxb, (hMemR z C₂).mp hzC⟩
      · obtain_dep ⟨z, hzx, hxb, hzC⟩ := h (φ x) ((hMem x β).mp hx)
        exact ⟨ψ z, (hMemL z β).mpr hzx, (hMemR x z).mpr hxb, (hMemLL z C₂).mpr hzC⟩
  have hφ_acc (C₁ : E₁.Domain) (β : E₁.Domain) :
      Oc_acc_d C₁ β ↔ Oc_acc_d (φ C₁) (φ β) := by
    have he := hψ_acc (φ C₁) β
    have hψC : ∀ x, E₁.mem x (ψ (φ C₁)) ↔ E₁.mem x C₁ := fun x =>
      (hMem x (ψ (φ C₁))).trans (by rw [hψ (φ C₁)]; exact (hMem x C₁).symm)
    refine ⟨fun h => he.mp ?_, fun h => ?_⟩
    · exact ⟨let ⟨x, hx₁, hx₂⟩ := h.1; ⟨x, hx₁, (hψC x).mpr hx₂⟩,
        fun x hx => let ⟨z, hzx, hxz, hzC⟩ := h.2 x hx; ⟨z, hzx, hxz, (hψC z).mpr hzC⟩⟩
    · have h' := he.mpr h
      exact ⟨let ⟨x, hx₁, hx₂⟩ := h'.1; ⟨x, hx₁, (hψC x).mp hx₂⟩,
        fun x hx => let ⟨z, hzx, hxz, hzC⟩ := h'.2 x hx; ⟨z, hzx, hxz, (hψC z).mp hzC⟩⟩
  refine ⟨fun ⟨hSub₂, hStat₂⟩ => ⟨fun x hx => (hMem x κ).mpr (hSub₂ (φ x) ((hMem x S).mp hx)),
      fun C₁ hC₁ => ?_⟩,
    fun ⟨hSub₁, hStat₁⟩ => ⟨fun y hy => ?_, fun C₂ hC₂ => ?_⟩⟩
  · have hC₂ : Oc_club_d (φ κ) (φ C₁) :=
      ⟨⟨fun y hy => (hMemL y κ).mp (hC₁.1.1 (ψ y) ((hMemL y C₁).mpr hy)),
        fun y hy hAcc => (hMemL y C₁).mp
          (hC₁.1.2 (ψ y) ((hMemL y κ).mpr hy) ((hφ_acc C₁ (ψ y)).mpr (by rw [hψ y]; exact hAcc)))⟩,
       fun y hy => let ⟨β, hβC, hyβ⟩ := hC₁.2 (ψ y) ((hMemL y κ).mpr hy)
        ⟨φ β, (hMem β C₁).mp hβC, (hMemL y β).mp hyβ⟩⟩
    obtain_dep ⟨y, hyS, hyC⟩ := hStat₂ (φ C₁) hC₂
    exact ⟨ψ y, (hMemL y S).mpr hyS, (hMemL y C₁).mpr hyC⟩
  · obtain ⟨x, rfl⟩ := hSurj y
    exact (hMem x κ).mp (hSub₁ x ((hMem x S).mpr hy))
  · have hC₁ : Oc_club_d κ (ψ C₂) :=
      ⟨⟨fun x hx => (hMem x κ).mpr (hC₂.1.1 (φ x) ((hMemR x C₂).mp hx)),
        fun x hx hAcc => (hMemR x C₂).mpr (hC₂.1.2 (φ x) ((hMem x κ).mp hx) ((hψ_acc C₂ x).mp hAcc))⟩,
       fun x hx => let ⟨β, hβC, hxβ⟩ := hC₂.2 (φ x) ((hMem x κ).mp hx)
        ⟨ψ β, (hMemLL β C₂).mpr hβC, (hMemR x β).mpr hxβ⟩⟩
    obtain_dep ⟨x, hxS, hxC⟩ := hStat₁ (ψ C₂) hC₁
    exact ⟨φ x, (hMem x S).mp hxS, (hMemR x C₂).mp hxC⟩

/-- 沿双射 `∈`-同构保持 `Ns_predense_fam_d`。 -/
theorem iso_ns_predense_fam_l {E₁ E₂ : Structure.{u}} (φ : E₁.Domain → E₂.Domain)
    (hMem : ∀ x y, E₁.mem x y ↔ E₂.mem (φ x) (φ y))
    (hSurj : Function.Surjective φ) {κ A : E₁.Domain} :
    Ns_predense_fam_d (φ κ) (φ A) ↔ Ns_predense_fam_d κ A := by
  constructor
  · intro ⟨hSub, hMeet⟩
    refine ⟨fun B hB x hx => (hMem x κ).mpr (hSub (φ B) ((hMem B A).mp hB) (φ x) ((hMem x B).mp hx)),
      fun T hTκ hStatT => ?_⟩
    have hT2 : E₂.MemberSubset (φ T) (φ κ) := fun y hy => by
      obtain ⟨x, rfl⟩ := hSurj y
      exact (hMem x κ).mp (hTκ x ((hMem x T).mpr hy))
    have hStatT2 := (prep_iso_stationary_l φ hMem hSurj).mpr hStatT
    obtain_dep ⟨B₂, Z₂, hB₂A, hStatZ₂, hZ₂T, hZ₂B⟩ := hMeet (φ T) hT2 hStatT2
    obtain ⟨B, rfl⟩ := hSurj B₂
    obtain ⟨Z, rfl⟩ := hSurj Z₂
    refine_pack ⟨B, Z, (hMem B A).mpr hB₂A, (prep_iso_stationary_l φ hMem hSurj).mp hStatZ₂,
      fun x hx => (hMem x T).mpr (hZ₂T (φ x) ((hMem x Z).mp hx)),
      fun x hx => (hMem x B).mpr (hZ₂B (φ x) ((hMem x Z).mp hx))⟩
  · intro ⟨hSub, hMeet⟩
    refine ⟨fun B₂ hB₂ y hy => ?_, fun T₂ hT₂κ hStatT₂ => ?_⟩
    · obtain ⟨B, rfl⟩ := hSurj B₂
      obtain ⟨x, rfl⟩ := hSurj y
      exact (hMem x κ).mp (hSub B ((hMem B A).mpr hB₂) x ((hMem x B).mpr hy))
    · obtain ⟨T, rfl⟩ := hSurj T₂
      have hTκ : E₁.MemberSubset T κ := fun x hx => (hMem x κ).mpr (hT₂κ (φ x) ((hMem x T).mp hx))
      have hStatT := (prep_iso_stationary_l φ hMem hSurj).mp hStatT₂
      obtain_dep ⟨B, Z, hBA, hStatZ, hZT, hZB⟩ := hMeet T hTκ hStatT
      refine_pack ⟨φ B, φ Z, (hMem B A).mp hBA, (prep_iso_stationary_l φ hMem hSurj).mpr hStatZ,
        fun y hy => ?_, fun y hy => ?_⟩
      · obtain ⟨x, rfl⟩ := hSurj y
        exact (hMem x T).mp (hZT x ((hMem x Z).mpr hy))
      · obtain ⟨x, rfl⟩ := hSurj y
        exact (hMem x B).mp (hZB x ((hMem x Z).mpr hy))

end NsPredense

section LcollNiceSub

private theorem np_eval_const {M : Structure.{u}} {d : Nat} (a : M.Domain) (k : Fin d) :
    Definitional.Term.eval (⟨fun _ => a, fun _ => a⟩ : Env M d) (.bound k) = a := rfl

private theorem np_eval_bound_eight_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 8)) {value : M.Domain} :
    Definitional.Term.eval (ρ.push value) (.bound 8) = Definitional.Term.eval ρ (.bound 7) := rfl

private theorem np_eval_bound_nine_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 9)) {value : M.Domain} :
    Definitional.Term.eval (ρ.push value) (.bound 9) = Definitional.Term.eval ρ (.bound 8) := rfl

private theorem np_eval_bound_ten_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 10)) {value : M.Domain} :
    Definitional.Term.eval (ρ.push value) (.bound 10) = Definitional.Term.eval ρ (.bound 9) := rfl

private theorem np_fs_w {d} {t : Term d} (h : t.freeSupport = []) : t.weaken.freeSupport = [] := by
  simp [h]

private theorem lcoll_kpair_iff_l {M : Structure.{u}} (hE : Extensional M)
    (I : kpair_convention_l.Interpretation M) (q a b : M.Domain) :
    I.Codes q a b ↔ KPair_d M q a b := by
  let σ : Env M 3 := ((⟨fun _ => q, fun _ => q⟩ : Env M 1).push a).push b
  exact (I.satisfies_code_iff σ (.bound 2) (.bound 1) .newest).symm.trans
    (kpair_sat_l M hE σ (.bound 2) (.bound 1) .newest)

private theorem lcoll_pm_iff_l {M : Structure.{u}} (hE : Extensional M)
    (I : kpair_convention_l.Interpretation M) (F a b : M.Domain) :
    M.PairMember I a b F ↔ Entry_d M a b F :=
  ⟨fun ⟨q, hC, hq⟩ => ⟨q, (lcoll_kpair_iff_l hE I q a b).mp hC, hq⟩,
   fun ⟨q, hK, hq⟩ => ⟨q, (lcoll_kpair_iff_l hE I q a b).mpr hK, hq⟩⟩

/-- 在满足同一泛型的扩张中，由顶条件 `e₀` 构造的规范名称与由 `b` 构造的规范名称求值相同。 -/
theorem lcoll_check_top_qval_l {M : Structure.{u}} {B R z : M.Domain}
    (O : Cond_order_d M B R z) (hZF : M.Models ZF) {G : M.Domain → Prop}
    (hG : Generic_d M B R z G) {e₀ b : M.Domain} (he₀ : G e₀) (hb : G b)
    (e : M.Domain → (extension_l M hZF B R z G).Domain)
    (hv : ∀ a s', Check_d M b a s' → Qval_d M B R z G s' (e a)) :
    ∀ a s, Check_d M e₀ a s → Qval_d M B R z G s (e a) := by
  intro a s hs
  obtain_dep ⟨r, hrG, hre₀, hrb⟩ := hG.directed e₀ b he₀ hb
  have hr := hG.proper r hrG
  have hbB := (hG.proper b hb).1
  have he₀B := (hG.proper e₀ he₀).1
  obtain_dep ⟨s', hs', _, _⟩ := zf_check_l M hZF hbB a
  have hEq := check_force_bases_l O hZF he₀B hbB hs hs' hr.1 hre₀ hrb
  have hsVal := name_value_l (R := R) (z := z) (U := G)
    (check_name_l M (check_range_l M hZF) he₀B hs)
  obtain_dep ⟨x, hx⟩ := hsVal
  have hxEq : x = e a := (qval_eq_l O hZF hG hx (hv a s' hs')).mp ⟨r, hrG, hEq⟩
  exact hxEq ▸ hx

/-- `B` 中关于地面序数 `κ` 子集的 nice 名称：每项为 `⟨check_α, q⟩`，其中 `α ∈ κ`、`q ∈ B`、`q ≠ B`。 -/
set_predicate Lcoll_nice_sub_d[M] / lcoll_nice_sub_m (e₀ κ B τ) in M :=
  ⟪∀ w ∈ τ,  ∃ α s q, α ∈ κ ∧ check_sat_l(e₀, α, s) ∧ q ∈ B ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(q, B) ∧
    KPair_d(w, s, q)⟫

/-- `Lcoll_nice_sub_d` 自动满足 `Name_d M B τ`。 -/
theorem lcoll_nice_sub_name_l {M : Structure.{u}} (hZF : M.Models ZF) {e₀ κ B τ : M.Domain}
    (he₀B : M.mem e₀ B) (hNice : Lcoll_nice_sub_d M e₀ κ B τ) : Name_d M B τ := by
  refine (name_unfold_l M (name_ops_l M hZF) B τ).mpr fun p hp => ?_
  obtain_dep ⟨_, s, q, _, hs, hqB, _, hKp⟩ := hNice p hp
  exact ⟨s, q, hKp, hqB, check_name_l M (check_range_l M hZF) he₀B hs⟩

/-- `Lcoll_nice_sub_d` 名称在扩张 `E` 中的值必为 `e(κ)` 的子集，且逐点由 `G` 决定成员关系。 -/
theorem lcoll_nice_sub_val_l {M : Structure.{u}} {B R z e₀ κ τ : M.Domain}
    (O : Cond_order_d M B R z) (hZF : M.Models ZF) {G : M.Domain → Prop}
    (hG : Generic_d M B R z G)
    (e : M.Domain → (extension_l M hZF B R z G).Domain)
    (hi : Function.Injective e)
    (he : ∀ a y, (extension_l M hZF B R z G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (hv : ∀ a s, Check_d M e₀ a s → Qval_d M B R z G s (e a))
    (hNice : Lcoll_nice_sub_d M e₀ κ B τ)
    {A : (extension_l M hZF B R z G).Domain} (hA : Qval_d M B R z G τ A) :
    (extension_l M hZF B R z G).MemberSubset A (e κ) ∧
    ∀ α, M.mem α κ →
      ((extension_l M hZF B R z G).mem (e α) A ↔
        ∃ s q, Check_d M e₀ α s ∧ Entry_d M s q τ ∧ G q) := by
  constructor
  · intro x hx
    obtain_dep ⟨s, q, ⟨w, hKw, hwτ⟩, _, hsx⟩ := (qval_mem_l O hZF hG hA).mp hx
    obtain_dep ⟨α, s', _, hακ, hs', _, _, hKw'⟩ := hNice w hwτ
    obtain ⟨rfl, _⟩ := kpair_injective_l M hKw hKw'
    have hxe : x = e α := qval_unique_l hsx (hv α s hs')
    exact hxe ▸ (he κ (e α)).mpr ⟨α, hακ, rfl⟩
  · intro α hακ
    constructor
    · intro hMem
      obtain_dep ⟨s, q, ⟨w, hKw, hwτ⟩, hqG, hsa⟩ := (qval_mem_l O hZF hG hA).mp hMem
      obtain_dep ⟨α', s', q', _, hs', _, _, hKw'⟩ := hNice w hwτ
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hKw hKw'
      have hEq : e α' = e α := qval_unique_l (hv α' s hs') hsa
      obtain rfl := hi hEq
      exact ⟨s, q, hs', ⟨w, hKw, hwτ⟩, hqG⟩
    · rintro ⟨s, q, hs, hsq, hqG⟩
      exact (qval_mem_l O hZF hG hA).mpr ⟨s, q, hsq, hqG, hv α s hs⟩

/-- 序数 `β` 属于 `V_α` 当且仅当 `β ∈ α`。 -/
theorem v_ordinal_mem_iff_l {M : Structure.{u}} (hZF : M.Models ZF)
    {α V β : M.Domain} (hα : M.IsOrdinal α) (hV : V_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α V)
    (hβ : M.IsOrdinal β) : M.mem β V ↔ M.mem β α := by
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  refine ⟨?_, ZF.v_ordinal_mem_l I hZF hV⟩
  let φ : UnarySchema 0 := {
    code := closedₛ .imp (Formula.isOrdinal .newest)
      (.forallE (.imp (v_m kpair_convention_l (.bound 1) .newest)
        (.forallE (.imp (Formula.isOrdinal .newest)
          (.imp (.mem .newest (.bound 1)) (.mem .newest (.bound 2))))))) }
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => α⟩
  have hφ a : φ.denote ρ a ↔ M.IsOrdinal a → ∀ W, V_d I a W → ∀ b, M.IsOrdinal b → M.mem b W → M.mem b a := by
    simp only [schema_eval, φ, Formula.satisfies_imp_iff, Formula.satisfies_isOrdinal_iff,
      Formula.satisfies_forall_iff, v_sat_l I hZF.1, Formula.satisfies_mem_iff,
      Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_two_push]
    rfl
  refine (hφ α).mp (ZF.mem_ind_l M hZF I φ ρ ?_ α) hα V hV β hβ
  intro a ih
  apply (hφ a).mpr
  intro ha W hW b hb hbW
  obtain_dep ⟨γ, U, hγa, hU, hbU⟩ := (ZF.v_unfold_l I hZF hW b).mp hbW
  rcases hb.trichotomy hZF.1 ha (KP.difference_exists_d hKP) (KP.intersection_exists_d hKP b a) with
    hSame | hba | hab
  · have hEq := hZF.1.eq_of_same_members b a hSame
    have hγU : M.mem γ U := hbU γ (hEq ▸ hγa)
    exact False.elim (KP.mem_irrefl_d hKP γ ((hφ γ).mp (ih γ hγa) (ha.mem hγa) U hU γ (ha.mem hγa) hγU))
  · exact hba
  · have hγU : M.mem γ U := hbU γ (hb.transitive a hab γ hγa)
    exact False.elim (KP.mem_irrefl_d hKP γ ((hφ γ).mp (ih γ hγa) (ha.mem hγa) U hU γ (ha.mem hγa) hγU))

private theorem lcoll_v_step_succ_l {M : Structure.{u}} (hZF : M.Models ZF)
    {I : kpair_convention_l.Interpretation M} {μ μ₁ V V₁ : M.Domain}
    (hV : V_d I μ V) (hV₁ : V_d I μ₁ V₁) (hμ : M.mem μ μ₁) :
    (∀ x, M.mem x V → M.mem x V₁) ∧
    ∀ A, M.MemberSubset A V → M.mem A V₁ := by
  exact ⟨ZF.v_mono_l I hZF hV hV₁ ((v_ordinal_l I hV₁).transitive μ hμ),
    fun A hSub => (ZF.v_unfold_l I hZF hV₁ A).mpr ⟨μ, V, hμ, hV, hSub⟩⟩

/-- 在任意正则基数 `δ > ω` 处，对每个 `α ∈ δ`，其规范名称 `Check_d M e₀ α s` 必落入 `V_δ`。 -/
theorem lcoll_check_v_mem_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {δ V_δ e₀ : M.Domain}
    (hRegδ : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) δ)
    (hVδ : V_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) δ V_δ)
    (he₀ : ∀ x, ¬ M.mem x e₀) :
    ∀ α s, M.mem α δ → Check_d M e₀ α s → M.mem s V_δ := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  have hOrdδ := hRegδ.isCardinal.1
  let ρ : Env M 2 := (⟨fun _ => δ, fun _ => δ⟩ : Env M 1).push e₀
  let φ : UnarySchema 2 := {
    code := closedₛ .imp (.mem .newest (.bound 2)) (.forallE (.imp (check_m (.bound 2) (.bound 1) .newest)
      (.existsE (.conj (.mem .newest (.bound 4)) (.existsE (.conj (v_m kpair_convention_l (.bound 1) .newest)
        (.mem (.bound 2) .newest))))))) }
  have hφ a : φ.denote ρ a ↔ M.mem a δ → ∀ s, Check_d M e₀ a s →
      ∃ μ W, M.mem μ δ ∧ V_d I μ W ∧ M.mem s W := by
    simp only [schema_eval, φ, ρ, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_forall_iff, check_sat_l M hZF.1, Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff, v_sat_l I hZF.1, Definitional.Term.eval_newest,
      Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
      Term.eval_bound_three_push, Term.eval_bound_four_push, np_eval_const]
    exact imp_congr_right fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
      exists_congr fun _ => ⟨fun ⟨h1, W, h2, h3⟩ => ⟨W, h1, h2, h3⟩,
        fun ⟨W, h1, h2, h3⟩ => ⟨h1, W, h2, h3⟩⟩
  intro α s hαδ hCk
  have hStep := (hφ α).mp (ZF.mem_ind_l M hZF I φ ρ (fun a ih => (hφ a).mpr fun ha s hs => by
    let ψ : BinarySchema 2 := {
      code := closedₛ .existsE (.existsE (.conj (v_m kpair_convention_l (.bound 2) (.bound 1))
        (.conj (check_m (.bound 4) (.bound 3) .newest) (.mem .newest (.bound 1))))) }
    have hψ β μ : ψ.denote ρ β μ ↔ ∃ W s', V_d I μ W ∧ Check_d M e₀ β s' ∧ M.mem s' W := by
      simp only [schema_eval, ψ, ρ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        v_sat_l I hZF.1, check_sat_l M hZF.1, Formula.satisfies_mem_iff,
        Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
        Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push]
    have hsCk := hs
    obtain_dep ⟨F, hFs, hFgraph⟩ := hs
    obtain_dep ⟨G, hG, hGspec⟩ := ZFC.uniformize_formula_l I hZFC ψ ρ (X := a) (Y := δ) (fun β hβ => by
      obtain_dep ⟨s', hs'⟩ := (hFs.2 a s hFgraph).1 β hβ
      obtain_dep ⟨μ, W, hμ, hW, hs'W⟩ := (hφ β).mp (ih β hβ) (hOrdδ.transitive a ha β hβ) s' ⟨F, hFs, hs'⟩
      exact ⟨μ, hμ, (hψ β μ).mpr ⟨W, s', hW, ⟨F, hFs, hs'⟩, hs'W⟩⟩)
    obtain_dep ⟨R, hR⟩ := ZF.exists_range_of_setFunction hZF I hG.1 hG.2.1
    obtain_dep ⟨μ₀, hμ₀δ, hBound⟩ := (hRegδ.range_bounded_of_domain_mem hZF I ha hG hR).exists_bound
    obtain_dep ⟨μ₁, hμ₁δ, h₀₁⟩ := hRegδ.isLimitOrdinal.2.2 μ₀ hμ₀δ
    obtain_dep ⟨μ₂, hμ₂δ, h₁₂⟩ := hRegδ.isLimitOrdinal.2.2 μ₁ hμ₁δ
    obtain_dep ⟨μ₃, hμ₃δ, h₂₃⟩ := hRegδ.isLimitOrdinal.2.2 μ₂ hμ₂δ
    obtain_dep ⟨μ₄, hμ₄δ, h₃₄⟩ := hRegδ.isLimitOrdinal.2.2 μ₃ hμ₃δ
    obtain ⟨W₀, hW₀⟩ := ZF.v_exists_l I hZF (hOrdδ.mem hμ₀δ)
    obtain ⟨W₁, hW₁⟩ := ZF.v_exists_l I hZF (hOrdδ.mem hμ₁δ)
    obtain ⟨W₂, hW₂⟩ := ZF.v_exists_l I hZF (hOrdδ.mem hμ₂δ)
    obtain ⟨W₃, hW₃⟩ := ZF.v_exists_l I hZF (hOrdδ.mem hμ₃δ)
    obtain ⟨W₄, hW₄⟩ := ZF.v_exists_l I hZF (hOrdδ.mem hμ₄δ)
    have h01 := lcoll_v_step_succ_l hZF hW₀ hW₁ h₀₁
    have h12 := lcoll_v_step_succ_l hZF hW₁ hW₂ h₁₂
    have h23 := lcoll_v_step_succ_l hZF hW₂ hW₃ h₂₃
    have h34 := lcoll_v_step_succ_l hZF hW₃ hW₄ h₃₄
    have he₀W₁ : M.mem e₀ W₁ := h01.2 e₀ (fun z hz => False.elim (he₀ z hz))
    have hsSubW₃ : M.MemberSubset s W₃ := fun p hp => by
      obtain_dep ⟨β, s', hβa, hs', hKp⟩ := (check_mem_l M hZF.1 (check_ind_l M hZF) hsCk p).mp hp
      obtain_dep ⟨μ, hμδ, hGβμ⟩ := hG.2.2 β hβa
      obtain_dep ⟨W, s'', hW, hs'', hs''W⟩ := (hψ β μ).mp (hGspec β μ hGβμ)
      have hsEq := check_unique_l M hZF.1 (check_ind_l M hZF) e₀ β s' s'' hs' hs''
      have hs'W := hsEq ▸ hs''W
      have hs'W₁ : M.mem s' W₁ := by
        rcases hBound μ ((hR μ).mpr ⟨β, hGβμ⟩) with rfl | hμμ₀
        · exact h01.1 s' ((ZF.v_unique_l I hZF hW hW₀) ▸ hs'W)
        · exact h01.1 s' (ZF.v_mono_l I hZF hW hW₀ ((hOrdδ.mem hμ₀δ).transitive μ hμμ₀) s' hs'W)
      obtain_dep ⟨t₁, t₂, ht₁, ht₂, hpt⟩ := hKp
      have ht₁W₂ : M.mem t₁ W₂ := h12.2 t₁ (fun z hz => (ht₁ z).mp hz ▸ hs'W₁)
      have ht₂W₂ : M.mem t₂ W₂ := h12.2 t₂ (fun z hz => ((ht₂ z).mp hz).elim (fun e => e ▸ hs'W₁) (fun e => e ▸ he₀W₁))
      exact h23.2 p (fun t ht => ((hpt t).mp ht).elim (fun e => e ▸ ht₁W₂) (fun e => e ▸ ht₂W₂))
    exact ⟨μ₄, W₄, hμ₄δ, hW₄, h34.2 s hsSubW₃⟩) α) hαδ s hCk
  obtain_dep ⟨μ, W, hμδ, hW, hsW⟩ := hStep
  exact ZF.v_mono_l I hZF hW hVδ (hOrdδ.transitive μ hμδ) s hsW

/-- 若 `Lcoll_nice_sub_d M e₀ κ B_η τ` 满足 `τ ∈ V_δ`（`δ` 极限序数），
则 `τ` 中所有条件都落入初段 `B_δ`，从而无需截断即满足 `Lcoll_nice_sub_d M e₀ κ B_δ τ`。 -/
theorem lcoll_nice_sub_from_v_mem_l {M : Structure.{u}} (hZF : M.Models ZF)
    {ω κ δ η V_δ B_η R_η B_δ R_δ e₀ τ : M.Domain}
    (hColη : Lcoll_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ω κ η B_η R_η)
    (hColδ : Lcoll_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ω κ δ B_δ R_δ)
    (hηOrd : M.IsOrdinal η) (hδOrd : M.IsOrdinal δ)
    (hVδ : V_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) δ V_δ)
    (hτV : M.mem τ V_δ)
    (hNice : Lcoll_nice_sub_d M e₀ κ B_η τ) :
    Lcoll_nice_sub_d M e₀ κ B_δ τ := by
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  have hTr := v_transitive_l I hVδ
  intro w hw
  obtain_dep ⟨α, s, q, hακ, hs, hqBη, _, hKw⟩ := hNice w hw
  have hwV := hTr τ hτV w hw
  have hKw' := hKw
  obtain_dep ⟨t₁, t₂, _, ht₂, hwt⟩ := hKw
  have hqV : M.mem q V_δ :=
    hTr t₂ (hTr w hwV t₂ ((hwt t₂).mpr (Or.inr rfl))) q ((ht₂ q).mpr (Or.inr rfl))
  have hCond := (hColη.1 q).mp hqBη
  have hqBδ : M.mem q B_δ := (hColδ.1 q).mpr ⟨hCond.1, (fun u y huy => by
    obtain_dep ⟨ξ, γ, hKu, hξη, hγκ, hyξ⟩ := hCond.2.1 u y huy
    have hKu' := hKu
    obtain_dep ⟨pq, hCpq, hpqq⟩ := huy
    have hpqV := hTr q hqV pq hpqq
    obtain_dep ⟨u₁, u₂, hu₁, _, hpu⟩ := (lcoll_kpair_iff_l hZF.1 I pq u y).mp hCpq
    have huV : M.mem u V_δ :=
      hTr u₁ (hTr pq hpqV u₁ ((hpu u₁).mpr (Or.inl rfl))) u ((hu₁ u).mpr rfl)
    obtain_dep ⟨v₁, v₂, hv₁, _, huv⟩ := hKu
    have hξV : M.mem ξ V_δ :=
      hTr v₁ (hTr u huV v₁ ((huv v₁).mpr (Or.inl rfl))) ξ ((hv₁ ξ).mpr rfl)
    have hξδ : M.mem ξ δ := (v_ordinal_mem_iff_l hZF hδOrd hVδ (hηOrd.mem hξη)).mp hξV
    exact_pack ⟨ξ, γ, hKu', hξδ, hγκ, hyξ⟩),
    hCond.2.2⟩
  exact_pack ⟨α, s, q, hακ, hs, hqBδ, fun hEq => KP.mem_irrefl_d hKP B_δ (hEq ▸ hqBδ), hKw'⟩

/-- 沿因子分解 `lcoll_factor_agree_l`，任何 `B_α`-nice 名称在 `E_δ` 和 `E_α` 中的求值通过 `φ` 与 `e_T` 精确相等。 -/
theorem lcoll_nice_sub_factor_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {e₀ κ B_δ R_δ B_α R_α : M.Domain}
    {G_δ G_α : M.Domain → Prop}
    (O_δ : Cond_order_d M B_δ R_δ B_δ)
    (O_α : Cond_order_d M B_α R_α B_α)
    (hGδ : Generic_d M B_δ R_δ B_δ G_δ)
    (hGα : Generic_d M B_α R_α B_α G_α)
    {E_T : Structure.{u}} (hEText : Extensional E_T)
    (φ : (extension_l M (ZFC.models_zf_l hZFC) B_δ R_δ B_δ G_δ).Domain → E_T.Domain)
    (hφMem : ∀ x y, (extension_l M (ZFC.models_zf_l hZFC) B_δ R_δ B_δ G_δ).mem x y ↔ E_T.mem (φ x) (φ y))
    (hφSurj : Function.Surjective φ)
    (e_δ : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B_δ R_δ B_δ G_δ).Domain)
    (hi_δ : Function.Injective e_δ)
    (he_δ : ∀ a y, (extension_l M (ZFC.models_zf_l hZFC) B_δ R_δ B_δ G_δ).mem y (e_δ a) ↔ ∃ x, M.mem x a ∧ e_δ x = y)
    (hv_δ : ∀ a s, Check_d M e₀ a s → Qval_d M B_δ R_δ B_δ G_δ s (e_δ a))
    (e_α : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B_α R_α B_α G_α).Domain)
    (hi_α : Function.Injective e_α)
    (he_α : ∀ a y, (extension_l M (ZFC.models_zf_l hZFC) B_α R_α B_α G_α).mem y (e_α a) ↔ ∃ x, M.mem x a ∧ e_α x = y)
    (hv_α : ∀ a s, Check_d M e₀ a s → Qval_d M B_α R_α B_α G_α s (e_α a))
    (e_T : (extension_l M (ZFC.models_zf_l hZFC) B_α R_α B_α G_α).Domain → E_T.Domain)
    (he_T : ∀ a y, E_T.mem y (e_T a) ↔ ∃ x, (extension_l M (ZFC.models_zf_l hZFC) B_α R_α B_α G_α).mem x a ∧ e_T x = y)
    (hGrd : ∀ a, φ (e_δ a) = e_T (e_α a))
    (hAgree : ∀ q, M.mem q B_α → (G_α q ↔ G_δ q))
    (hSubB : M.MemberSubset B_α B_δ)
    {τ S_δ S_α : _}
    (hNice : Lcoll_nice_sub_d M e₀ κ B_α τ)
    (hValδ : Qval_d M B_δ R_δ B_δ G_δ τ S_δ)
    (hValα : Qval_d M B_α R_α B_α G_α τ S_α) :
    φ S_δ = e_T S_α := by
  let hZF := ZFC.models_zf_l hZFC
  have hNiceδ : Lcoll_nice_sub_d M e₀ κ B_δ τ := fun w hw => by
    obtain_dep ⟨α₀, s, q, hακ, hs, hqB, hne, hKw⟩ := hNice w hw
    exact_pack ⟨α₀, s, q, hακ, hs, hSubB q hqB, fun hEq =>
      KP.mem_irrefl_d (ZF.modelsKP hZF) B_δ (hEq ▸ hSubB q hqB), hKw⟩
  obtain ⟨hSubδ, hPtδ⟩ := lcoll_nice_sub_val_l O_δ hZF hGδ e_δ hi_δ he_δ hv_δ hNiceδ hValδ
  obtain ⟨hSubα, hPtα⟩ := lcoll_nice_sub_val_l O_α hZF hGα e_α hi_α he_α hv_α hNice hValα
  apply hEText.eq_of_same_members
  intro y
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ := hφSurj y
    have hxδ := (hφMem x S_δ).mpr hy
    obtain ⟨a, haκ, rfl⟩ := (he_δ κ x).mp (hSubδ x hxδ)
    obtain_dep ⟨s, q, hs, hsq, hqGδ⟩ := (hPtδ a haκ).mp hxδ
    obtain_dep ⟨w, hKw, hwτ⟩ := hsq
    obtain_dep ⟨_, s', q', _, _, hqBα, _, hKw'⟩ := hNice w hwτ
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hKw hKw'
    have hqGα : G_α q := (hAgree q hqBα).mpr hqGδ
    have haα := (hPtα a haκ).mpr ⟨s, q, hs, ⟨w, hKw, hwτ⟩, hqGα⟩
    exact (he_T S_α (φ (e_δ a))).mpr ⟨e_α a, haα, (hGrd a).symm⟩
  · intro hy
    obtain ⟨x', hx'α, rfl⟩ := (he_T S_α y).mp hy
    obtain ⟨a, haκ, rfl⟩ := (he_α κ x').mp (hSubα x' hx'α)
    obtain_dep ⟨s, q, hs, hsq, hqGα⟩ := (hPtα a haκ).mp hx'α
    obtain_dep ⟨w, hKw, hwτ⟩ := hsq
    obtain_dep ⟨_, s', q', _, _, hqBα, _, hKw'⟩ := hNice w hwτ
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hKw hKw'
    have hqGδ : G_δ q := (hAgree q hqBα).mp hqGα
    have haδ := (hPtδ a haκ).mpr ⟨s, q, hs, ⟨w, hKw, hwτ⟩, hqGδ⟩
    exact hGrd a ▸ (hφMem (e_δ a) S_δ).mp haδ

end LcollNiceSub

section NsNiceArray

/-- 由 `F_row` 在 `δ` 上的像名称 `{τ_ξ : ξ ∈ δ}` 装配 `B`-名称
`A_name = {⟨τ, e₀⟩ : ∃ ξ ∈ δ, Entry_d M ξ τ F_row}`。 -/
noncomputable def Ns_nice_fam_name_d (M : Structure.{u}) (e₀ δ F_row A_name : M.Domain) : Prop :=
  (∀ w, M.mem w A_name → ∃ ξ τ, M.mem ξ δ ∧ Entry_d M ξ τ F_row ∧ KPair_d M w τ e₀) ∧
  ∀ ξ τ, M.mem ξ δ → Entry_d M ξ τ F_row → Entry_d M τ e₀ A_name

set_predicate ns_nice_fam_name_native_d / ns_nice_fam_name_m (e₀ δ F_row A_name) in M satisfies ns_nice_fam_name_native_sat_l :=
  ⟪(∀ x4 ∈ A_name,  ∃ x5 x6, x5 ∈ δ ∧ entry_sat_l(x5, x6, F_row) ∧ KPair_d(x4, x6, e₀)) ∧ ∀ x7 ∈ δ, 
    ∀ x8, entry_sat_l(x7, x8, F_row) → entry_sat_l(x8, e₀, A_name)⟫

theorem ns_nice_fam_name_sat_l {M : Structure.{u}} (hE : Extensional M) {d} (ρ : Env M d)
    (e₀ δ F_row A_name : Term d) :
    Formula.satisfies ρ (ns_nice_fam_name_m e₀ δ F_row A_name) ↔
      Ns_nice_fam_name_d M (e₀.eval ρ) (δ.eval ρ) (F_row.eval ρ) (A_name.eval ρ) := by
  simp only [ns_nice_fam_name_m, Ns_nice_fam_name_d, Formula.satisfies_conj_iff,
    Formula.satisfies_forallMem_iff, Formula.satisfies_exists_iff, Formula.satisfies_mem_iff,
    entry_sat_l M hE, kpair_sat_l M hE, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  exact and_congr Iff.rfl ⟨fun h ξ τ hξ hEnt => h ξ hξ τ hEnt, fun h ξ hξ τ hEnt => h ξ τ hξ hEnt⟩

theorem ns_nice_fam_name_exists_l {M : Structure.{u}} (hZF : M.Models ZF)
    (e₀ δ F_row : M.Domain) : ∃ A_name, Ns_nice_fam_name_d M e₀ δ F_row A_name := by
  let ρ : Env M 2 := (⟨fun _ => e₀, fun _ => e₀⟩ : Env M 1).push δ
  let φDom : UnarySchema 2 := {
    code := closedₛ .existsE (.existsE (.conj (.mem (.bound 1) (.bound 3))
      (kpair_m (.bound 2) (.bound 1) .newest))) }
  obtain ⟨F_δ, hFδ⟩ := ZF.separation_exists_d hZF φDom ρ F_row
  have hFδ_spec p : M.mem p F_δ ↔ M.mem p F_row ∧ ∃ ξ τ, M.mem ξ δ ∧ KPair_d M p ξ τ := by
    refine (hFδ p).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, φDom, ρ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, kpair_sat_l M hZF.1, Definitional.Term.eval_newest,
      Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
      Term.eval_bound_three_push]
  let ψ : BinarySchema 2 := {
    code := closedₛ .existsE (.existsE (.conj (kpair_m (.bound 3) (.bound 1) .newest)
      (kpair_m (.bound 2) .newest (.bound 5)))) }
  have hψ p w : ψ.denote ρ p w ↔ ∃ ξ τ, KPair_d M p ξ τ ∧ KPair_d M w τ e₀ := by
    simp only [schema_eval, ψ, ρ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      kpair_sat_l M hZF.1, Definitional.Term.eval_newest,
      Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
      Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push,
      np_eval_const]
  obtain ⟨A_name, hA⟩ := ZF.exists_functionalImageOn hZF ψ ρ F_δ (fun p hp => by
    obtain_dep ⟨_, ξ, τ, _, hKp⟩ := (hFδ_spec p).mp hp
    obtain_dep ⟨w, hKw⟩ := (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))).total τ e₀
    exact ⟨w, (hψ p w).mpr ⟨ξ, τ, hKp, hKw⟩⟩) (fun p _ w₁ w₂ h1 h2 => by
      obtain_dep ⟨_, τ₁, hKp₁, hKw₁⟩ := (hψ p w₁).mp h1
      obtain_dep ⟨_, τ₂, hKp₂, hKw₂⟩ := (hψ p w₂).mp h2
      obtain ⟨_, rfl⟩ := kpair_injective_l M hKp₁ hKp₂
      exact kpair_unique_l M hZF.1 hKw₁ hKw₂)
  refine ⟨A_name, fun w hw => ?_, fun ξ τ hξ hEntry => ?_⟩
  · obtain_dep ⟨p, hp, hpw⟩ := (hA w).mp hw
    obtain_dep ⟨hpRow, ξ, τ, hξδ, hKp⟩ := (hFδ_spec p).mp hp
    obtain_dep ⟨ξ', τ', hKp', hKw⟩ := (hψ p w).mp hpw
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hKp hKp'
    exact ⟨ξ, τ, hξδ, ⟨p, hKp, hpRow⟩, hKw⟩
  · obtain_dep ⟨p, hKp, hpRow⟩ := hEntry
    obtain_dep ⟨w, hKw⟩ := (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))).total τ e₀
    exact ⟨w, hKw, (hA w).mpr ⟨p, (hFδ_spec p).mpr ⟨hpRow, ξ, τ, hξ, hKp⟩, (hψ p w).mpr ⟨ξ, τ, hKp, hKw⟩⟩⟩

theorem ns_nice_fam_name_unique_l {M : Structure.{u}} (hE : Extensional M)
    {e₀ δ F_row A₁ A₂ : M.Domain}
    (h1 : Ns_nice_fam_name_d M e₀ δ F_row A₁) (h2 : Ns_nice_fam_name_d M e₀ δ F_row A₂) :
    A₁ = A₂ := by
  refine hE.eq_of_same_members A₁ A₂ fun w => ⟨fun hw => ?_, fun hw => ?_⟩
  · obtain_dep ⟨ξ, τ, hξ, hEntry, hKw⟩ := h1.1 w hw
    obtain_dep ⟨w', hKw', hw'A2⟩ := h2.2 ξ τ hξ hEntry
    exact kpair_unique_l M hE hKw' hKw ▸ hw'A2
  · obtain_dep ⟨ξ, τ, hξ, hEntry, hKw⟩ := h2.1 w hw
    obtain_dep ⟨w', hKw', hw'A1⟩ := h1.2 ξ τ hξ hEntry
    exact kpair_unique_l M hE hKw' hKw ▸ hw'A1

theorem ns_nice_fam_name_name_l {M : Structure.{u}} (hZF : M.Models ZF)
    {e₀ κ δ B F_row A_name : M.Domain} (he₀B : M.mem e₀ B)
    (hNice : ∀ ξ τ, M.mem ξ δ → Entry_d M ξ τ F_row → Lcoll_nice_sub_d M e₀ κ B τ)
    (hFam : Ns_nice_fam_name_d M e₀ δ F_row A_name) : Name_d M B A_name := by
  refine (name_unfold_l M (name_ops_l M hZF) B A_name).mpr fun p hp => ?_
  obtain_dep ⟨ξ, τ, hξ, hEntry, hKp⟩ := hFam.1 p hp
  exact ⟨τ, e₀, hKp, he₀B, lcoll_nice_sub_name_l hZF he₀B (hNice ξ τ hξ hEntry)⟩

theorem ns_nice_fam_name_val_l {M : Structure.{u}} {B R z e₀ δ F_row A_name : M.Domain}
    (O : Cond_order_d M B R z) (hZF : M.Models ZF) {G : M.Domain → Prop}
    (hG : Generic_d M B R z G) (he₀G : G e₀)
    (hFam : Ns_nice_fam_name_d M e₀ δ F_row A_name)
    {A' : (extension_l M hZF B R z G).Domain} (hVal : Qval_d M B R z G A_name A') :
    ∀ x, (extension_l M hZF B R z G).mem x A' ↔
      ∃ ξ τ, M.mem ξ δ ∧ Entry_d M ξ τ F_row ∧ Qval_d M B R z G τ x := by
  intro x
  constructor
  · intro hx
    obtain_dep ⟨τ, q, ⟨w, hKw, hwA⟩, _, hτx⟩ := (qval_mem_l O hZF hG hVal).mp hx
    obtain_dep ⟨ξ, τ', hξ, hEntry, hKw'⟩ := hFam.1 w hwA
    obtain ⟨rfl, _⟩ := kpair_injective_l M hKw hKw'
    exact ⟨ξ, τ, hξ, hEntry, hτx⟩
  · rintro ⟨ξ, τ, hξ, hEntry, hτx⟩
    exact (qval_mem_l O hZF hG hVal).mpr ⟨τ, e₀, hFam.2 ξ τ hξ hEntry, he₀G, hτx⟩

section
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)

private set_predicate ns_row_prop_native_d / ns_row_prop_m (κ η V_η e₀ B_η R_η F_n) in M using I satisfies ns_row_prop_shape_l :=
  ⟪Formula.satisfies_isFunction_iff(F_n) ∧ Formula.satisfies_isDomain_iff(η, F_n) ∧ (∀ i A,
    Formula.satisfies_orderedPairMem_iff(i, A, F_n) → lcoll_nice_sub_sat_l(e₀, κ, B_η, A) ∧ A ∈ V_η) ∧ (∃ c t,
    check_sat_l(e₀, κ, c) ∧ ns_nice_fam_name_sat_l(e₀, η, F_n, t) ∧ force_closed_read_l[⟨(ns_predense_fam_m (.bound 0) (.bound 1) : Formula 1 2), ns_predense_fam_m_freeClosed _ _ rfl rfl⟩] (consₛ(c, constₛ(1, t)), B_η, R_η, B_η, e₀, c))⟫

end

private theorem ns_row_prop_sat_l {M : Structure.{u}} (hE : Extensional M)
    (I : kpair_convention_l.Interpretation M) {d} (ρ : Env M d)
    (κ η V_η e₀ B_η R_η F_n : Term d) :
    Formula.satisfies ρ (ns_row_prop_m κ η V_η e₀ B_η R_η F_n) ↔
      M.IsSetFunction I (F_n.eval ρ) ∧ M.IsDomainOf I (η.eval ρ) (F_n.eval ρ) ∧
      (∀ ξ τ, M.PairMember I ξ τ (F_n.eval ρ) →
        Lcoll_nice_sub_d M (e₀.eval ρ) (κ.eval ρ) (B_η.eval ρ) τ ∧ M.mem τ (V_η.eval ρ)) ∧
      ∃ c_κ A_n, Check_d M (e₀.eval ρ) (κ.eval ρ) c_κ ∧
        Ns_nice_fam_name_d M (e₀.eval ρ) (η.eval ρ) (F_n.eval ρ) A_n ∧
        Forces_d M (B_η.eval ρ) (R_η.eval ρ) (B_η.eval ρ)
          (ns_predense_fam_m (.bound 0) (.bound 1) : Formula 1 2)
          ⟨(Fin.cases c_κ (fun _ => A_n) : Fin 2 → M.Domain), fun _ => (B_η.eval ρ)⟩ (e₀.eval ρ) := by
  rw [ns_row_prop_m, Formula.satisfies_conj_iff, Formula.satisfies_isFunction_iff I hE]
  refine and_congr Iff.rfl ?_
  rw [Formula.satisfies_conj_iff, Formula.satisfies_isDomain_iff I]
  refine and_congr Iff.rfl ?_
  rw [Formula.satisfies_conj_iff]
  refine and_congr ?_ ?_
  · simp only [Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_conj_iff,
      lcoll_nice_sub_sat_l hE, Formula.satisfies_mem_iff,
      Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  · simp only [Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, check_sat_l M hE,
      ns_nice_fam_name_sat_l hE, force_at_sat_l]
    refine exists_congr fun c_κ => exists_congr fun A_n => ?_
    simp only [Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    refine forces_env_l hE (ns_predense_fam_m (.bound 0) (.bound 1) : Formula 1 2)
      (ns_predense_fam_m_freeClosed _ _ rfl rfl) _ _ ?_ (e₀.eval ρ)
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases with | zero => rfl | succ k => exact k.elim0

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Ns_nice_array_d / ns_nice_array_m (ω κ η V_η e₀ B_η R_η T_arr) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(T_arr) ∧ Formula.satisfies_isDomain_iff(ω, T_arr) ∧
    (∀ x, x ∉ e₀) ∧ e₀ ∈ B_η ∧ ∀ n F, Formula.satisfies_orderedPairMem_iff(n, F, T_arr) →
    ns_row_prop_sat_l(κ, η, V_η, e₀, B_η, R_η, F)⟫

end

/-- `Ns_array_pred_d M I ω V_η s₀ T_arr D`：将 nice 阵列 `T_arr` 编码为 `D ⊆ V_η`，
其中第 `n ∈ ω` 行的标签为 `t_n = ⟨s₀, n⟩`（非空从而永不与 `woodin_budget_l` 中的 `z = ∅` 冲突）。 -/
noncomputable def Ns_array_pred_d {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)
    (ω V_η s₀ T_arr D : M.Domain) : Prop :=
  M.MemberSubset D V_η ∧
  ∀ p, M.mem p D ↔
    M.mem p V_η ∧ ∃ n F_n t_n ξ τ q,
      M.mem n ω ∧ M.PairMember I n F_n T_arr ∧ KPair_d M t_n s₀ n ∧
      M.PairMember I ξ τ F_n ∧ KPair_d M q ξ τ ∧ KPair_d M p t_n q

theorem ns_array_pred_exists_l {M : Structure.{u}} (hZF : M.Models ZF)
    (ω V_η s₀ T_arr : M.Domain) :
    ∃ D, Ns_array_pred_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF)))
      ω V_η s₀ T_arr D := by
  let ρ : Env M 3 := ((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push s₀).push T_arr
  let φ : UnarySchema 3 := {
    code := closedₛ .existsE (.existsE (.existsE (.existsE (.existsE (.existsE
      (.conj (.mem (.bound 5) (.bound 9))
      (.conj (Formula.orderedPairMem kpair_convention_l (.bound 5) (.bound 4) (.bound 7))
      (.conj (kpair_m (.bound 3) (.bound 8) (.bound 5))
      (.conj (Formula.orderedPairMem kpair_convention_l (.bound 2) (.bound 1) (.bound 4))
      (.conj (kpair_m .newest (.bound 2) (.bound 1))
        (kpair_m (.bound 6) (.bound 3) .newest))))))))))) }
  obtain_dep ⟨D, hD⟩ := ZF.separation_exists_d hZF φ ρ V_η
  have hDspec p : M.mem p D ↔ M.mem p V_η ∧ ∃ n F_n t_n ξ τ q,
      M.mem n ω ∧ M.PairMember (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) n F_n T_arr ∧
      KPair_d M t_n s₀ n ∧ M.PairMember (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ξ τ F_n ∧
      KPair_d M q ξ τ ∧ KPair_d M p t_n q := by
    refine (hD p).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, φ, ρ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_orderedPairMem_iff
        (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))),
      kpair_sat_l M hZF.1, Definitional.Term.eval_newest,
      Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
      Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push,
      Term.eval_bound_six_push, Term.eval_bound_seven_push,
      np_eval_bound_eight_push, np_eval_bound_nine_push, np_eval_const]
  exact ⟨D, fun p hp => ((hDspec p).mp hp).1, hDspec⟩

/-- 从 `Ns_array_pred_d` 中按行标签 `t_n = ⟨s₀, n⟩` 无失真读回阵列元素（前提是 `t_n, ξ, τ ∈ V_η`）。 -/
theorem Ns_array_pred_d.read_l {M : Structure.{u}} (hZF : M.Models ZF)
    {ω η V_η s₀ T_arr D : M.Domain}
    (hArr : M.IsSetFunction (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) T_arr)
    (hPred : Ns_array_pred_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ω V_η s₀ T_arr D)
    (hLimη : M.IsLimitOrdinal η) (hVη : V_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) η V_η)
    {n F_n t_n ξ τ : M.Domain} (hn : M.mem n ω)
    (hFn : M.PairMember (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) n F_n T_arr)
    (htn : KPair_d M t_n s₀ n) (htnV : M.mem t_n V_η) (hξV : M.mem ξ V_η) (hτV : M.mem τ V_η) :
    Wd_budget_d D t_n ξ τ ↔
      M.PairMember (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ξ τ F_n := by
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  obtain_dep ⟨q, hKq⟩ := I.total ξ τ
  obtain_dep ⟨p, hKp⟩ := I.total t_n q
  rw [wd_budget_code_l hZF.1 hKp hKq D]
  constructor
  · intro hpD
    obtain_dep ⟨_, n', F_n', t_n', ξ', τ', q', hn', hFn', htn', hξ'τ', hKq', hKp'⟩ := (hPred.2 p).mp hpD
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hKp hKp'
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hKq hKq'
    obtain ⟨_, rfl⟩ := kpair_injective_l M htn htn'
    have hEqF := hArr.2 n F_n' F_n hFn' hFn
    exact hEqF ▸ hξ'τ'
  · intro hξτ
    have hpV : M.mem p V_η :=
      wd_pair_mem_l hZF hVη hLimη htnV (wd_pair_mem_l hZF hVη hLimη hξV hτV hKq) hKp
    exact (hPred.2 p).mpr ⟨hpV, n, F_n, t_n, ξ, τ, q, hn, hFn, htn, hξτ, hKq, hKp⟩

end NsNiceArray

section ExtPullback

/-- 在 `Coll(ω₁, < η)` 扩张 `E = M[G]` 中，将任意满足 `S' ⊆ e_η(κ)` 的集合回拉为落入 `V_η` 的 nice 名称。 -/
theorem lcoll_nice_sub_from_ext_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ η V_η B_η R_η e₀ b_G : M.Domain}
    (hω : M.IsOmega ω) (hωη : M.mem ω η)
    (hκ : M.IsHartogsNumber (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ ω)
    (hκη : M.mem κ η)
    (hRegη : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hStrη : M.IsStrongLimitCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hVη : V_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η V_η)
    (hColη : Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ η B_η R_η)
    (O : Cond_order_d M B_η R_η B_η)
    (he₀ : ∀ x, ¬ M.mem x e₀) (he₀B : M.mem e₀ B_η)
    {G : M.Domain → Prop} (hG : Generic_d M B_η R_η B_η G)
    (he₀G : G e₀) (hbG : G b_G)
    (e_η : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B_η R_η B_η G).Domain)
    (hi : Function.Injective e_η)
    (he : ∀ a y, (extension_l M (ZFC.models_zf_l hZFC) B_η R_η B_η G).mem y (e_η a) ↔ ∃ x, M.mem x a ∧ e_η x = y)
    (hv_b : ∀ a s', Check_d M b_G a s' → Qval_d M B_η R_η B_η G s' (e_η a))
    {S' : (extension_l M (ZFC.models_zf_l hZFC) B_η R_η B_η G).Domain}
    (hS' : (extension_l M (ZFC.models_zf_l hZFC) B_η R_η B_η G).MemberSubset S' (e_η κ)) :
    ∃ τ, Lcoll_nice_sub_d M e₀ κ B_η τ ∧ M.mem τ V_η ∧ Qval_d M B_η R_η B_η G τ S' := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  let E := extension_l M hZF B_η R_η B_η G
  have hv := lcoll_check_top_qval_l O hZF hG he₀G hbG e_η hv_b
  obtain_dep ⟨σ₀, _, hσ₀Val⟩ := value_name_l S'
  obtain_dep ⟨hBsubV, _⟩ := lcoll_v_eta_equinum_l hZFC hω hωη hκ hκη hRegη hStrη hVη hColη
  obtain ⟨hωκ, hKord⟩ := (show M.mem ω κ ∧ M.IsOrdinal κ from ⟨by
    obtain ⟨idω, hidω⟩ := ZF.exists_identityBijection hZF I ω
    exact (hκ.2 ω (hω.isOrdinal hKP)).mpr ⟨idω, hidω.1⟩, hκ.1⟩)
  let ρA : Env M 5 := ((((⟨fun _ => B_η, fun _ => B_η⟩ : Env M 1).push R_η).push e₀).push σ₀).push η
  let φPiece : BinarySchema 5 := {
    code := closedₛ .existsE (.existsE (.conj (check_m (.bound 6) (.bound 3) (.bound 1))
      (.conj (Formula.forallMem .newest
          (.conj (.mem .newest (.bound 9))
            (.conj (.neg (Formula.extensionalEq .newest (.bound 9)))
              (mem_force_m (.bound 9) (.bound 8) (.bound 9) .newest (.bound 2) (.bound 6)))))
      (.conj (antichain_m (.bound 8) (.bound 7) (.bound 8) .newest)
      (.conj (.forallE (.imp (.mem .newest (.bound 9))
        (.imp (.neg (Formula.extensionalEq .newest (.bound 9)))
        (.imp (mem_force_m (.bound 9) (.bound 8) (.bound 9) .newest (.bound 2) (.bound 6))
          (.existsE (.conj (.mem .newest (.bound 2))
            (cmp_m (.bound 10) (.bound 9) (.bound 10) (.bound 1) .newest)))))))
      (.forallE (.iff (.mem .newest (.bound 3))
        (.existsE (.conj (.mem .newest (.bound 2)) (kpair_m (.bound 1) (.bound 3) .newest)))))))))) }
  have hPiece α P : φPiece.denote ρA α P ↔
      ∃ c_α A_α, Check_d M e₀ α c_α ∧
        (∀ q, M.mem q A_α → M.mem q B_η ∧ q ≠ B_η ∧ Mem_force_d M B_η R_η B_η q c_α σ₀) ∧
        Antichain_d M B_η R_η B_η A_α ∧
        (∀ q, M.mem q B_η → q ≠ B_η → Mem_force_d M B_η R_η B_η q c_α σ₀ →
          ∃ a, M.mem a A_α ∧ Cmp_d M B_η R_η B_η q a) ∧
        ∀ w, M.mem w P ↔ ∃ q, M.mem q A_α ∧ KPair_d M w c_α q := by
    simp only [schema_eval, φPiece, ρA, Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff, check_sat_l M hZF.1, Formula.satisfies_forallMem_iff,
      Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
      mem_force_sat_l M hZF.1, kpair_sat_l M hZF.1, antichain_sat_l M hZF.1, cmp_sat_l M hZF.1,
      Formula.satisfies_iff_iff, Definitional.Term.eval_newest,
      Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
      Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push,
      Term.eval_bound_six_push, Term.eval_bound_seven_push,
      np_eval_bound_eight_push, np_eval_bound_nine_push, np_eval_bound_ten_push, np_eval_const]
  obtain_dep ⟨F_s, hFs, hFsSpec⟩ := ZFC.uniformize_formula_l I hZFC φPiece ρA (X := κ) (Y := V_η) (fun α hα => by
    obtain_dep ⟨c_α, hc_α, _, _⟩ := zf_check_l M hZF he₀B α
    let ρD : Env M 4 := (((⟨fun _ => B_η, fun _ => B_η⟩ : Env M 1).push R_η).push c_α).push σ₀
    let φD : UnarySchema 4 := {
      code := closedₛ .conj (.neg (Formula.extensionalEq .newest (.bound 4)))
        (mem_force_m (.bound 4) (.bound 3) (.bound 4) .newest (.bound 2) (.bound 1)) }
    obtain ⟨D_α, hDα⟩ := ZF.separation_exists_d hZF φD ρD B_η
    have hDαSpec q : M.mem q D_α ↔ M.mem q B_η ∧ q ≠ B_η ∧ Mem_force_d M B_η R_η B_η q c_α σ₀ := by
      refine (hDα q).trans (and_congr_right fun _ => ?_)
      simp only [schema_read, φD, ρD, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
        Formula.satisfies_extensionalEq_iff_eq hZF.1, mem_force_sat_l M hZF.1,
        Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
        Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push, np_eval_const]
    obtain_dep ⟨A_α, hAsub, hAanti, hAmax⟩ := antichain_subset_l hZFC O D_α
    have hAless := lcoll_eta_cc_l hZFC hω hωη hκ hκη hRegη hStrη hVη hColη hAanti
    obtain_dep ⟨μ_α, hμαη, hAleq⟩ := ZF.ordinal_small_bound_l I hZF hRegη.isCardinal.1 hAless
    let ψPair : BinarySchema 1 := { code := closedₛ kpair_m .newest (.bound 2) (.bound 1) }
    have hψPair q w : ψPair.denote ⟨fun _ => c_α, fun _ => c_α⟩ q w ↔ KPair_d M w c_α q := by
      simp only [schema_eval, ψPair, kpair_sat_l M hZF.1, Definitional.Term.eval_newest,
        Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push, np_eval_const]
    obtain ⟨P_α, hPα⟩ := ZF.exists_functionalImageOn hZF ψPair ⟨fun _ => c_α, fun _ => c_α⟩ A_α
      (fun q _ => let ⟨w, hw⟩ := I.total c_α q; ⟨w, (hψPair q w).mpr hw⟩)
      (fun q _ w₁ w₂ h1 h2 => kpair_unique_l M hZF.1 ((hψPair q w₁).mp h1) ((hψPair q w₂).mp h2))
    have hPαSpec w : M.mem w P_α ↔ ∃ q, M.mem q A_α ∧ KPair_d M w c_α q :=
      (hPα w).trans (exists_congr fun q => and_congr_right fun _ => hψPair q w)
    have hcαV := lcoll_check_v_mem_l hZFC hRegη hVη he₀ α c_α
      (hRegη.isCardinal.1.transitive κ hκη α hα) hc_α
    have hPsubV : M.MemberSubset P_α V_η := fun w hw => by
      obtain_dep ⟨q, hqA, hKw⟩ := (hPαSpec w).mp hw
      have hqB := ((hDαSpec q).mp (hAsub q hqA)).1
      exact wd_pair_mem_l hZF hVη hRegη.isLimitOrdinal hcαV (hBsubV q hqB) hKw
    obtain_dep ⟨G_p, hGpFun, hGpSpec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I ψPair
      ⟨fun _ => c_α, fun _ => c_α⟩ (source := A_α) (target := P_α)
      (fun q _ => let ⟨w, hw⟩ := I.total c_α q; ⟨w, (hψPair q w).mpr hw⟩)
      (fun q _ w₁ w₂ h1 h2 => kpair_unique_l M hZF.1 ((hψPair q w₁).mp h1) ((hψPair q w₂).mp h2))
      (fun q w hq hw => (hPαSpec w).mpr ⟨q, hq, (hψPair q w).mp hw⟩)
    have hPleq : M.CardinalLessOrEqual I P_α μ_α := by
      have hSurj : M.IsSetSurjectiveOnto I G_p A_α P_α := fun w hw => by
        obtain_dep ⟨q, hqA, hKw⟩ := (hPαSpec w).mp hw
        exact ⟨q, hqA, (hGpSpec q w).mpr ⟨hqA, (hψPair q w).mpr hKw⟩⟩
      obtain_dep ⟨gA, hgA⟩ := hAleq
      obtain_dep ⟨gS, hgS⟩ := ZFC.surjection_bound_l I hZFC hGpFun hSurj
      exact ZF.exists_compositionInjection hZF I hgS hgA
    have hPless : M.CardinalLess I P_α η := by
      obtain_dep ⟨fP, hfP⟩ := hPleq
      obtain_dep ⟨inc, hinc⟩ := ZF.exists_inclusionInjection hZF I (hRegη.isCardinal.1.transitive μ_α hμαη)
      refine ⟨ZF.exists_compositionInjection hZF I hfP hinc, fun hEq => ?_⟩
      obtain_dep ⟨gE, hgE⟩ := hEq.symm hZF I
      exact ZF.cardinal_not_le_member_l I hZF hRegη.isCardinal hμαη
        (ZF.exists_compositionInjection hZF I hgE.1 hfP)
    have hPV := lcoll_small_sub_v_eta_l hZFC hω hωη hRegη hVη hPsubV hPless
    exact ⟨P_α, hPV, (hPiece α P_α).mpr ⟨c_α, A_α, hc_α, fun q hq => (hDαSpec q).mp (hAsub q hq),
      hAanti, fun q hqB hne hm => hAmax q ((hDαSpec q).mpr ⟨hqB, hne, hm⟩) hqB hne, hPαSpec⟩⟩)
  obtain_dep ⟨C_fam, hCfam⟩ := ZF.exists_range_of_setFunction hZF I hFs.1 hFs.2.1
  obtain ⟨τ, hτU⟩ := KP.exists_union hKP C_fam
  have hτNice : Lcoll_nice_sub_d M e₀ κ B_η τ := fun w hw => by
    obtain_dep ⟨P, hPC, hwP⟩ := (hτU w).mp hw
    obtain ⟨α, hαP⟩ := (hCfam P).mp hPC
    have hακ := hFs.input_mem_of_pairMember hαP
    obtain_dep ⟨c_α, A_α, hc_α, hAsub, _, _, hPspec⟩ := (hPiece α P).mp (hFsSpec α P hαP)
    obtain_dep ⟨q, hqA, hKw⟩ := (hPspec w).mp hwP
    obtain_dep ⟨hqB, hne, _⟩ := hAsub q hqA
    exact_pack ⟨α, c_α, q, hακ, hc_α, hqB, hne, hKw⟩
  have hτSubV : M.MemberSubset τ V_η := fun w hw => by
    obtain_dep ⟨α, s, q, hακ, hs, hqB, _, hKw⟩ := hτNice w hw
    exact wd_pair_mem_l hZF hVη hRegη.isLimitOrdinal
      (lcoll_check_v_mem_l hZFC hRegη hVη he₀ α s (hRegη.isCardinal.1.transitive κ hκη α hακ) hs)
      (hBsubV q hqB) hKw
  have hCleqκ : M.CardinalLessOrEqual I C_fam κ := by
    have hFsSurj : M.IsSetSurjectiveOnto I F_s κ C_fam := fun P hP => by
      obtain ⟨α, hαP⟩ := (hCfam P).mp hP
      exact ⟨α, hFs.input_mem_of_pairMember hαP, hαP⟩
    have hFsSub : M.IsSetFunctionFromTo I F_s κ C_fam :=
      ⟨hFs.1, hFs.2.1, fun α hα => let ⟨P, _, hαP⟩ := hFs.2.2 α hα
        ⟨P, (hCfam P).mpr ⟨α, hαP⟩, hαP⟩⟩
    exact ZFC.surjection_bound_l I hZFC hFsSub hFsSurj
  obtain_dep ⟨ν, hνη, hτleq⟩ := ZFC.small_union_l I hZFC hω hRegη hωη hκη hCleqκ hτU (fun P hPC => by
    obtain ⟨α, hαP⟩ := (hCfam P).mp hPC
    have hPV := hFs.output_mem_of_pairMember hαP
    have hPη : M.CardinalLess I P η := by
      have hH := ZFC.inaccessible_hereditary_l I hZFC hω hωη hRegη hStrη hVη
      obtain_dep ⟨T, μ, hT, hμη, hTleq⟩ := (hH P).mp hPV
      obtain_dep ⟨fT, hfT⟩ := hTleq
      obtain_dep ⟨incT, hincT⟩ := ZF.exists_inclusionInjection hZF I (hT.1 P hT.2.1)
      obtain ⟨incμ, hincμ⟩ := ZF.exists_inclusionInjection hZF I (hRegη.isCardinal.1.transitive μ hμη)
      obtain ⟨fPleq, hPleqμ⟩ := ZF.exists_compositionInjection hZF I hincT hfT
      obtain ⟨fPη, hfPη⟩ := ZF.exists_compositionInjection hZF I hPleqμ hincμ
      refine ⟨⟨fPη, hfPη⟩, fun hEq => ?_⟩
      obtain_dep ⟨gE, hgE⟩ := hEq.symm hZF I
      exact ZF.cardinal_not_le_member_l I hZF hRegη.isCardinal hμη
        (ZF.exists_compositionInjection hZF I hgE.1 hPleqμ)
    exact ZF.ordinal_small_bound_l I hZF hRegη.isCardinal.1 hPη)
  have hτLess : M.CardinalLess I τ η := by
    obtain ⟨fτ, hfτ⟩ := hτleq
    obtain_dep ⟨inc, hinc⟩ := ZF.exists_inclusionInjection hZF I (hRegη.isCardinal.1.transitive ν hνη)
    refine ⟨ZF.exists_compositionInjection hZF I hfτ hinc, fun hEq => ?_⟩
    obtain_dep ⟨gE, hgE⟩ := hEq.symm hZF I
    exact ZF.cardinal_not_le_member_l I hZF hRegη.isCardinal hνη
      (ZF.exists_compositionInjection hZF I hgE.1 hfτ)
  have hτV := lcoll_small_sub_v_eta_l hZFC hω hωη hRegη hVη hτSubV hτLess
  have hExt := extension_ext_l O hZF hG
  have hτName := lcoll_nice_sub_name_l hZF he₀B hτNice
  obtain ⟨S_τ, hSτVal⟩ := name_value_l (R := R_η) (z := B_η) (U := G) hτName
  obtain ⟨hSτSub, hSτPt⟩ := lcoll_nice_sub_val_l O hZF hG e_η hi he hv hτNice hSτVal
  have hEqVal : S_τ = S' := by
    apply hExt.eq_of_same_members
    intro x
    constructor
    · intro hx
      obtain ⟨α, hακ, rfl⟩ := (he κ x).mp (hSτSub x hx)
      obtain_dep ⟨s, q, hs, hsq, hqG⟩ := (hSτPt α hακ).mp hx
      obtain_dep ⟨w, hKw, hwτ⟩ := hsq
      obtain_dep ⟨P, hPC, hwP⟩ := (hτU w).mp hwτ
      obtain ⟨α', hα'P⟩ := (hCfam P).mp hPC
      obtain_dep ⟨c_α', A_α', hc_α', hAsub, _, _, hPspec⟩ := (hPiece α' P).mp (hFsSpec α' P hα'P)
      obtain_dep ⟨q', hq'A, hKw'⟩ := (hPspec w).mp hwP
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hKw hKw'
      have hq'm := (hAsub q hq'A).2.2
      have hαEq : α' = α := hi (qval_unique_l (hv α' s hc_α') (hv α s hs))
      exact hαEq ▸ (qval_mem_forcing_l O hZF hG (hv α' s hc_α') hσ₀Val).mp ⟨q, hqG, hq'm⟩
    · intro hx
      obtain ⟨α, hακ, rfl⟩ := (he κ x).mp (hS' x hx)
      obtain_dep ⟨P, _, hαP⟩ := hFs.2.2 α hακ
      obtain_dep ⟨c_α, A_α, hc_α, hAsub, _, hAmax, hPspec⟩ := (hPiece α P).mp (hFsSpec α P hαP)
      obtain_dep ⟨r, hrG, hrm⟩ := (qval_mem_forcing_l O hZF hG (hv α c_α hc_α) hσ₀Val).mpr hx
      let ηD : Env M 4 := (((⟨fun _ => B_η, fun _ => B_η⟩ : Env M 1).push R_η).push A_α).push B_η
      let ψDense : UnarySchema 4 := {
        code := closedₛ .existsE (.conj (.mem .newest (.bound 3))
          (below_m (.bound 5) (.bound 4) (.bound 5) (.bound 1) .newest)) }
      have hψDense u : ψDense.denote ηD u ↔ ∃ a, M.mem a A_α ∧ Below_d M B_η R_η B_η u a := by
        simp only [schema_eval, ψDense, ηD, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
          Formula.satisfies_mem_iff, below_sat_l M hZF.1, Definitional.Term.eval_newest,
          Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
          Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push,
          np_eval_const]
      obtain_dep ⟨D_meet, hDmeet⟩ := ZF.separation_exists_d hZF ψDense ηD B_η
      have hDense : Dense_d M B_η R_η B_η (fun u => M.mem u D_meet) r := by
        intro u hu
        have huForce : Mem_force_d M B_η R_η B_η u c_α σ₀ :=
          (regular_mem_l O c_α σ₀).1 r u (hG.proper r hrG).1 hu hrm
        obtain_dep ⟨a, haA, u', hu'u, hu'a⟩ := hAmax u hu.1 hu.2.1 huForce
        exact ⟨u', hu'u,
          (hDmeet u').mpr ⟨hu'u.1, (hψDense u').mpr ⟨a, haA, ⟨hu'u.1, hu'u.2.1, hu'a⟩⟩⟩⟩
      obtain_dep ⟨u, huG, huD⟩ := hG.meets r hrG D_meet hDense
      obtain_dep ⟨a, haA, hua⟩ := (hψDense u).mp ((hDmeet u).mp huD).2
      have haG : G a := hG.upward u a huG (hAsub a haA).1 hua.2.2
      exact (hSτPt α hακ).mpr ⟨c_α, a, hc_α, by
        obtain_dep ⟨w, hKw⟩ := I.total c_α a
        exact ⟨w, hKw, (hτU w).mpr ⟨P, (hCfam P).mpr ⟨α, hαP⟩, (hPspec w).mpr ⟨a, haA, hKw⟩⟩⟩,
        haG⟩
  exact ⟨τ, hτNice, hτV, hEqVal ▸ hSτVal⟩

end ExtPullback


import YesMetaZFC.Model.Forcing.Truth.ClosedReading
import YesMetaZFC.SetTheory.Pmax.Prep.LevyCardinals
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinBudget
import YesMetaZFC.Model.Forcing.Stage.AntichainChoice
import YesMetaZFC.Model.Forcing.Check.Order
import YesMetaZFC.SetTheory.Card.SmallUnion
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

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
theoremₛ prep_iso_stationary_l {E₁ E₂ : Structure.{u}} (φ : E₁.Domain → E₂.Domain)
    (hMem : ∀ x y, E₁.mem x y ↔ E₂.mem (φ x) (φ y))
    (hSurj : Function.Surjective φ) {κ S : E₁.Domain} :
    Oc_stationary_d (φ κ) (φ S) ↔ Oc_stationary_d κ S := by
  transferₛ via φ

/-- 沿双射 `∈`-同构保持 `Ns_predense_fam_d`。 -/
theoremₛ iso_ns_predense_fam_l .. (φ hMem hSurj) {κ A} :
    Ns_predense_fam_d (φ κ) (φ A) ↔ Ns_predense_fam_d κ A := by
  transferₛ via φ

end NsPredense

section LcollNiceSub

/-- 在满足同一泛型的扩张中，由顶条件 `e₀` 构造的规范名称与由 `b` 构造的规范名称求值相同。 -/
theoremₛ lcoll_check_top_qval_l {M : Structure.{u}} {B R z : M.Domain}
    (O : Cond_order_d M B R z) (hZF : M.Models ZF) {G : M.Domain → Prop}
    (hG : Generic_d M B R z G) {e₀ b : M.Domain} (he₀ : G e₀) (hb : G b)
    (e : M.Domain → (extension_l M hZF B R z G).Domain)
    (hv : ∀ a s', Check_d M b a s' → Qval_d M B R z G s' (e a)) :
    ∀ a s, Check_d M e₀ a s → Qval_d M B R z G s (e a) := by
  intro a s hs
  obtain_dep ⟨r, hrG, hre₀, hrb⟩ := hG.directed e₀ b he₀ hb
  obtain_dep ⟨s', hs', _, _⟩ := zf_check_l M hZF (hG.proper b hb).1 a
  obtain_dep ⟨x, hx⟩ := name_value_l (R := R) (z := z) (U := G)
    (check_name_l M (check_range_l M hZF) (hG.proper e₀ he₀).1 hs)
  have hEq := check_force_bases_l O hZF (hG.proper e₀ he₀).1 (hG.proper b hb).1 hs hs'
    (hG.proper r hrG).1 hre₀ hrb
  exact ((qval_eq_l O hZF hG hx (hv a s' hs')).mp ⟨r, hrG, hEq⟩) ▸ hx

/-- `B` 中关于地面序数 `κ` 子集的 nice 名称：每项为 `⟨check_α, q⟩`，其中 `α ∈ κ`、`q ∈ B`、`q ≠ B`。 -/
set_predicate Lcoll_nice_sub_d[M] / lcoll_nice_sub_m (e₀ κ B τ) in M :=
  ⟪∀ w ∈ τ,  ∃ α s q, α ∈ κ ∧ check_sat_l(e₀, α, s) ∧ q ∈ B ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(q, B) ∧
    KPair_d(w, s, q)⟫

/-- `Lcoll_nice_sub_d` 自动满足 `Name_d M B τ`。 -/
theoremₛ lcoll_nice_sub_name_l {M} (hZF) {e₀ κ B τ}
    (he₀B : M.mem e₀ B) (hNice : Lcoll_nice_sub_d M e₀ κ B τ) : Name_d M B τ := by
  refine (name_unfold_l M (name_ops_l M hZF) B τ).mpr fun p hp => ?_
  obtain_dep ⟨_, s, q, _, hs, hqB, _, hKp⟩ := hNice p hp
  exact ⟨s, q, hKp, hqB, by balance [check_name_l, check_range_l]⟩

/-- `Lcoll_nice_sub_d` 名称在扩张 `E` 中的值必为 `e(κ)` 的子集，且逐点由 `G` 决定成员关系。 -/
theoremₛ lcoll_nice_sub_val_l {M : Structure.{u}} {B R z e₀ κ τ : M.Domain}
    (O hZF) {G : M.Domain → Prop}
    (hG e)
    (hi : Function.Injective e)
    (he : ∀ a y, (extension_l M hZF B R z G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (hv : ∀ a s, Check_d M e₀ a s → Qval_d M B R z G s (e a))
    (hNice)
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
      have hEq : e α' = e α := by balance [qval_unique_l, hv]
      obtain rfl := hi hEq
      balance via []
    · rintro ⟨s, q, hs, hsq, hqG⟩
      exact (qval_mem_l O hZF hG hA).mpr ⟨s, q, hsq, hqG, hv α s hs⟩

section
variable (hZF : M.Models ZF)
local_alias "K" => ZF.modelsKP hZF
local_alias "I" => kpair_interpretation_l M hZF.1 (KP.exists_pair K)

private set_predicate V_ord_mem_ind_d / v_ord_mem_ind_m (a) in M using I, hZF.1 :=
  ⟪Formula.satisfies_isOrdinal_iff(a) → ∀ W, v_sat_l(a, W) →
    ∀ b, Formula.satisfies_isOrdinal_iff(b) → b ∈ W → b ∈ a⟫

/-- 序数 `β` 属于 `V_α` 当且仅当 `β ∈ α`。 -/
theoremₛ v_ordinal_mem_iff_l
    {α V β} (hα : M.IsOrdinal α) (hV : V_d I α V)
    (hβ : M.IsOrdinal β) : M.mem β V ↔ M.mem β α := by
  refine ⟨?_, ZF.v_ordinal_mem_l I hZF hV⟩
  let φ : UnarySchema 0 := { code := closedₛ v_ord_mem_ind_m .newest }
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => α⟩
  have hφ a : φ.denote ρ a ↔ V_ord_mem_ind_d hZF a :=
    v_ord_mem_ind_sat_l hZF (ρ.push a) .newest
  refine (hφ α).mp (ZF.mem_ind_l M hZF I φ ρ ?_ α) hα V hV β hβ
  intro a ih
  refine (hφ a).mpr fun ha W hW b hb hbW => ?_
  obtain_dep ⟨γ, U, hγa, hU, hbU⟩ := (ZF.v_unfold_l I hZF hW b).mp hbW
  rcases hb.trichotomy hZF.1 ha (KP.difference_exists_d K) (KP.intersection_exists_d K b a) with
    hSame | hba | hab
  · have hEq := hZF.1.eq_of_same_members b a hSame
    exact False.elim (KP.mem_irrefl_d K γ
      ((hφ γ).mp (ih γ hγa) (ha.mem hγa) U hU γ (ha.mem hγa) (hbU γ (hEq ▸ hγa))))
  · exact hba
  · exact False.elim (KP.mem_irrefl_d K γ
      ((hφ γ).mp (ih γ hγa) (ha.mem hγa) U hU γ (ha.mem hγa) (by balance [hbU, hb.transitive])))

private theoremₛ lcoll_v_step_succ_l
    {μ μ₁ V V₁ : M.Domain}
    (hV : V_d I μ V) (hV₁ : V_d I μ₁ V₁) (hμ : M.mem μ μ₁) :
    (∀ x, M.mem x V → M.mem x V₁) ∧
    ∀ A, M.MemberSubset A V → M.mem A V₁ :=
  ⟨ZF.v_mono_l I hZF hV hV₁ ((v_ordinal_l I hV₁).transitive μ hμ),
    fun A hSub => (ZF.v_unfold_l I hZF hV₁ A).mpr ⟨μ, V, hμ, hV, hSub⟩⟩

/-- 若 `Lcoll_nice_sub_d M e₀ κ B_η τ` 满足 `τ ∈ V_δ`（`δ` 极限序数），
则 `τ` 中所有条件都落入初段 `B_δ`，从而无需截断即满足 `Lcoll_nice_sub_d M e₀ κ B_δ τ`。 -/
theoremₛ lcoll_nice_sub_from_v_mem_l
    {ω κ δ η V_δ B_η R_η B_δ R_δ e₀ τ}
    (hColη : Lcoll_d I ω κ η B_η R_η)
    (hColδ : Lcoll_d I ω κ δ B_δ R_δ)
    (hηOrd : M.IsOrdinal η) (hδOrd : M.IsOrdinal δ)
    (hVδ : V_d I δ V_δ)
    (hτV : M.mem τ V_δ)
    (hNice : Lcoll_nice_sub_d M e₀ κ B_η τ) :
    Lcoll_nice_sub_d M e₀ κ B_δ τ := by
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
    obtain_dep ⟨u₁, u₂, hu₁, _, hpu⟩ := (prep_kpair_iff_l hZF.1 I pq u y).mp hCpq
    have huV : M.mem u V_δ :=
      hTr u₁ (hTr pq hpqV u₁ ((hpu u₁).mpr (Or.inl rfl))) u ((hu₁ u).mpr rfl)
    obtain_dep ⟨v₁, v₂, hv₁, _, huv⟩ := hKu
    have hξV : M.mem ξ V_δ :=
      hTr v₁ (hTr u huV v₁ ((huv v₁).mpr (Or.inl rfl))) ξ ((hv₁ ξ).mpr rfl)
    have hξδ : M.mem ξ δ := by balance [Iff.mp, v_ordinal_mem_iff_l, hηOrd.mem]
    exact_pack ⟨ξ, γ, hKu', hξδ, hγκ, hyξ⟩),
    hCond.2.2⟩
  exact_pack ⟨α, s, q, hακ, hs, hqBδ, fun hEq => KP.mem_irrefl_d K B_δ (hEq ▸ hqBδ), hKw'⟩

end

section
variable (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair K)

private set_predicate Check_v_mem_step_d / check_v_mem_step_m (δ e₀ a) in M using I, hZFC.1 :=
  ⟪a ∈ δ → ∀ s, check_sat_l(e₀, a, s) → ∃ μ W, μ ∈ δ ∧ v_sat_l(μ, W) ∧ s ∈ W⟫

private set_predicate Check_v_mem_witness_d / check_v_mem_witness_m (e₀ β μ) in M using I, hZFC.1 :=
  ⟪∃ W s', v_sat_l(μ, W) ∧ check_sat_l(e₀, β, s') ∧ s' ∈ W⟫

/-- 在任意正则基数 `δ > ω` 处，对每个 `α ∈ δ`，其规范名称 `Check_d M e₀ α s` 必落入 `V_δ`。 -/
theoremₛ lcoll_check_v_mem_l
    {δ V_δ e₀ : M.Domain}
    (hRegδ : M.IsRegularCardinal I δ)
    (hVδ : V_d I δ V_δ)
    (he₀ : ∀ x, ¬ M.mem x e₀) :
    ∀ α s, M.mem α δ → Check_d M e₀ α s → M.mem s V_δ := by
  have hOrdδ := hRegδ.isCardinal.1
  let ρ : Env M 2 := (⟨fun _ => δ, fun _ => δ⟩ : Env M 1).push e₀
  let φ : UnarySchema 2 := { code := closedₛ check_v_mem_step_m (.bound 2) (.bound 1) .newest }
  have hφ a : φ.denote ρ a ↔ Check_v_mem_step_d hZFC δ e₀ a :=
    check_v_mem_step_sat_l hZFC (ρ.push a) (.bound 2) (.bound 1) .newest
  intro α s hαδ hCk
  have hStep := (hφ α).mp (ZF.mem_ind_l M Z I φ ρ (fun a ih => (hφ a).mpr fun ha s hs => by
    let ψ : BinarySchema 2 := { code := closedₛ check_v_mem_witness_m (.bound 2) (.bound 1) .newest }
    have hψ β μ : ψ.denote ρ β μ ↔ Check_v_mem_witness_d hZFC e₀ β μ :=
      check_v_mem_witness_sat_l hZFC ((ρ.push β).push μ) (.bound 2) (.bound 1) .newest
    have hsCk := hs
    obtain_dep ⟨F, hFs, hFgraph⟩ := hs
    obtain_dep ⟨G, hG, hGspec⟩ := ZFC.uniformize_formula_l I hZFC ψ ρ (X := a) (Y := δ) (fun β hβ => by
      obtain_dep ⟨s', hs'⟩ := (hFs.2 a s hFgraph).1 β hβ
      obtain_dep ⟨μ, W, hμ, hW, hs'W⟩ := (hφ β).mp (ih β hβ) (hOrdδ.transitive a ha β hβ) s' ⟨F, hFs, hs'⟩
      exact ⟨μ, hμ, (hψ β μ).mpr ⟨W, s', hW, ⟨F, hFs, hs'⟩, hs'W⟩⟩)
    letₛ R := ⟪ranₛ(G)⟫
    obtain_dep ⟨μ₀, hμ₀δ, hBound⟩ := (hRegδ.range_bounded_of_domain_mem Z I ha hG hR).exists_bound
    obtain_dep ⟨μ₁, hμ₁δ, h₀₁⟩ := hRegδ.isLimitOrdinal.2.2 μ₀ hμ₀δ
    obtain_dep ⟨μ₂, hμ₂δ, h₁₂⟩ := hRegδ.isLimitOrdinal.2.2 μ₁ hμ₁δ
    obtain_dep ⟨μ₃, hμ₃δ, h₂₃⟩ := hRegδ.isLimitOrdinal.2.2 μ₂ hμ₂δ
    obtain_dep ⟨μ₄, hμ₄δ, h₃₄⟩ := hRegδ.isLimitOrdinal.2.2 μ₃ hμ₃δ
    obtain ⟨W₀, hW₀⟩ := ZF.v_exists_l I Z (hOrdδ.mem hμ₀δ)
    obtain ⟨W₁, hW₁⟩ := ZF.v_exists_l I Z (hOrdδ.mem hμ₁δ)
    obtain ⟨W₂, hW₂⟩ := ZF.v_exists_l I Z (hOrdδ.mem hμ₂δ)
    obtain ⟨W₃, hW₃⟩ := ZF.v_exists_l I Z (hOrdδ.mem hμ₃δ)
    obtain ⟨W₄, hW₄⟩ := ZF.v_exists_l I Z (hOrdδ.mem hμ₄δ)
    have h01 := lcoll_v_step_succ_l Z hW₀ hW₁ h₀₁
    have h12 := lcoll_v_step_succ_l Z hW₁ hW₂ h₁₂
    have h23 := lcoll_v_step_succ_l Z hW₂ hW₃ h₂₃
    have h34 := lcoll_v_step_succ_l Z hW₃ hW₄ h₃₄
    have he₀W₁ : M.mem e₀ W₁ := h01.2 e₀ (fun z hz => False.elim (he₀ z hz))
    have hsSubW₃ : M.MemberSubset s W₃ := fun p hp => by
      obtain_dep ⟨β, s', hβa, hs', hKp⟩ := (check_mem_l M hZFC.1 (check_ind_l M Z) hsCk p).mp hp
      obtain_dep ⟨μ, hμδ, hGβμ⟩ := hG.2.2 β hβa
      obtain_dep ⟨W, s'', hW, hs'', hs''W⟩ := (hψ β μ).mp (hGspec β μ hGβμ)
      have hsEq := check_unique_l M hZFC.1 (check_ind_l M Z) e₀ β s' s'' hs' hs''
      have hs'W := hsEq ▸ hs''W
      have hs'W₁ : M.mem s' W₁ := by
        rcases hBound μ ((hR μ).mpr ⟨β, hGβμ⟩) with rfl | hμμ₀
        · exact h01.1 s' ((ZF.v_unique_l I Z hW hW₀) ▸ hs'W)
        · exact h01.1 s' (ZF.v_mono_l I Z hW hW₀ ((hOrdδ.mem hμ₀δ).transitive μ hμμ₀) s' hs'W)
      obtain_dep ⟨t₁, t₂, ht₁, ht₂, hpt⟩ := hKp
      have ht₁W₂ : M.mem t₁ W₂ := h12.2 t₁ (fun z hz => (ht₁ z).mp hz ▸ hs'W₁)
      have ht₂W₂ : M.mem t₂ W₂ := h12.2 t₂ (fun z hz => ((ht₂ z).mp hz).elim (fun e => e ▸ hs'W₁) (fun e => e ▸ he₀W₁))
      exact h23.2 p (fun t ht => ((hpt t).mp ht).elim (fun e => e ▸ ht₁W₂) (fun e => e ▸ ht₂W₂))
    exact ⟨μ₄, W₄, hμ₄δ, hW₄, h34.2 s hsSubW₃⟩) α) hαδ s hCk
  obtain_dep ⟨μ, W, hμδ, hW, hsW⟩ := hStep
  exact ZF.v_mono_l I Z hW hVδ (hOrdδ.transitive μ hμδ) s hsW

/-- 沿因子分解 `lcoll_factor_agree_l`，任何 `B_α`-nice 名称在 `E_δ` 和 `E_α` 中的求值通过 `φ` 与 `e_T` 精确相等。 -/
theoremₛ lcoll_nice_sub_factor_l
    {e₀ κ B_δ R_δ B_α R_α : M.Domain}
    {G_δ G_α : M.Domain → Prop}
    (O_δ : Cond_order_d M B_δ R_δ B_δ)
    (O_α : Cond_order_d M B_α R_α B_α)
    (hGδ : Generic_d M B_δ R_δ B_δ G_δ)
    (hGα : Generic_d M B_α R_α B_α G_α)
    {E_T : Structure.{u}} (hEText : Extensional E_T)
    (φ : (extension_l M Z B_δ R_δ B_δ G_δ).Domain → E_T.Domain)
    (hφMem : ∀ x y, (extension_l M Z B_δ R_δ B_δ G_δ).mem x y ↔ E_T.mem (φ x) (φ y))
    (hφSurj : Function.Surjective φ)
    (e_δ : M.Domain → (extension_l M Z B_δ R_δ B_δ G_δ).Domain)
    (hi_δ : Function.Injective e_δ)
    (he_δ : ∀ a y, (extension_l M Z B_δ R_δ B_δ G_δ).mem y (e_δ a) ↔ ∃ x, M.mem x a ∧ e_δ x = y)
    (hv_δ : ∀ a s, Check_d M e₀ a s → Qval_d M B_δ R_δ B_δ G_δ s (e_δ a))
    (e_α : M.Domain → (extension_l M Z B_α R_α B_α G_α).Domain)
    (hi_α : Function.Injective e_α)
    (he_α : ∀ a y, (extension_l M Z B_α R_α B_α G_α).mem y (e_α a) ↔ ∃ x, M.mem x a ∧ e_α x = y)
    (hv_α : ∀ a s, Check_d M e₀ a s → Qval_d M B_α R_α B_α G_α s (e_α a))
    (e_T : (extension_l M Z B_α R_α B_α G_α).Domain → E_T.Domain)
    (he_T : ∀ a y, E_T.mem y (e_T a) ↔ ∃ x, (extension_l M Z B_α R_α B_α G_α).mem x a ∧ e_T x = y)
    (hGrd : ∀ a, φ (e_δ a) = e_T (e_α a))
    (hAgree : ∀ q, M.mem q B_α → (G_α q ↔ G_δ q))
    (hSubB : M.MemberSubset B_α B_δ)
    {τ S_δ S_α : _}
    (hNice : Lcoll_nice_sub_d M e₀ κ B_α τ)
    (hValδ : Qval_d M B_δ R_δ B_δ G_δ τ S_δ)
    (hValα : Qval_d M B_α R_α B_α G_α τ S_α) :
    φ S_δ = e_T S_α := by
  have hNiceδ : Lcoll_nice_sub_d M e₀ κ B_δ τ := fun w hw => by
    obtain_dep ⟨α₀, s, q, hακ, hs, hqB, hne, hKw⟩ := hNice w hw
    exact_pack ⟨α₀, s, q, hακ, hs, hSubB q hqB, fun hEq =>
      KP.mem_irrefl_d K B_δ (hEq ▸ hSubB q hqB), hKw⟩
  obtain ⟨hSubδ, hPtδ⟩ := lcoll_nice_sub_val_l O_δ Z hGδ e_δ hi_δ he_δ hv_δ hNiceδ hValδ
  obtain ⟨hSubα, hPtα⟩ := lcoll_nice_sub_val_l O_α Z hGα e_α hi_α he_α hv_α hNice hValα
  apply hEText.eq_of_same_members
  intro y
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ := hφSurj y
    have hxδ := (hφMem x S_δ).mpr hy
    obtain ⟨a, haκ, rfl⟩ := (he_δ κ x).mp (hSubδ x hxδ)
    obtain_dep ⟨s, q, hs, ⟨w, hKw, hwτ⟩, hqGδ⟩ := (hPtδ a haκ).mp hxδ
    obtain_dep ⟨_, _, q', _, _, hqBα, _, hKw'⟩ := hNice w hwτ
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hKw hKw'
    have hqGα : G_α q := (hAgree q hqBα).mpr hqGδ
    have haα := (hPtα a haκ).mpr ⟨s, q, hs, ⟨w, hKw, hwτ⟩, hqGα⟩
    exact (he_T S_α (φ (e_δ a))).mpr ⟨e_α a, haα, (hGrd a).symm⟩
  · intro hy
    obtain ⟨x', hx'α, rfl⟩ := (he_T S_α y).mp hy
    obtain ⟨a, haκ, rfl⟩ := (he_α κ x').mp (hSubα x' hx'α)
    obtain_dep ⟨s, q, hs, ⟨w, hKw, hwτ⟩, hqGα⟩ := (hPtα a haκ).mp hx'α
    obtain_dep ⟨_, _, q', _, _, hqBα, _, hKw'⟩ := hNice w hwτ
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hKw hKw'
    have hqGδ : G_δ q := (hAgree q hqBα).mp hqGα
    have haδ := (hPtδ a haκ).mpr ⟨s, q, hs, ⟨w, hKw, hwτ⟩, hqGδ⟩
    exact hGrd a ▸ (hφMem (e_δ a) S_δ).mp haδ

end

end LcollNiceSub

section NsNiceArray

/-- 由 `F_row` 在 `δ` 上的像名称 `{τ_ξ : ξ ∈ δ}` 装配 `B`-名称
`A_name = {⟨τ, e₀⟩ : ∃ ξ ∈ δ, Entry_d M ξ τ F_row}`。 -/
noncomputable def Ns_nice_fam_name_d (M : Structure.{u}) (e₀ δ F_row A_name : M.Domain) : Prop :=
  (∀ w, M.mem w A_name → ∃ ξ τ, M.mem ξ δ ∧ Entry_d M ξ τ F_row ∧ KPair_d M w τ e₀) ∧
  ∀ ξ τ, M.mem ξ δ → Entry_d M ξ τ F_row → Entry_d M τ e₀ A_name

set_predicate existing Ns_nice_fam_name_d / ns_nice_fam_name_m (e₀ δ F_row A_name) in M :=
  ⟪(∀ w ∈ A_name, ∃ ξ τ, ξ ∈ δ ∧ entry_sat_l(ξ, τ, F_row) ∧ KPair_d(w, τ, e₀)) ∧
    ∀ ξ τ, ξ ∈ δ → entry_sat_l(ξ, τ, F_row) → entry_sat_l(τ, e₀, A_name)⟫

theoremₛ ns_nice_fam_name_exists_l {M : Structure.{u}} (hZF : M.Models ZF)
    (e₀ δ F_row : M.Domain) : ∃ A_name, Ns_nice_fam_name_d M e₀ δ F_row A_name := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  letₛ F_δ := ⟪p ∈ F_row | ∃ ξ τ, ξ ∈ δ ∧ KPair_d(p, ξ, τ)⟫
  obtainₛ A_name, hA := ⟪p ∈ F_δ ↦ w | ∃ ξ τ, KPair_d(p, ξ, τ) ∧ KPair_d(w, τ, e₀)⟫
  case total =>
    intro p hp
    obtain_dep ⟨_, ξ, τ, _, hKp⟩ := (hF_δ p).mp hp
    balance via [I.total τ e₀]
  case unique =>
    intro p _ w₁ w₂ h1 h2
    obtain_dep ⟨_, τ₁, hKp₁, hKw₁⟩ := h1
    obtain_dep ⟨_, τ₂, hKp₂, hKw₂⟩ := h2
    obtain ⟨_, rfl⟩ := kpair_injective_l M hKp₁ hKp₂
    balance [kpair_unique_l, hZF.1]
  refine ⟨A_name, fun w hw => ?_, fun ξ τ hξ hEntry => ?_⟩
  · obtain_dep ⟨p, hp, ξ', τ', hKp', hKw⟩ := (hA w).mp hw
    obtain_dep ⟨hpRow, ξ, τ, hξδ, hKp⟩ := (hF_δ p).mp hp
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hKp hKp'
    balance via []
  · obtain_dep ⟨p, hKp, hpRow⟩ := hEntry
    obtain_dep ⟨w, hKw⟩ := I.total τ e₀
    exact ⟨w, hKw, (hA w).mpr ⟨p, (hF_δ p).mpr ⟨hpRow, ξ, τ, hξ, hKp⟩, ⟨ξ, τ, hKp, hKw⟩⟩⟩

theoremₛ ns_nice_fam_name_unique_l {M} (hE : Extensional M)
    {e₀ δ F_row A₁ A₂}
    (h1 : Ns_nice_fam_name_d M e₀ δ F_row A₁) (h2 : Ns_nice_fam_name_d M e₀ δ F_row A₂) :
    A₁ = A₂ := by
  refine hE.eq_of_same_members A₁ A₂ fun w => ⟨fun hw => ?_, fun hw => ?_⟩
  · obtain_dep ⟨ξ, τ, hξ, hEntry, hKw⟩ := h1.1 w hw
    obtain_dep ⟨w', hKw', hw'A2⟩ := h2.2 ξ τ hξ hEntry
    exact kpair_unique_l M hE hKw' hKw ▸ hw'A2
  · obtain_dep ⟨ξ, τ, hξ, hEntry, hKw⟩ := h2.1 w hw
    obtain_dep ⟨w', hKw', hw'A1⟩ := h1.2 ξ τ hξ hEntry
    exact kpair_unique_l M hE hKw' hKw ▸ hw'A1

theoremₛ ns_nice_fam_name_name_l {M} (hZF)
    {e₀ κ δ B F_row A_name} (he₀B : M.mem e₀ B)
    (hNice : ∀ ξ τ, M.mem ξ δ → Entry_d M ξ τ F_row → Lcoll_nice_sub_d M e₀ κ B τ)
    (hFam : Ns_nice_fam_name_d M e₀ δ F_row A_name) : Name_d M B A_name := by
  refine (name_unfold_l M (name_ops_l M hZF) B A_name).mpr fun p hp => ?_
  obtain_dep ⟨ξ, τ, hξ, hEntry, hKp⟩ := hFam.1 p hp
  exact ⟨τ, e₀, hKp, he₀B, by balance [lcoll_nice_sub_name_l, hNice]⟩

theoremₛ ns_nice_fam_name_val_l {M : Structure.{u}} {B R z e₀ δ F_row A_name : M.Domain}
    (O : Cond_order_d M B R z) (hZF) {G : M.Domain → Prop}
    (hG : Generic_d M B R z G) (he₀G : G e₀)
    (hFam)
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
variable (I : kpair_convention_l.Interpretation M)

set_predicate Ns_nice_array_d / ns_nice_array_m (ω κ η V_η e₀ B_η R_η T_arr) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(T_arr) ∧ Formula.satisfies_isDomain_iff(ω, T_arr) ∧
    (∀ x, x ∉ e₀) ∧ e₀ ∈ B_η ∧ ∀ n F, Formula.satisfies_orderedPairMem_iff(n, F, T_arr) →
    Formula.satisfies_isFunction_iff(F) ∧ Formula.satisfies_isDomain_iff(η, F) ∧
    (∀ ξ τ, Formula.satisfies_orderedPairMem_iff(ξ, τ, F) →
      lcoll_nice_sub_sat_l(e₀, κ, B_η, τ) ∧ τ ∈ V_η) ∧
    ∃ c_κ A_n, check_sat_l(e₀, κ, c_κ) ∧ ns_nice_fam_name_sat_l(e₀, η, F, A_n) ∧
      force_closed_read_l[⟨(ns_predense_fam_m (.bound 0) (.bound 1) : Formula 1 2),
        ns_predense_fam_m_freeClosed _ _ rfl rfl⟩]
        (consₛ(c_κ, constₛ(1, A_n)), B_η, R_η, B_η, e₀, B_η)⟫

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

section
variable (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))

theoremₛ ns_array_pred_exists_l
    (ω V_η s₀ T_arr : M.Domain) :
    ∃ D, Ns_array_pred_d I ω V_η s₀ T_arr D := by
  letₛ D := ⟪p ∈ V_η |
    ∃ n F_n t_n ξ τ q, n ∈ ω ∧ ⟨n, F_n⟩[_] ∈ T_arr ∧ KPair_d(t_n, s₀, n) ∧ ⟨ξ, τ⟩[_] ∈ F_n ∧
      KPair_d(q, ξ, τ) ∧ KPair_d(p, t_n, q)⟫ using I
  exact ⟨D, fun p hp => ((hD p).mp hp).1, hD⟩

/-- 从 `Ns_array_pred_d` 中按行标签 `t_n = ⟨s₀, n⟩` 无失真读回阵列元素（前提是 `t_n, ξ, τ ∈ V_η`）。 -/
theoremₛ Ns_array_pred_d.read_l
    {ω η V_η s₀ T_arr D}
    (hArr : M.IsSetFunction I T_arr)
    (hPred : Ns_array_pred_d I ω V_η s₀ T_arr D)
    (hLimη : M.IsLimitOrdinal η) (hVη : V_d I η V_η)
    {n F_n t_n ξ τ} (hn : M.mem n ω)
    (hFn : M.PairMember I n F_n T_arr)
    (htn : KPair_d M t_n s₀ n) (htnV : M.mem t_n V_η) (hξV : M.mem ξ V_η) (hτV : M.mem τ V_η) :
    Wd_budget_d D t_n ξ τ ↔ M.PairMember I ξ τ F_n := by
  obtain_dep ⟨q, hKq⟩ := I.total ξ τ
  obtain_dep ⟨p, hKp⟩ := I.total t_n q
  rw [wd_budget_code_l hZF.1 hKp hKq D]
  constructor
  · intro hpD
    obtain_dep ⟨_, n', F_n', t_n', ξ', τ', q', hn', hFn', htn', hξ'τ', hKq', hKp'⟩ := (hPred.2 p).mp hpD
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hKp hKp'
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hKq hKq'
    obtain ⟨_, rfl⟩ := kpair_injective_l M htn htn'
    exact (hArr.2 n F_n' F_n hFn' hFn) ▸ hξ'τ'
  · intro hξτ
    have hpV : M.mem p V_η :=
      wd_pair_mem_l hZF hVη hLimη htnV (wd_pair_mem_l hZF hVη hLimη hξV hτV hKq) hKp
    exact (hPred.2 p).mpr ⟨hpV, n, F_n, t_n, ξ, τ, q, hn, hFn, htn, hξτ, hKq, hKp⟩

end

end NsNiceArray

section ExtPullback

variable (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair K)

private theoremₛ lcoll_card_lt_of_le_mem_l
    {η μ X : M.Domain} (hRegη : M.IsRegularCardinal I η) (hμη : M.mem μ η)
    (hLe : M.CardinalLessOrEqual I X μ) : M.CardinalLess I X η := by
  obtain_dep ⟨fX, hfX⟩ := hLe
  letₛ inc := ⟪μ ↪ η⟫ using I via (hRegη.isCardinal.1.transitive μ hμη)
  refine ⟨(by balance [ZF.exists_compositionInjection, Z]), fun hEq => ?_⟩
  obtain_dep ⟨gE, hgE⟩ := hEq.symm Z I
  balance [ZF.cardinal_not_le_member_l, ZF.exists_compositionInjection, hgE.1, hRegη.isCardinal, Z]

private set_predicate Lcoll_ext_piece_d / lcoll_ext_piece_m (B R e₀ σ₀ α P) in M using hZFC.1 :=
  ⟪∃ c_α A_α, check_sat_l(e₀, α, c_α) ∧
    (∀ q ∈ A_α, q ∈ B ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(q, B) ∧ mem_force_sat_l(B, R, B, q, c_α, σ₀)) ∧
    antichain_sat_l(B, R, B, A_α) ∧
    (∀ q, q ∈ B → ¬ Formula.satisfies_extensionalEq_iff_eq(q, B) → mem_force_sat_l(B, R, B, q, c_α, σ₀) →
      ∃ a, a ∈ A_α ∧ cmp_sat_l(B, R, B, q, a)) ∧
    ∀ w, w ∈ P ↔ ∃ q, q ∈ A_α ∧ KPair_d(w, c_α, q)⟫

/-- 在 `Coll(ω₁, < η)` 扩张 `E = M[G]` 中，将任意满足 `S' ⊆ e_η(κ)` 的集合回拉为落入 `V_η` 的 nice 名称。 -/
theoremₛ lcoll_nice_sub_from_ext_l
    {ω κ η V_η B_η R_η e₀ b_G : M.Domain}
    (hω : M.IsOmega ω) (hωη : M.mem ω η)
    (hκ : M.IsHartogsNumber I κ ω)
    (hκη : M.mem κ η)
    (hRegη : M.IsRegularCardinal I η)
    (hStrη : M.IsStrongLimitCardinal I η)
    (hVη : V_d I η V_η)
    (hColη : Lcoll_d I ω κ η B_η R_η)
    (O : Cond_order_d M B_η R_η B_η)
    (he₀ : ∀ x, ¬ M.mem x e₀) (he₀B : M.mem e₀ B_η)
    {G : M.Domain → Prop} (hG : Generic_d M B_η R_η B_η G)
    (he₀G : G e₀) (hbG : G b_G)
    (e_η : M.Domain → (extension_l M Z B_η R_η B_η G).Domain)
    (hi : Function.Injective e_η)
    (he : ∀ a y, (extension_l M Z B_η R_η B_η G).mem y (e_η a) ↔ ∃ x, M.mem x a ∧ e_η x = y)
    (hv_b : ∀ a s', Check_d M b_G a s' → Qval_d M B_η R_η B_η G s' (e_η a))
    {S' : (extension_l M Z B_η R_η B_η G).Domain}
    (hS' : (extension_l M Z B_η R_η B_η G).MemberSubset S' (e_η κ)) :
    ∃ τ, Lcoll_nice_sub_d M e₀ κ B_η τ ∧ M.mem τ V_η ∧ Qval_d M B_η R_η B_η G τ S' := by
  let hZF := Z
  let E := extension_l M Z B_η R_η B_η G
  have hv := lcoll_check_top_qval_l O hZF hG he₀G hbG e_η hv_b
  obtain_dep ⟨σ₀, _, hσ₀Val⟩ := value_name_l S'
  obtain_dep ⟨hBsubV, _⟩ := lcoll_v_eta_equinum_l hZFC hω hωη hκ hκη hRegη hStrη hVη hColη
  have hωκ : M.mem ω κ := by
    letₛ idω := ⟪idₛ(ω)⟫ using I
    exact (hκ.2 ω (hω.isOrdinal K)).mpr ⟨idω, hidω.1⟩
  let ρA : Env M 4 := (((⟨fun _ => B_η, fun _ => B_η⟩ : Env M 1).push R_η).push e₀).push σ₀
  let φPiece : BinarySchema 4 := {
    code := closedₛ lcoll_ext_piece_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have hPiece α P : φPiece.denote ρA α P ↔ Lcoll_ext_piece_d (M := M) B_η R_η e₀ σ₀ α P :=
    lcoll_ext_piece_sat_l hZFC ((ρA.push α).push P) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F_s, hFs, hFsSpec⟩ := ZFC.uniformize_formula_l I hZFC φPiece ρA (X := κ) (Y := V_η) (fun α hα => by
    obtain_dep ⟨c_α, hc_α, _, _⟩ := zf_check_l M Z he₀B α
    letₛ D_α := ⟪q ∈ B_η | q ≠ B_η ∧ Mem_force_d(B_η, R_η, B_η, q, c_α, σ₀)⟫
    obtain_dep ⟨A_α, hAsub, hAanti, hAmax⟩ := antichain_subset_l hZFC O D_α
    have hAless := lcoll_eta_cc_l hZFC hω hωη hκ hκη hRegη hStrη hVη hColη hAanti
    obtain_dep ⟨μ_α, hμαη, hAleq⟩ := ZF.ordinal_small_bound_l I Z hRegη.isCardinal.1 hAless
    obtainₛ (via [I.total c_α, kpair_unique_l M hZFC.1]) P_α, hPα, G_p, hGpFun, hGpSpec :=
      ⟪q ∈ A_α ↦ w | KPair_d(w, c_α, q)⟫ using I
    have hcαV := lcoll_check_v_mem_l hZFC hRegη hVη he₀ α c_α
      (hRegη.isCardinal.1.transitive κ hκη α hα) hc_α
    have hPsubV : M.MemberSubset P_α V_η := fun w hw => by
      obtain_dep ⟨q, hqA, hKw⟩ := (hPα w).mp hw
      have hqB := ((hD_α q).mp (hAsub q hqA)).1
      balance [wd_pair_mem_l, hBsubV, hRegη.isLimitOrdinal]
    have hPleq : M.CardinalLessOrEqual I P_α μ_α := by
      have hSurj : M.IsSetSurjectiveOnto I G_p A_α P_α := fun w hw => by
        obtain_dep ⟨q, hqA, hKw⟩ := (hPα w).mp hw
        exact ⟨q, hqA, (hGpSpec q w).mpr ⟨hqA, hKw⟩⟩
      obtain_dep ⟨gA, hgA⟩ := hAleq
      balance [ZF.exists_compositionInjection] via [ZFC.surjection_bound_l I hZFC hGpFun hSurj]
    have hPV := lcoll_small_sub_v_eta_l hZFC hω hωη hRegη hVη hPsubV
      (lcoll_card_lt_of_le_mem_l hZFC hRegη hμαη hPleq)
    exact ⟨P_α, hPV, (hPiece α P_α).mpr ⟨c_α, A_α, hc_α, fun q hq => (hD_α q).mp (hAsub q hq),
      hAanti, fun q hqB hne hm => hAmax q ((hD_α q).mpr ⟨hqB, hne, hm⟩) hqB hne, hPα⟩⟩)
  letₛ τ := ⟪⋃ (ranₛ(F_s) as C_fam)⟫
  have hτNice : Lcoll_nice_sub_d M e₀ κ B_η τ := fun w hw => by
    obtain_dep ⟨P, hPC, hwP⟩ := (hτ w).mp hw
    obtain ⟨α, hαP⟩ := (hC_fam P).mp hPC
    obtain_dep ⟨c_α, A_α, hc_α, hAsub, _, _, hPspec⟩ := (hPiece α P).mp (hFsSpec α P hαP)
    obtain_dep ⟨q, hqA, hKw⟩ := (hPspec w).mp hwP
    obtain_dep ⟨hqB, hne, _⟩ := hAsub q hqA
    exact_pack ⟨α, c_α, q, hFs.input_mem_of_pairMember hαP, hc_α, hqB, hne, hKw⟩
  have hτSubV : M.MemberSubset τ V_η := fun w hw => by
    obtain_dep ⟨α, s, q, hακ, hs, hqB, _, hKw⟩ := hτNice w hw
    balance [wd_pair_mem_l, lcoll_check_v_mem_l, hRegη.isCardinal.1.transitive, hBsubV,
      hRegη.isLimitOrdinal]
  have hCleqκ : M.CardinalLessOrEqual I C_fam κ := by
    have hFsSurj : M.IsSetSurjectiveOnto I F_s κ C_fam := fun P hP => by
      obtain ⟨α, hαP⟩ := (hC_fam P).mp hP
      exact ⟨α, hFs.input_mem_of_pairMember hαP, hαP⟩
    have hFsSub : M.IsSetFunctionFromTo I F_s κ C_fam :=
      ⟨hFs.1, hFs.2.1, fun α hα => let ⟨P, _, hαP⟩ := hFs.2.2 α hα
        ⟨P, (hC_fam P).mpr ⟨α, hαP⟩, hαP⟩⟩
    balance [ZFC.surjection_bound_l]
  obtain_dep ⟨ν, hνη, hτleq⟩ := ZFC.small_union_l I hZFC hω hRegη hωη hκη hCleqκ hτ (fun P hPC => by
    obtain ⟨α, hαP⟩ := (hC_fam P).mp hPC
    have hPV := hFs.output_mem_of_pairMember hαP
    have hPη : M.CardinalLess I P η := by
      have hH := ZFC.inaccessible_hereditary_l I hZFC hω hωη hRegη hStrη hVη
      obtain_dep ⟨T, μ, hT, hμη, hTleq⟩ := (hH P).mp hPV
      obtain_dep ⟨fT, hfT⟩ := hTleq
      letₛ incT := ⟪P ↪ T⟫ using I via (hT.1 P hT.2.1)
      obtainₛ fP, hfP := ⟪fT ∘ incT⟫ via hincT, hfT
      exact lcoll_card_lt_of_le_mem_l hZFC hRegη hμη ⟨fP, hfP⟩
    balance [ZF.ordinal_small_bound_l, hRegη.isCardinal.1, hZF])
  have hτV := lcoll_small_sub_v_eta_l hZFC hω hωη hRegη hVη hτSubV
    (lcoll_card_lt_of_le_mem_l hZFC hRegη hνη hτleq)
  have hExt := extension_ext_l O Z hG
  have hτName := lcoll_nice_sub_name_l Z he₀B hτNice
  obtain ⟨S_τ, hSτVal⟩ := name_value_l (R := R_η) (z := B_η) (U := G) hτName
  obtain ⟨hSτSub, hSτPt⟩ := lcoll_nice_sub_val_l O Z hG e_η hi he hv hτNice hSτVal
  have hEqVal : S_τ = S' := by
    apply hExt.eq_of_same_members
    intro x
    constructor
    · intro hx
      obtain ⟨α, hακ, rfl⟩ := (he κ x).mp (hSτSub x hx)
      obtain_dep ⟨s, q, hs, ⟨w, hKw, hwτ⟩, hqG⟩ := (hSτPt α hακ).mp hx
      obtain_dep ⟨P, hPC, hwP⟩ := (hτ w).mp hwτ
      obtain ⟨α', hα'P⟩ := (hC_fam P).mp hPC
      obtain_dep ⟨c_α', A_α', hc_α', hAsub, _, _, hPspec⟩ := (hPiece α' P).mp (hFsSpec α' P hα'P)
      obtain_dep ⟨q', hq'A, hKw'⟩ := (hPspec w).mp hwP
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hKw hKw'
      have hq'm := (hAsub q hq'A).2.2
      have hαEq : α' = α := by balance [hi, qval_unique_l, hv]
      exact hαEq ▸ (qval_mem_forcing_l O Z hG (hv α' s hc_α') hσ₀Val).mp ⟨q, hqG, hq'm⟩
    · intro hx
      obtain ⟨α, hακ, rfl⟩ := (he κ x).mp (hS' x hx)
      obtain_dep ⟨P, _, hαP⟩ := hFs.2.2 α hακ
      obtain_dep ⟨c_α, A_α, hc_α, hAsub, _, hAmax, hPspec⟩ := (hPiece α P).mp (hFsSpec α P hαP)
      obtain_dep ⟨r, hrG, hrm⟩ := (qval_mem_forcing_l O Z hG (hv α c_α hc_α) hσ₀Val).mpr hx
      letₛ D_meet := ⟪u ∈ B_η | ∃ a ∈ A_α, Below_d(B_η, R_η, B_η, u, a)⟫
      have hDense : Dense_d M B_η R_η B_η (fun u => M.mem u D_meet) r := by
        intro u hu
        have huForce : Mem_force_d M B_η R_η B_η u c_α σ₀ :=
          (regular_mem_l O c_α σ₀).1 r u (hG.proper r hrG).1 hu hrm
        obtain_dep ⟨a, haA, u', hu'u, hu'a⟩ := hAmax u hu.1 hu.2.1 huForce
        exact ⟨u', hu'u, (hD_meet u').mpr ⟨hu'u.1, ⟨a, haA, ⟨hu'u.1, hu'u.2.1, hu'a⟩⟩⟩⟩
      obtain_dep ⟨u, huG, huD⟩ := hG.meets r hrG D_meet hDense
      obtain_dep ⟨a, haA, hua⟩ := ((hD_meet u).mp huD).2
      have haG : G a := hG.upward u a huG (hAsub a haA).1 hua.2.2
      exact (hSτPt α hακ).mpr ⟨c_α, a, hc_α, by
        obtain_dep ⟨w, hKw⟩ := I.total c_α a
        exact ⟨w, hKw, (hτ w).mpr ⟨P, (hC_fam P).mpr ⟨α, hαP⟩, (hPspec w).mpr ⟨a, haA, hKw⟩⟩⟩,
        haG⟩
  exact ⟨τ, hτNice, hτV, hEqVal ▸ hSτVal⟩

end ExtPullback


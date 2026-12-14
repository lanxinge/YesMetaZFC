import YesMetaZFC.SetTheory.Pmax.Prep.MAIterand
import YesMetaZFC.SetTheory.Pmax.Prep.DenseSuborder
import YesMetaZFC.Model.Forcing.Iteration.FiniteSupport.RecursionCCC
import YesMetaZFC.Model.Forcing.Iteration.FiniteSupport.DirectUnion
import YesMetaZFC.Model.Forcing.Iteration.Stage.SystemSuccessor
import YesMetaZFC.Model.Forcing.Iteration.Limit.Basic
import YesMetaZFC.Model.Forcing.Check.Order
import YesMetaZFC.Model.Forcing.Check.SupportBound
import YesMetaZFC.SetTheory.Card.PowerFunction
import YesMetaZFC.SetTheory.Card.CountableUnion
import YesMetaZFC.SetTheory.Card.CantorBernstein
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.DependentChoice
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # `P-MA` 预备强迫的记账调度、迭代规则与决定条件稠密性

在满足 `2^κ = η` 且 `κ, η` 为无限基数的地模型内，完成长度 `η` 的 `MA` 有限支撑迭代的装配：
1. 定义任务空间 `TaskSpace = (K_sq → 𝒫^{≤ω}(B_dec))`，经 `𝒫^{≤ω}(B_dec)` 的值域满射与
   `equinumerous_nestedFunctionSpace`、`power_function_bound_l` 证明 `|TaskSpace| ≤ η`，
   并在无限基数 `η` 上构造无界多次命中每个任务的调度函数 `Φ : η → TaskSpace`（`ma_cofinal_schedule_l`）；
2. 将 `Ma_step_rel_d` 与 `Row_next_d` 打包为一阶迭代规则 `ma_iter_rule_s`（含阶段越界回退到平凡序），
   验证 `Row_rule_d` 与 `Row_ccc_rule_d`；
3. 运行 `row_iteration_ccc_exists_l` 至 `succ(η)` 提取终阶段 `(D_η, V_η)`，并用最小反例超限论证
   证明决定条件子序 `D_dec = D_η ∩ B_dec` 在 `(D_η, V_η)` 中稠密、满足 ω-c.c. 且基数等于 `η`。
-/

namespace YesMetaZFC.SetTheory.Pmax.Prep
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
universe u

section TaskBookkeeping

variable {M : Structure.{u}}

/-- 任务空间元素：`τ : K_sq → 𝒫^{≤ω}(B_dec)`。 -/
noncomputable def Ma_task_d {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (ω K_sq B_dec τ : M.Domain) : Prop :=
  M.IsSetFunction I τ ∧
  (∀ u, M.mem u K_sq ↔ ∃ S, M.PairMember I u S τ) ∧
  ∀ u S, M.PairMember I u S τ → M.MemberSubset S B_dec ∧ M.CardinalLessOrEqual I S ω

/-- 任务空间总集。 -/
noncomputable def Ma_task_space_d {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (ω K_sq B_dec T_sp : M.Domain) : Prop :=
  ∀ τ, M.mem τ T_sp ↔ Ma_task_d I ω K_sq B_dec τ

/-- 地模型内局部工具：`η` 为无限基数时，其成员的后继仍在 `η` 中。 -/
theoremₛ infinite_cardinal_succ_mem_l (hZF : M.Models ZF) {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {ω η γ s : M.Domain} (hω : M.IsOmega ω) (hη : M.IsInfiniteCardinal I ω η)
    (hγ : M.mem γ η) (hs : M.SuccessorOf s γ) : M.mem s η := by
  let hKP := ZF.modelsKP hZF
  have hηLim := ZF.infiniteCardinal_isLimitOrdinal hZF I hω (ZF.omega_cardinal_l I hZF hω) hη
  obtain_dep ⟨larger, hLarger_η, hγ_larger⟩ := hηLim.2.2 γ hγ
  have hγ_ord := hη.1.1.mem hγ
  have hs_ord := KP.successor_isOrdinal hKP hγ_ord hs
  have hL_ord := hη.1.1.mem hLarger_η
  rcases Structure.IsOrdinal.trichotomy hZF.1 hs_ord hL_ord
      (KP.difference_exists_d hKP) (KP.intersection_exists_d hKP s larger) with hEq | hsL | hLs
  · exact (hZF.1.eq_of_same_members s larger hEq) ▸ hLarger_η
  · balance [hη.1.1.transitive]
  · rcases (hs larger).mp hLs with hLγ | hSame
    · exact False.elim (KP.mem_irrefl_d hKP larger (hL_ord.transitive γ hγ_larger larger hLγ))
    · have heq := hZF.1.eq_of_same_members larger γ hSame
      subst larger
      exact False.elim (KP.mem_irrefl_d hKP γ hγ_larger)

/-- 序数后继的前驱在外延性下唯一。 -/
theoremₛ successor_predecessor_unique_l {hE : Extensional M} {δ α β : M.Domain}
    (hδα : M.IsOrdinal δ) (h1 : M.SuccessorOf δ α) (h2 : M.SuccessorOf δ β) : α = β := by
  have hα := h1.predecessor_mem
  have hβ := h2.predecessor_mem
  rcases (h1 β).mp hβ with hβα | hEq
  · rcases (h2 α).mp hα with hαβ | hEq'
    · exact False.elim (hδα.wellOrder.linear.irrefl α hα
        (hδα.wellOrder.linear.trans α hα β hβ α hα hαβ hβα))
    · exact hE.eq_of_same_members α β hEq'
  · exact hE.eq_of_same_members α β (fun z => (hEq z).symm)

theoremₛ ma_task_space_exists_l (hZF) .. (I)
    (ω K_sq B_dec : M.Domain) : ∃ T_sp, Ma_task_space_d I ω K_sq B_dec T_sp := by
  obtainₛ P_ω, specP := ⟪S ∈ 𝒫(B_dec) | Formula.satisfies_cardinalLessOrEqual_iff(S, ω)⟫ using I
  obtainₛ Prod, hProd := ⟪K_sq × P_ω⟫ using I
  obtainₛ PowProd, hPowProd := ⟪𝒫(Prod)⟫
  obtainₛ T_sp, hT_sp := ⟪τ ∈ PowProd | τ :[_] K_sq ⟶ P_ω⟫ using I
  refine ⟨T_sp, fun τ => (hT_sp τ).trans ?_⟩
  constructor
  · rintro ⟨_, hFn, hDom, hTgt⟩
    refine ⟨hFn, hDom, fun u S huS => ?_⟩
    obtain_dep ⟨S', hS', huS'⟩ := hTgt u ((hDom u).mpr ⟨S, huS⟩)
    exact (hFn.2 u S S' huS huS') ▸ (specP S').mp hS'
  · rintro ⟨hFn, hDom, hBd⟩
    refine ⟨(hPowProd τ).mpr fun v hv => ?_, hFn, hDom, fun u hu => ?_⟩
    · obtain_dep ⟨u, S, hvu⟩ := hFn.1 v hv
      have huS : M.PairMember I u S τ := ⟨v, hvu, hv⟩
      exact (hProd v).mpr ⟨u, (hDom u).mpr ⟨S, huS⟩, S, (specP S).mpr (hBd u S huS), hvu⟩
    · obtain_dep ⟨S, huS⟩ := (hDom u).mp hu
      exact ⟨S, (specP S).mpr (hBd u S huS), huS⟩

theoremₛ ma_task_space_inhabited_l (hZF) .. (I)
    {ω K_sq B_dec T_sp} (hω) (hT : Ma_task_space_d I ω K_sq B_dec T_sp) :
    ∃ τ₀, M.mem τ₀ T_sp := by
  let hKP := ZF.modelsKP hZF
  obtainₛ e₀, he₀ := ⟪∅[M]⟫
  obtainₛ P_e, hP_e := ⟪{e₀}⟫
  obtainₛ τ₀, hFn, hSpec := ⟪u ∈ K_sq ↦ y ∈ P_e | y = e₀⟫ using I
  refine ⟨τ₀, (hT τ₀).mpr ⟨hFn.1, hFn.2.1, fun u S huS => ?_⟩⟩
  have hSe : S = e₀ := ((hSpec u S).mp huS).2
  subst hSe
  exact ⟨fun x hx => False.elim (he₀ x hx), by balance [ZF.finite_countable_l, ZF.finite_empty_l]⟩

/-- 当 `2^κ = η` 且 `|K_sq| ≤ κ`、`B_dec ≤ η` 时，任务空间 `TaskSpace` 的基数不超过 `η`。 -/
theoremₛ ma_task_space_card_l (hZFC : M.Models ZFC) .. (I)
    {ω κ η K_sq B_dec P_κ T_sp}
    (hω) (hκ : M.IsInfiniteCardinal I ω κ) (hη)
    (hK : M.CardinalLessOrEqual I K_sq κ) (hB : M.CardinalLessOrEqual I B_dec η)
    (hP_κ : M.IsPowerSetOf P_κ κ) (hP_eq : M.Equinumerous I P_κ η)
    (hT) :
    M.CardinalLessOrEqual I T_sp η := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  obtainₛ B_plus, hB_plus := ⟪B_dec ∪ {B_dec}⟫
  have hB_plus_η : M.CardinalLessOrEqual I B_plus η := by balance [ZF.infinite_insert_l]
  obtain_dep ⟨f_bp, hf_bp⟩ := hB_plus_η
  obtain_dep ⟨g_P, hg_P⟩ := hP_eq.symm hZF I
  have hB_plus_Pκ : M.CardinalLessOrEqual I B_plus P_κ :=
    ZF.exists_compositionInjection hZF I hf_bp hg_P.1
  obtainₛ P_ω, specP := ⟪S ∈ 𝒫(B_dec) | Formula.satisfies_cardinalLessOrEqual_iff(S, ω)⟫ using I
  have hT_space : M.IsFunctionSpace I T_sp K_sq P_ω := by
    intro τ
    refine (hT τ).trans ⟨fun ⟨hFn, hDom, hBd⟩ => ⟨hFn, hDom, fun u hu => by
      obtain_dep ⟨S, huS⟩ := (hDom u).mp hu
      exact ⟨S, (specP S).mpr (hBd u S huS), huS⟩⟩, fun hFn => ⟨hFn.1, hFn.2.1, fun u S huS => by
      have hu := (hFn.2.1 u).mpr ⟨S, huS⟩
      obtain_dep ⟨S', hS', huS'⟩ := hFn.2.2 u hu
      exact (hFn.1.2 u S S' huS huS') ▸ (specP S').mp hS'⟩⟩
  obtainₛ F_ω, hF_ω := ⟪ω ⟶ B_plus⟫ using I
  -- 将每个 `g : ω → B_plus` 映到其落在 `B_dec` 中的值域，再由 `ZFC.surjection_bound_l` 反转得单射 `P_ω ↪ F_ω`
  have hω_ord := hω.isOrdinal hKP
  obtainₛ Rng, hRngFn, hRngSpec := ⟪g ∈ F_ω ↦ S ∈ P_ω | ∀ x, x ∈ S ↔ x ∈ B_dec ∧ ∃ n ∈ ω, ⟨n, x⟩[_] ∈ g⟫ using I
  case total =>
    intro g _
    let ψS : UnarySchema 2 := {
      code := closedₛ .existsE (.conj (.mem .newest (.bound 2)) (Formula.orderedPairMem 𝒞 .newest (.bound 1) (.bound 3))) }
    obtain_dep ⟨S, hS'⟩ := ZF.separation_exists_d hZF ψS ((⟨fun _ => g, fun _ => g⟩ : Env M 1).push ω) B_dec
    have specS x : M.mem x S ↔ M.mem x B_dec ∧ ∃ n, M.mem n ω ∧ M.PairMember I n x g := by
      refine (hS' x).trans (and_congr_right fun _ => ?_)
      simp only [schema_read, ψS, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_mem_iff, Formula.satisfies_orderedPairMem_iff I,
        Definitional.Term.eval_newest, Term.eval_bound]
      rfl
    exact ⟨S, specS⟩
  case unique =>
    exact fun _ _ S₁ S₂ h1 h2 => hZF.1.eq_of_same_members S₁ S₂ fun x =>
      (h1 x).trans (h2 x).symm
  case bound =>
    intro g S hg hSpec
    have hgFn := (hF_ω g).mp hg
    have specS := hSpec
    refine (specP S).mpr ⟨fun x hx => ((specS x).mp hx).1, ?_⟩
    obtainₛ H, fn, edge := ⟪x ∈ S ↦ n ∈ ω | n ∈ ω ∧ ⟨n, x⟩[_] ∈ g ∧ ∀ m ∈ n, ¬ ⟨m, x⟩[_] ∈ g⟫ using I
    case total =>
      intro x hx
      let ψN : UnarySchema 2 := { code := closedₛ Formula.orderedPairMem 𝒞 .newest (.bound 1) (.bound 2) }
      obtain_dep ⟨N_x, hN_x⟩ := ZF.separation_exists_d hZF ψN ((⟨fun _ => g, fun _ => g⟩ : Env M 1).push x) ω
      have specN n : M.mem n N_x ↔ M.mem n ω ∧ M.PairMember I n x g := by
        refine (hN_x n).trans (and_congr_right fun _ => ?_)
        simp only [schema_read, ψN, Formula.satisfies_orderedPairMem_iff I]; rfl
      obtain_dep ⟨n₀, hn₀, hn₀_x⟩ := ((specS x).mp hx).2
      obtain_dep ⟨n, hn, hmin⟩ := hω_ord.wellOrder.least N_x (fun k hk => ((specN k).mp hk).1)
        ⟨n₀, (specN n₀).mpr ⟨hn₀, hn₀_x⟩⟩
      obtain ⟨hnω, hnx⟩ := (specN n).mp hn
      refine ⟨n, ⟨hnω, hnx, fun m hmn hmx => ?_⟩⟩
      rcases hmin m ((specN m).mpr ⟨hω_ord.transitive n hnω m hmn, hmx⟩) with heq | hnm
      · have heq := hZF.1.eq_of_same_members n m heq
        exact KP.mem_irrefl_d hKP m (heq ▸ hmn)
      · exact hω_ord.wellOrder.linear.irrefl n hnω
          (hω_ord.wellOrder.linear.trans n hnω m (hω_ord.transitive n hnω m hmn) n hnω hnm hmn)
    case unique =>
      intro x _ n₁ n₂ h1 h2
      obtain_dep ⟨hn₁, hn₁x, hm1⟩ := h1
      obtain_dep ⟨hn₂, hn₂x, hm2⟩ := h2
      rcases hω_ord.wellOrder.linear.compare n₁ hn₁ n₂ hn₂ with hEq | h12 | h21
      · exact hZF.1.eq_of_same_members n₁ n₂ hEq
      · exact False.elim (hm2 n₁ h12 hn₁x)
      · exact False.elim (hm1 n₂ h21 hn₂x)
    have hH : M.IsSetInjectionFromTo I H S ω := by
      refine ⟨fn, ?_⟩
      intro x y n e₁ e₂
      obtain ⟨_, hx⟩ := (edge x n).mp e₁
      obtain ⟨_, hy⟩ := (edge y n).mp e₂
      exact hgFn.1.2 n x y hx.2.1 hy.2.1
    exact ⟨H, hH⟩
  have hRng_surj : M.IsSetSurjectiveOnto I Rng F_ω P_ω := by
    intro S hS
    obtain_dep ⟨hS_sub, hS_le⟩ := (specP S).mp hS
    by_cases hSne : ∃ b₀, M.mem b₀ S
    · obtain ⟨b₀, hb₀⟩ := hSne
      obtain_dep ⟨f_S, hf_S⟩ := hS_le
      obtainₛ g, hgFn, hgSpec := ⟪n ∈ ω ↦ y ∈ B_plus |
        (∃ x ∈ S, ⟨x, n⟩[_] ∈ f_S ∧ y = x) ∨ ((¬ ∃ x ∈ S, ⟨x, n⟩[_] ∈ f_S) ∧ y = b₀)⟫ using I
      case total =>
        intro n _
        by_cases hx : ∃ x, M.mem x S ∧ M.PairMember I x n f_S
        · obtain_dep ⟨x, hxS, hxn⟩ := hx
          exact ⟨x, (Or.inl ⟨x, hxS, hxn, rfl⟩)⟩
        · exact ⟨b₀, (Or.inr ⟨hx, rfl⟩)⟩
      case unique =>
        intro n _ y₁ y₂ h1 h2
        rcases h1 with ⟨x₁, hx₁S, hx₁, hy₁⟩ | ⟨hn₁, hy₁⟩ <;>
          rcases h2 with ⟨x₂, hx₂S, hx₂, hy₂⟩ | ⟨hn₂, hy₂⟩
        · exact hy₁.trans ((hf_S.2 x₁ x₂ n hx₁ hx₂).trans hy₂.symm)
        · exact False.elim (hn₂ ⟨x₁, hx₁S, hx₁⟩)
        · exact False.elim (hn₁ ⟨x₂, hx₂S, hx₂⟩)
        · exact hy₁.trans hy₂.symm
      case bound =>
        intro _ y _ hy
        rcases hy with ⟨x, hxS, _, hxy⟩ | ⟨_, hyb⟩
        · exact hxy ▸ (hB_plus x).mpr (Or.inl (hS_sub x hxS))
        · exact hyb ▸ (hB_plus b₀).mpr (Or.inl (hS_sub b₀ hb₀))
      have hgMem := (hF_ω g).mpr hgFn
      refine ⟨g, hgMem, (hRngSpec g S).mpr ⟨hgMem, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩⟩
      · obtain_dep ⟨n, hnω, hxn⟩ := hf_S.1.2.2 x hx
        exact ⟨hS_sub x hx, n, hnω, (hgSpec n x).mpr ⟨(hf_S.1.output_mem_of_pairMember hxn),
          (Or.inl ⟨x, hx, hxn, rfl⟩)⟩⟩
      · obtain_dep ⟨_, n, _, hnx⟩ := hx
        rcases ((hgSpec n x).mp hnx).2 with ⟨x', hx'S, _, rfl⟩ | ⟨_, rfl⟩
        · exact hx'S
        · exact hb₀
    · let ρE : Env M 1 := ⟨fun _ => B_dec, fun _ => B_dec⟩
      obtainₛ g, hgFn, hgSpec := ⟪n ∈ ω ↦ y ∈ B_plus | y = B_dec⟫ using I
      case bound => exact fun _ y _ hy => (hB_plus y).mpr (Or.inr hy)
      have hgMem := (hF_ω g).mpr hgFn
      refine ⟨g, hgMem, (hRngSpec g S).mpr ⟨hgMem, fun x => ⟨fun hx => False.elim (hSne ⟨x, hx⟩), ?_⟩⟩⟩
      rintro ⟨hxB, n, _, hnx⟩
      have hxEq : x = B_dec := ((hgSpec n x).mp hnx).2
      exact False.elim (KP.mem_irrefl_d hKP B_dec (hxEq ▸ hxB))
  have hPω_le_Fω : M.CardinalLessOrEqual I P_ω F_ω := by balance [ZFC.surjection_bound_l]
  obtainₛ F_κ, hF_κ := ⟪ω ⟶ P_κ⟫ using I
  obtainₛ id_ω, hid_ω := ⟪idₛ(ω)⟫ using I
  obtain_dep ⟨j_P, hj_P⟩ := hB_plus_Pκ
  obtain ⟨t₁, ht₁⟩ := ZF.exists_functionSpaceTransportInjection hZF I hF_ω hF_κ hid_ω hj_P
  obtain_dep ⟨f_0, hf_0⟩ := hPω_le_Fω
  have hPω_le_Fκ := ZF.exists_compositionInjection hZF I hf_0 ht₁
  obtainₛ Sp₁, hSp₁ := ⟪K_sq ⟶ F_κ⟫ using I
  obtainₛ id_K, hid_K := ⟪idₛ(K_sq)⟫ using I
  obtain_dep ⟨j_1, hj_1⟩ := hPω_le_Fκ
  obtain ⟨t₂, ht₂⟩ := ZF.exists_functionSpaceTransportInjection hZF I hT_space hSp₁ hid_K hj_1
  obtainₛ Prod_ωK, hProd_ωK := ⟪ω × K_sq⟫ using I
  obtainₛ Sp₂, hSp₂ := ⟪Prod_ωK ⟶ P_κ⟫ using I
  have hSp_eq := ZF.equinumerous_nestedFunctionSpace hZF I hF_κ hSp₁ hProd_ωK hSp₂
  obtain_dep ⟨f_sp, hf_sp⟩ := hSp_eq
  have hProd_le : M.CardinalLessOrEqual I Prod_ωK κ := by balance [ZF.infinite_product_l, hκ.2]
  have hSp₂_le : M.CardinalLessOrEqual I Sp₂ P_κ := by balance [ZF.power_function_bound_l]
  obtain ⟨f_pκ, hf_pκ⟩ := hSp₂_le
  obtain ⟨f_η, hf_η⟩ := hP_eq
  obtainₛ g₁, hg₁ := ⟪f_sp ∘ t₂⟫ via ht₂, hf_sp.1
  obtainₛ g₂, hg₂ := ⟪f_pκ ∘ g₁⟫ via hg₁, hf_pκ
  balance [ZF.exists_compositionInjection, hf_η.1]

/-- 无界调度：将非空 `T_sp ≤ η` 编成 `Φ : η → T_sp`，使得每个任务在任意高坐标之后再次出现，且每个纤维具有单射 `η ↪ η`。 -/
theoremₛ ma_cofinal_schedule_l (hZF) .. (I)
    {ω η T_sp} (hω hη)
    (hTne : ∃ τ₀, M.mem τ₀ T_sp) (hCard : M.CardinalLessOrEqual I T_sp η) :
    ∃ Φ, M.IsSetFunctionFromTo I Φ η T_sp ∧
      (∀ τ γ, M.mem τ T_sp → M.mem γ η → ∃ α, M.mem α η ∧ M.mem γ α ∧ M.PairMember I α τ Φ) ∧
      ∀ τ, M.mem τ T_sp → ∃ F_τ, M.IsSetInjectionFromTo I F_τ η η ∧
        ∀ δ α, M.PairMember I δ α F_τ → M.PairMember I α τ Φ := by
  let hKP := ZF.modelsKP hZF
  obtain ⟨τ₀, hτ₀⟩ := hTne
  obtain_dep ⟨F_inj, hF_inj⟩ := hCard
  -- 1. 构造满射 `R_surj : η → T_sp`
  obtainₛ R_surj, hR_fn, hR_spec := ⟪ξ ∈ η ↦ τ ∈ T_sp |
    (τ ∈ T_sp ∧ ⟨τ, ξ⟩[_] ∈ F_inj) ∨ ((¬ ∃ τ' ∈ T_sp, ⟨τ', ξ⟩[_] ∈ F_inj) ∧ τ = τ₀)⟫ using I
  case total =>
    intro ξ _
    by_cases hex : ∃ τ', M.mem τ' T_sp ∧ M.PairMember I τ' ξ F_inj
    · obtain_dep ⟨τ', hτ', hξ⟩ := hex
      exact ⟨τ', (Or.inl ⟨hτ', hξ⟩)⟩
    · exact ⟨τ₀, (Or.inr ⟨hex, rfl⟩)⟩
  case unique =>
    intro ξ _ τ₁ τ₂ h1 h2
    rcases h1 with ⟨hT₁, h₁⟩ | ⟨hn₁, rfl⟩ <;>
      rcases h2 with ⟨hT₂, h₂⟩ | ⟨hn₂, rfl⟩
    · balance [hF_inj.2]
    · exact False.elim (hn₂ ⟨τ₁, hT₁, h₁⟩)
    · exact False.elim (hn₁ ⟨τ₂, hT₂, h₂⟩)
    · rfl
  case bound =>
    intro _ τ _ h
    rcases h with ⟨hT, _⟩ | ⟨_, rfl⟩
    · exact hT
    · exact hτ₀
  have hR_onto τ (hτ : M.mem τ T_sp) : ∃ ξ, M.mem ξ η ∧ M.PairMember I ξ τ R_surj := by
    obtain_dep ⟨ξ, hξη, hτξ⟩ := hF_inj.1.2.2 τ hτ
    exact ⟨ξ, hξη, (hR_spec ξ τ).mpr ⟨hξη, (Or.inl ⟨hτ, hτξ⟩)⟩⟩
  -- 2. 由无限基数自乘定律 `η × η ≈ η` 构造双射 `H : η ≃ η × η`
  obtain_dep ⟨A, B, P, ⟨_, gA, hgA⟩, ⟨_, gB, hgB⟩, hProd_AB, _, hPEq⟩ :=
    ZF.infiniteCardinal_selfMultiplication hZF I hω (ZF.omega_cardinal_l I hZF hω) hη
  obtainₛ Sq, hSq := ⟪η × η⟫ using I
  have hSq_eq : M.Equinumerous I η Sq :=
    (ZF.equinumerous_cartesianProduct hZF I hSq hProd_AB hgA hgB |>.trans hZF I (hPEq.symm hZF I)).symm hZF I
  obtain_dep ⟨H, hH⟩ := hSq_eq
  -- 3. 合成 `Φ(α) = R_surj (fst (H α))`
  let ρΦ : Env M 2 := (⟨fun _ => H, fun _ => H⟩ : Env M 1).push R_surj
  let φΦ : BinarySchema 2 := {
    code := closedₛ .existsE (.existsE (.existsE
      (.conj (Formula.orderedPairMem 𝒞 (.bound 4) (.bound 2) (.bound 6))
        (.conj (𝒞.code (.bound 2) (.bound 1) .newest)
          (Formula.orderedPairMem 𝒞 (.bound 1) (.bound 3) (.bound 5)))))) }
  have hΦ_denote α τ : φΦ.denote ρΦ α τ ↔
      ∃ p β δ, M.PairMember I α p H ∧ I.Codes p β δ ∧ M.PairMember I β τ R_surj := by
    simp only [schema_eval, φΦ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_orderedPairMem_iff I, I.satisfies_code_iff,
      Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  obtainₛ Φ, hΦ_fn, hΦ_spec := ⟪α ∈ η ↦ τ ∈ T_sp | hΦ_denote(α, τ)⟫ using I
  case total =>
    intro α hα
    obtain_dep ⟨p, hpSq, hαp⟩ := hH.1.1.2.2 α hα
    obtain_dep ⟨β, hβη, δ, _, hpβδ⟩ := (hSq p).mp hpSq
    obtain_dep ⟨τ, _, hβτ⟩ := hR_fn.2.2 β hβη
    exact ⟨τ, ⟨p, β, δ, hαp, hpβδ, hβτ⟩⟩
  case unique =>
    intro α _ τ₁ τ₂ h1 h2
    obtain_dep ⟨p₁, β₁, δ₁, hp₁, hc₁, hτ₁⟩ := h1
    obtain_dep ⟨p₂, β₂, δ₂, hp₂, hc₂, hτ₂⟩ := h2
    have hp : p₁ = p₂ := by balance [hH.1.1.1.2]
    subst p₂
    have hβ : β₁ = β₂ := (I.injective hc₁ hc₂).1
    subst β₂
    balance [hR_fn.1.2]
  case bound =>
    intro _ τ _ h
    obtain_dep ⟨_, _, _, _, _, hβτ⟩ := h
    exact hR_fn.output_mem_of_pairMember hβτ
  have hFib τ (hτ : M.mem τ T_sp) :
      ∃ F_τ, M.IsSetInjectionFromTo I F_τ η η ∧ ∀ δ α, M.PairMember I δ α F_τ → M.PairMember I α τ Φ := by
    obtain_dep ⟨β, hβη, hβτ⟩ := hR_onto τ hτ
    let ρF : Env M 2 := (⟨fun _ => H, fun _ => H⟩ : Env M 1).push β
    let φF : BinarySchema 2 := {
      code := closedₛ .existsE (.conj (𝒞.code .newest (.bound 3) (.bound 2))
        (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 4))) }
    have hF_denote δ α : φF.denote ρF δ α ↔ ∃ p, I.Codes p β δ ∧ M.PairMember I α p H := by
      simp only [schema_eval, φF, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        I.satisfies_code_iff, Formula.satisfies_orderedPairMem_iff I,
        Definitional.Term.eval_newest, Term.eval_bound]
      rfl
    obtainₛ F_τ, hFτ_fn, hFτ_spec := ⟪δ ∈ η ↦ α ∈ η | hF_denote(δ, α)⟫ using I
    case total =>
      intro δ _
      obtain_dep ⟨p, hp⟩ := I.total β δ
      obtain_dep ⟨α, _, hαp⟩ := hH.2 p ((hSq p).mpr ⟨β, hβη, δ, ‹M.mem δ η›, hp⟩)
      exact ⟨α, ⟨p, hp, hαp⟩⟩
    case unique =>
      intro _ _ α₁ α₂ h1 h2
      obtain_dep ⟨p₁, hc₁, hα₁⟩ := h1
      obtain_dep ⟨p₂, hc₂, hα₂⟩ := h2
      have hp := I.unique hc₁ hc₂
      subst p₂
      balance [hH.1.2]
    case bound =>
      intro _ α _ h
      obtain_dep ⟨_, _, hαp⟩ := h
      exact hH.1.1.input_mem_of_pairMember hαp
    have hFτ_inj : M.IsSetInjectionFromTo I F_τ η η := by
      refine ⟨hFτ_fn, fun δ₁ δ₂ α h1 h2 => ?_⟩
      obtain_dep ⟨_, h1'⟩ := (hFτ_spec δ₁ α).mp h1
      obtain_dep ⟨_, h2'⟩ := (hFτ_spec δ₂ α).mp h2
      obtain_dep ⟨p₁, hc₁, hα₁⟩ := h1'
      obtain_dep ⟨p₂, hc₂, hα₂⟩ := h2'
      have hp : p₁ = p₂ := by balance [hH.1.1.1.2]
      subst p₂
      exact (I.injective hc₁ hc₂).2
    refine ⟨F_τ, hFτ_inj, fun δ α hδα => ?_⟩
    obtain ⟨_, hα⟩ := (hFτ_spec δ α).mp hδα
    obtain_dep ⟨p, hc, hαp⟩ := hα
    have hαη := hH.1.1.input_mem_of_pairMember hαp
    exact (hΦ_spec α τ).mpr ⟨hαη, ⟨p, β, δ, hαp, hc, hβτ⟩⟩
  refine ⟨Φ, hΦ_fn, fun τ γ hτ hγ => ?_, hFib⟩
  obtain_dep ⟨F_τ, hFτ, hFτ_spec⟩ := hFib τ hτ
  obtainₛ s_γ, hs_γ := ⟪succₛ(γ)⟫
  have hs_γ_η : M.mem s_γ η := by balance [infinite_cardinal_succ_mem_l]
  apply Classical.byContradiction
  intro hNo
  have hBad : M.IsSetInjectionFromTo I F_τ η s_γ := by
    refine ⟨⟨hFτ.1.1, hFτ.1.2.1, fun δ hδη => ?_⟩, hFτ.2⟩
    obtain_dep ⟨α, hαη, hδα⟩ := hFτ.1.2.2 δ hδη
    have hατ := hFτ_spec δ α hδα
    have hNot : ¬ M.mem γ α := fun hγα => hNo ⟨α, hαη, hγα, hατ⟩
    have hα_sγ : M.mem α s_γ := by
      rcases Structure.IsOrdinal.trichotomy hZF.1 (hη.1.1.mem hαη) (hη.1.1.mem hγ)
          (KP.difference_exists_d hKP) (KP.intersection_exists_d hKP α γ) with hSame | hαγ | hγα
      · exact (hs_γ α).mpr (Or.inr hSame)
      · exact (hs_γ α).mpr (Or.inl hαγ)
      · exact False.elim (hNot hγα)
    exact ⟨α, hα_sγ, hδα⟩
  exact ZF.cardinal_not_le_member_l I hZF hη.1 hs_γ_η ⟨F_τ, hBad⟩

end TaskBookkeeping

section IterRule

variable {M : Structure.{u}}

section
variable (I : kpair_convention_l.Interpretation M)

/-- 单步 `MA` 迭代规则的语义谓词：在后继 `δ = succ α` 上按 `Φ(α)`（或阶段越界时的 `e`）推进一步 `Row_next_d`。 -/
set_predicate Ma_row_rule_d / ma_row_rule_m (Φ A_κ G_pair T_triv δ F H e D V) in M using I :=
  ⟪∃ α B R τ T, Formula.satisfies_isSuccessor_iff(δ, α) ∧ entry_sat_l(α, B, F) ∧ entry_sat_l(α, R, H) ∧
    (entry_sat_l(α, τ, Φ) ∨ ((¬ ∃ τ', entry_sat_l(α, τ', Φ)) ∧ Formula.satisfies_extensionalEq_iff_eq(τ, e))) ∧
    ma_step_rel_sat_l(B, R, e, A_κ, G_pair, T_triv, τ, T) ∧ row_next_sat_l(α, B, R, e, A_κ, T, e, D, V)⟫

end

private noncomputable abbrev w5 {n : Nat} (t : Term n) : Term (n + 5) :=
  t.weaken.weaken.weaken.weaken.weaken

/-- `ma_iter_rule_s` 的固定环境 `(Φ, A_κ, G_pair, T_triv)`。 -/
noncomputable def ma_iter_rule_env_l (Φ A_κ G_pair T_triv : M.Domain) : Env M 4 :=
  (((⟨fun _ => Φ, fun _ => Φ⟩ : Env M 1).push A_κ).push G_pair).push T_triv

/-- 适配 `Row_rule_d` 与 `Row_ccc_rule_d` 的 `BinarySchema 8` 迭代公式。 -/
noncomputable def ma_iter_rule_s : BinarySchema 8 := {
  code := closedₛ[ma_row_rule_m_freeClosed _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl] ma_row_rule_m (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }

theoremₛ ma_iter_rule_denote_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
    (Φ A_κ G_pair T_triv δ F H e D V : M.Domain) :
    ma_iter_rule_s.denote (row_rule_env_l (ma_iter_rule_env_l Φ A_κ G_pair T_triv) δ F H e) D V ↔
      Ma_row_rule_d I Φ A_κ G_pair T_triv δ F H e D V := by
  simp only [ma_iter_rule_s, schema_eval, ma_row_rule_sat_l I hE]
  rfl

theoremₛ ma_iter_rule_l (hZF : M.Models ZF) {ω κ K_sq P_chk G_pair A_κ T_triv Φ}
    (hω : M.IsOmega ω) (hκ : M.IsInfiniteCardinal (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ω κ)
    (hΦ : M.IsSetFunction (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) Φ)
    {e₀} (he₀ : ∀ x, ¬ M.mem x e₀)
    (hA : Check_d M e₀ κ A_κ)
    (hPair : Check_pair_d M (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) e₀ κ K_sq P_chk G_pair)
    (hTriv : Check_d M e₀ K_sq T_triv) :
    Row_rule_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) false ω
      ma_iter_rule_s (ma_iter_rule_env_l Φ A_κ G_pair T_triv) := by
  let hKP := ZF.modelsKP hZF
  let I_k := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  intro δ F H e hSys hSupp ⟨α, hδα⟩
  have heq : e = e₀ := hZF.1.eq_of_same_members e e₀ (fun x => iff_of_false (hSys.empty x) (he₀ x))
  subst e
  have hαδ : M.mem α δ := hδα.predecessor_mem
  obtain_dep ⟨B, hB⟩ := (hSys.conditions.2.2 α).mp hαδ
  obtain_dep ⟨R, hR⟩ := (hSys.relations.2.2 α).mp hαδ
  have hStage := hSys.stages α B R hB hR
  obtain_dep ⟨e', he', he'ω⟩ := hω.1.1
  have heq' : e₀ = e' := hZF.1.eq_of_same_members e₀ e' (fun x => iff_of_false (he₀ x) (he' x))
  have hωκ := hω.subset_limitOrdinal hKP (ZF.infiniteCardinal_isLimitOrdinal hZF I_k hω (ZF.omega_cardinal_l I_k hZF hω) hκ)
  have he₀κ : M.mem e₀ κ := heq' ▸ hωκ e' he'ω
  have hex_τ : ∃ τ, Entry_d M α τ Φ ∨ ((¬ ∃ τ', Entry_d M α τ' Φ) ∧ τ = e₀) := by
    by_cases hτ : ∃ τ', Entry_d M α τ' Φ
    · obtain ⟨τ', hτ'⟩ := hτ
      exact ⟨τ', Or.inl hτ'⟩
    · exact ⟨e₀, Or.inr ⟨hτ, rfl⟩⟩
  obtain ⟨τ, hτ_spec⟩ := hex_τ
  obtain_dep ⟨T, hStep⟩ := ma_step_rel_exists_l hZF I_k B R e₀ A_κ G_pair T_triv τ
  have hA_name : Name_d M B A_κ := check_name_l M (check_range_l M hZF) hStage.base hA
  have hT_name : Name_d M B T := by balance [ma_step_rel_name_l, hStage.base]
  obtainₛ S_e, hS_e := ⟪{e₀}⟫
  have he_name : Name_d M B e₀ := ⟨S_e, (hS_e e₀).mpr rfl, fun a ha v hv =>
    False.elim (he₀ v ((hS_e a).mp ha ▸ hv))⟩
  have hForces := ma_step_rel_forces_l hStage.order hZF he₀ hStage.base he₀κ hA hPair hTriv hStep
  obtain_dep ⟨μ, D, V, G, F', H', hμδ, hSys', hNext, hReg, hG, hF', hH', hSupp'⟩ :=
    row_system_successor_l hZF hSys hδα hB hR hA_name hT_name he_name hForces.2.1 hForces.2.2.1
  have hDenote : ma_iter_rule_s.denote (row_rule_env_l (ma_iter_rule_env_l Φ A_κ G_pair T_triv) δ F H e₀) D V :=
    (ma_iter_rule_denote_l I_k hZF.1 Φ A_κ G_pair T_triv δ F H e₀ D V).mpr
      ⟨α, B, R, τ, T, hδα, hB, hR, hτ_spec, hStep, hNext⟩
  have hExt : Row_extend_d I_k false ω δ F H e₀ D V := by
    refine ⟨hSys'.stages δ D V ((hF' δ D).mpr (Or.inr ⟨rfl, rfl⟩)) ((hH' δ V).mpr (Or.inr ⟨rfl, rfl⟩)),
      fun i P S hiP hiS => hSys'.links i δ P S D V
        ((hF' i P).mpr (Or.inl hiP)) ((hH' i S).mpr (Or.inl hiS))
        ((hF' δ D).mpr (Or.inr ⟨rfl, rfl⟩)) ((hH' δ V).mpr (Or.inr ⟨rfl, rfl⟩))
        (fun x hx => (hSys.conditions.1.transitive i ((hSys.conditions.2.2 i).mpr ⟨P, hiP⟩) x hx)),
      fun p hp => (hSupp' I_k false ω hω hSupp) δ D ((hF' δ D).mpr (Or.inr ⟨rfl, rfl⟩)) p hp⟩
  refine ⟨D, V, hDenote, hExt, fun D' V' hDen' => ?_⟩
  obtain_dep ⟨α', B', R', τ', T', hδα', hB', hR', hτ', hStep', hNext'⟩ :=
    (ma_iter_rule_denote_l I_k hZF.1 Φ A_κ G_pair T_triv δ F H e₀ D' V').mp hDen'
  have hαeq : α' = α := successor_predecessor_unique_l (hE := hZF.1) hSys.conditions.1 hδα' hδα
  subst α'
  have hBeq : B' = B := hSys.conditions.2.1.2 α B' B hB' hB
  have hReq : R' = R := hSys.relations.2.1.2 α R' R hR' hR
  subst B'; subst R'
  have hτeq : τ' = τ := by
    rcases hτ_spec with hτΦ | ⟨hno, rfl⟩ <;> rcases hτ' with hτ'Φ | ⟨hno', rfl⟩
    · balance [hΦ.2 α]
    · exact False.elim (hno' ⟨τ, hτΦ⟩)
    · exact False.elim (hno ⟨τ', hτ'Φ⟩)
    · rfl
  subst τ'
  have hTeq : T' = T := by balance [ma_step_rel_unique_l, hZF.1]
  subst T'
  balance [row_next_unique_l, hZF.1]

theoremₛ ma_iter_ccc_rule_l (hZF) {ω κ K_sq P_chk G_pair A_κ T_triv Φ}
    (hω hκ)
    {e₀} (he₀ hA hPair hTriv) :
    Row_ccc_rule_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF)))
      ma_iter_rule_s (ma_iter_rule_env_l Φ A_κ G_pair T_triv) := by
  let hKP := ZF.modelsKP hZF
  let I_k := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  intro δ F H e D V hSys _ hDenote
  have heq : e = e₀ := hZF.1.eq_of_same_members e e₀ (fun x => iff_of_false (hSys.empty x) (he₀ x))
  subst e
  obtain_dep ⟨α, B, R, τ, T, hδα, hB, hR, _, hStep, hNext⟩ :=
    (ma_iter_rule_denote_l I_k hZF.1 Φ A_κ G_pair T_triv δ F H e₀ D V).mp hDenote
  have hStage := hSys.stages α B R hB hR
  obtain_dep ⟨e', he', he'ω⟩ := hω.1.1
  have heq' : e₀ = e' := hZF.1.eq_of_same_members e₀ e' (fun x => iff_of_false (he₀ x) (he' x))
  have hωκ := hω.subset_limitOrdinal hKP (ZF.infiniteCardinal_isLimitOrdinal hZF I_k hω (ZF.omega_cardinal_l I_k hZF hω) hκ)
  have he₀κ : M.mem e₀ κ := heq' ▸ hωκ e' he'ω
  have hT_name : Name_d M B T := by balance [ma_step_rel_name_l, hStage.base]
  have hForces := ma_step_rel_forces_l hStage.order hZF he₀ hStage.base he₀κ hA hPair hTriv hStep
  exact_pack ⟨α, B, R, hδα, hB, hR, A_κ, T, e₀, hT_name, hForces.2.1, hForces.2.2.2, hNext⟩

end IterRule

section DecidedIteration

variable {M : Structure.{u}}

private theoremₛ limit_of_non_zero_non_succ_l (hZF : M.Models ZF) {δ}
    (hδ : M.IsOrdinal δ) (hne : ∃ x, M.mem x δ) (hnots : ¬ ∃ α, M.SuccessorOf δ α) :
    M.IsLimitOrdinal δ := by
  let hKP := ZF.modelsKP hZF
  refine ⟨hδ, hne, fun γ hγ => ?_⟩
  apply Classical.byContradiction
  intro hNo
  refine hnots ⟨γ, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · rcases Structure.IsOrdinal.trichotomy hZF.1 (hδ.mem hz) (hδ.mem hγ)
        (KP.difference_exists_d hKP) (KP.intersection_exists_d hKP z γ) with hEq | hzγ | hγz
    · exact Or.inr hEq
    · exact Or.inl hzγ
    · exact False.elim (hNo ⟨z, hz, hγz⟩)
  · rcases hz with hzγ | hEq
    · balance [hδ.transitive]
    · exact (hZF.1.eq_of_same_members z γ hEq) ▸ hγ

private theoremₛ mem_force_lower_l {B R z} (O : Cond_order_d M B R z)
    {p q s t} (hq : M.mem q B) (hpq : Below_d M B R z q p)
    (h : Mem_force_d M B R z p s t) : Mem_force_d M B R z q s t :=
  ⟨hq, fun q' hq' => h.2 q' (below_trans_l O h.1 hq' hpq)⟩

/-- 在长度 `succ(η)` 的 `MA` 迭代中，每个阶段 `(D_δ, V_δ)`（尤其 `D_η`）都以 `D_δ ∩ B_dec` 为稠密子集。 -/
theoremₛ ma_decided_dense_l (hZFC : M.Models ZFC)
    {ω κ η K_sq P_chk G_pair C_chk G_chk A_κ T_triv B_dec Φ F H e₀ sη D_η V_η}
    (hω : M.IsOmega ω)
    (hκ : M.IsInfiniteCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ)
    (hη : M.IsInfiniteCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω η)
    (hΦ : M.IsSetFunction (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) Φ)
    (he₀ : ∀ x, ¬ M.mem x e₀)
    (hA : Check_d M e₀ κ A_κ)
    (hChk : Check_table_d M (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) e₀ κ C_chk G_chk)
    (hPair : Check_pair_d M (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) e₀ κ K_sq P_chk G_pair)
    (hTriv : Check_d M e₀ K_sq T_triv)
    (hBdec : B_dec_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω η C_chk B_dec)
    (hsη : M.SuccessorOf sη η)
    (hIter : Row_iteration_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      false ω e₀ ma_iter_rule_s (ma_iter_rule_env_l Φ A_κ G_pair T_triv) sη F H)
    (hDη : Entry_d M η D_η F) (hVη : Entry_d M η V_η H) :
    ∀ p, M.mem p D_η → ∃ q, M.mem q D_η ∧ M.mem q B_dec ∧ Entry_d M q p V_η := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I_k := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  let ρ_iter := ma_iter_rule_env_l Φ A_κ G_pair T_triv
  have hRule := ma_iter_rule_l hZF hω hκ hΦ he₀ hA hPair hTriv
  have hηLim := ZF.infiniteCardinal_isLimitOrdinal hZF I_k hω (ZF.omega_cardinal_l I_k hZF hω) hη
  have hsη_ord : M.IsOrdinal sη := KP.successor_isOrdinal hKP hη.1.1 hsη
  obtain_dep ⟨e', he', he'ω⟩ := hω.1.1
  have heq' : e₀ = e' := hZF.1.eq_of_same_members e₀ e' (fun x => iff_of_false (he₀ x) (he' x))
  have hωκ := hω.subset_limitOrdinal hKP (ZF.infiniteCardinal_isLimitOrdinal hZF I_k hω (ZF.omega_cardinal_l I_k hZF hω) hκ)
  have he₀κ : M.mem e₀ κ := heq' ▸ hωκ e' he'ω
  let Q : M.Domain → Prop := fun δ =>
    ∀ D V p, Entry_d M δ D F → Entry_d M δ V H → M.mem p D →
      ∃ q, M.mem q D ∧ M.mem q B_dec ∧ Entry_d M q p V
  obtainₛ Bad, specBad := ⟪δ ∈ sη |
    ¬ (∀ y z x, entry_sat_l(δ, y, F) → entry_sat_l(δ, z, H) →
      x ∈ y → ∃ a ∈ y, a ∈ B_dec ∧ entry_sat_l(a, x, z))⟫
  apply Classical.byContradiction
  intro hNotη
  have hBad_ne : ∃ δ, M.mem δ Bad := ⟨η, (specBad η).mpr ⟨hsη.predecessor_mem, fun hQ => hNotη (fun p hp => hQ D_η V_η p hDη hVη hp)⟩⟩
  obtain_dep ⟨δ, hδ_Bad, hmin⟩ := hsη_ord.wellOrder.least Bad (fun x hx => ((specBad x).mp hx).1) hBad_ne
  obtain ⟨hδ_sη, hNotQ⟩ := (specBad δ).mp hδ_Bad
  have hIH : ∀ α, M.mem α δ → Q α := by
    intro α hαδ
    apply Classical.byContradiction
    intro hNotα
    have hα_sη : M.mem α sη := by balance [hsη_ord.transitive]
    rcases hmin α ((specBad α).mpr ⟨hα_sη, hNotα⟩) with hEq | hδα
    · have hEq := hZF.1.eq_of_same_members δ α hEq
      exact hsη_ord.wellOrder.linear.irrefl α hα_sη (hEq ▸ hαδ)
    · balance [hsη_ord.wellOrder.linear.irrefl, hsη_ord.wellOrder.linear.trans]
  have hδ_ord : M.IsOrdinal δ := hsη_ord.mem hδ_sη
  have he_Bdec : M.mem e₀ B_dec := by balance [Iff.mpr, hBdec, ZF.fn_empty_l]
  refine hNotQ (fun D_δ V_δ p hDδ hVδ hp => ?_)
  have hStageδ := hIter.1.stages δ D_δ V_δ hDδ hVδ
  by_cases hZero : ¬ ∃ α, M.mem α δ
  · -- 阶段 `δ = 0`：`Row_limit_d` 给出 `p = e₀`
    obtain_dep ⟨A, C, _, _, _, hAct⟩ := row_iteration_step_l hZF hω hRule hIter hDδ hVδ
    have hNoSucc : ¬ ∃ α, M.SuccessorOf δ α := fun ⟨α, hδα⟩ => hZero ⟨α, hδα.predecessor_mem⟩
    rcases hAct with ⟨hs, _⟩ | hLim
    · exact False.elim (hNoSucc hs)
    · have hp_empty : ∀ v, ¬ M.mem v p := by
        intro v hv
        have hp_row := ((hLim.conditions p).mp hp).1
        obtain_dep ⟨i, s, hvi⟩ := hp_row.graph v hv
        have hiσ := hp_row.domain i s ⟨v, hvi, hv⟩
        obtain_dep ⟨γ, hγδ, _⟩ := (hLim.sup i).mp hiσ
        exact hZero ⟨γ, hγδ⟩
      have hpe : p = e₀ := hZF.1.eq_of_same_members p e₀ (fun v => iff_of_false (hp_empty v) (he₀ v))
      subst p
      exact ⟨e₀, hp, he_Bdec, hStageδ.order.refl e₀ hp⟩
  · have hZeroNe : ∃ α, M.mem α δ := Classical.byContradiction hZero
    by_cases hSucc : ∃ α, M.SuccessorOf δ α
    · -- 后继阶段 `δ = succ α`
      obtain ⟨α, hδα⟩ := hSucc
      have hα_δ : M.mem α δ := hδα.predecessor_mem
      have hδ_ne_η : δ ≠ η := by
        rintro rfl
        obtain_dep ⟨larger, hLarger_η, hα_larger⟩ := hηLim.2.2 α hα_δ
        rcases (hδα larger).mp hLarger_η with hLα | hSame
        · balance [KP.mem_irrefl_d, ((hη.1.1.mem hLarger_η).transitive α hα_larger larger hLα)]
        · have heq := hZF.1.eq_of_same_members larger α hSame
          exact KP.mem_irrefl_d hKP α (heq ▸ hα_larger)
      have hδ_η : M.mem δ η := by
        rcases (hsη δ).mp hδ_sη with h | hSame
        · exact h
        · exact False.elim (hδ_ne_η (hZF.1.eq_of_same_members δ η hSame))
      have hα_η : M.mem α η := by balance [hη.1.1.transitive]
      obtain_dep ⟨A, C, hAF, hCH, hIter', hAct⟩ := row_iteration_step_l hZF hω hRule hIter hDδ hVδ
      obtain_dep ⟨D₁, V₁, hDen₁, _, _⟩ := hRule δ A C e₀ hIter'.1 hIter'.2.1 ⟨α, hδα⟩
      obtain_dep ⟨D_act, V_act, _, _, hActUniq⟩ := row_action_l hZF hω hRule hIter'.1 hIter'.2.1
      obtain_dep ⟨hDeq, hVeq⟩ := hActUniq D_δ V_δ hAct
      obtain ⟨hD1eq, hV1eq⟩ := hActUniq D₁ V₁ (Or.inl ⟨⟨α, hδα⟩, by
        rw [row_rule_env_cons_l ρ_iter δ A C e₀]
        exact hDen₁⟩)
      have hDenδ : ma_iter_rule_s.denote (row_rule_env_l ρ_iter δ A C e₀) D_δ V_δ :=
        (hDeq.trans hD1eq.symm) ▸ (hVeq.trans hV1eq.symm) ▸ hDen₁
      obtain_dep ⟨α', B_α, R_α, τ, T, hδα', hBα_A, hRα_C, hτ_spec, hStep, W, C_two, S_two, hW, hTwo, hRepr⟩ :=
        (ma_iter_rule_denote_l I_k hZF.1 Φ A_κ G_pair T_triv δ A C e₀ D_δ V_δ).mp hDenδ
      have hαeq : α' = α := by balance [successor_predecessor_unique_l (hE := hZF.1)]
      subst α'
      have hBα_F : Entry_d M α B_α F := ((hAF.2 α B_α).mp hBα_A).2
      have hRα_H : Entry_d M α R_α H := ((hCH.2 α R_α).mp hRα_C).2
      have hStage_α := hIter.1.stages α B_α R_α hBα_F hRα_H
      let O_α := hStage_α.order
      obtain_dep ⟨c, hc, p₀, s, hcp, hApp₀⟩ := (hRepr.conditions p).mp hp
      obtain_dep ⟨hsW, hp₀_e, hMem_s⟩ := (two_step_mem_l hTwo hcp).mp hc
      have hp₀_below : Below_d M B_α R_α B_α p₀ p₀ := below_refl_l O_α hp₀_e.1 hp₀_e.2.1
      obtain_dep ⟨r, s_chk, b', hrp₀, hEnt_a, _, hEq_rs⟩ := hMem_s.2 p₀ hp₀_below
      obtain_dep ⟨hb'_eq, ξ, hξκ, hs_chk_d⟩ :=
        (check_entry_l M hZF.1 (check_ind_l M hZF) (KP.exists_pair hKP) hA s_chk b').mp hEnt_a
      subst b'
      have hs_chk_C : M.mem s_chk C_chk := (hChk.1 s_chk).mpr ⟨ξ, hξκ, hs_chk_d⟩
      have hs_chk_W : M.mem s_chk W := (supp_entry_l M hW.closed hW.left hEnt_a).1
      have hA_name : Name_d M B_α A_κ := ⟨W, hW.left, hW.closed⟩
      have hs_chk_name : Name_d M B_α s_chk := ⟨W, hs_chk_W, hW.closed⟩
      have hs_name : Name_d M B_α s := ⟨W, hsW, hW.closed⟩
      have hT_name : Name_d M B_α T := by balance [ma_step_rel_name_l, hStage_α.base]
      have hForces := ma_step_rel_forces_l O_α hZF he₀ hStage_α.base he₀κ hA hPair hTriv hStep
      have hPre_all : ∀ t : Term 2, Name_d M B_α (t.eval (ord_env_l M A_κ T)) := fun t => by
        cases t with
        | free _ => exact hT_name
        | bound i => exact Fin.cases hA_name (fun _ => hT_name) i
      have hr_e : Below_d M B_α R_α B_α r e₀ := ⟨hrp₀.1, hrp₀.2.1, hStage_α.top r hrp₀.1⟩
      have hPre_r : Forces_d M B_α R_α B_α (preord_m (.bound 0) (.bound 1)) (ord_env_l M A_κ T) r :=
        (forces_regular_l O_α hZF (preord_m (.bound 0) (.bound 1)) (ord_env_l M A_κ T) hPre_all).1
          e₀ r hStage_α.base hr_e hForces.2.1
      have hMem_r_chk : Mem_force_d M B_α R_α B_α r s_chk A_κ := by
        balance [check_mem_force_l, hStage_α.top, hrp₀.1, hStage_α.base]
      have hRel_chk : Rel_force_d M B_α R_α B_α T r s_chk s_chk :=
        (forced_preord_l O_α hZF hA_name hT_name hrp₀.1 hrp₀.2.1 hPre_r).1 s_chk hs_chk_name hMem_r_chk
      have hRel_r : Rel_force_d M B_α R_α B_α T r s_chk s :=
        (rel_force_congr_l O_α hZF hT_name hs_chk_name hs_chk_name hs_chk_name hs_name
          hrp₀.1 hrp₀.2.1 (eq_force_refl_l O_α hZF hrp₀.1 hs_chk_name)
          (eq_force_symm_l hZF hs_name hs_chk_name hEq_rs)).mp hRel_chk
      obtain_dep ⟨p₂, hp₂_B, hp₂_Bdec, hp₂r_R⟩ := hIH α hα_δ B_α R_α r hBα_F hRα_H hrp₀.1
      have hp₂_ne : p₂ ≠ B_α := fun h => KP.mem_irrefl_d hKP B_α (h ▸ hp₂_B)
      have hp₂r : Below_d M B_α R_α B_α p₂ r := ⟨hp₂_B, hp₂_ne, hp₂r_R⟩
      have hp₂p₀ : Below_d M B_α R_α B_α p₂ p₀ := below_trans_l O_α hp₀_e.1 hp₂r hrp₀
      have hp₂e : Below_d M B_α R_α B_α p₂ e₀ := ⟨hp₂_B, hp₂_ne, hStage_α.top p₂ hp₂_B⟩
      have hMem_p₂ : Mem_force_d M B_α R_α B_α p₂ s_chk A_κ := by balance [mem_force_lower_l]
      have hRel_p₂ : Rel_force_d M B_α R_α B_α T p₂ s_chk s :=
        (rel_force_regular_l O_α hZF hT_name hs_chk_name hs_name).1 r p₂ hrp₀.1 hp₂r hRel_r
      obtain_dep ⟨c', hc'⟩ := I_k.total p₂ s_chk
      have hc'_C : M.mem c' C_two := (two_step_mem_l hTwo hc').mpr ⟨hs_chk_W, hp₂e, hMem_p₂⟩
      have hc'c_S : Entry_d M c' c S_two := (two_step_le_l hTwo hc'_C hc hc' hcp).mpr ⟨hp₂p₀, hRel_p₂⟩
      obtain_dep ⟨q, hq_App⟩ := row_append_exists_l M hKP α e₀ p₂ s_chk
      have hRowC' : Row_code_d M α e₀ c' q := ⟨p₂, s_chk, hc', hq_App⟩
      have hRowC : Row_code_d M α e₀ c p := ⟨p₀, s, hcp, hApp₀⟩
      have hq_Dδ : M.mem q D_δ := (hRepr.conditions q).mpr ⟨c', hc'_C, hRowC'⟩
      have hqp_Vδ : Entry_d M q p V_δ := (hRepr.relation q p).mpr ⟨c', c, hc'_C, hc, hRowC', hRowC, hc'c_S⟩
      have hq_Bdec : M.mem q B_dec := by
        rcases hq_App with ⟨_, rfl⟩ | ⟨_, v, hv_kp, hqv⟩
        · exact hp₂_Bdec
        · have hp₂_Fn : Fn_d I_k ω η C_chk p₂ := (hBdec p₂).mp hp₂_Bdec
          have hNoα : ¬ ∃ z, M.PairMember I_k α z p₂ := by
            rintro ⟨z, hz⟩
            balance [KP.mem_irrefl_d, ((hStage_α.rows p₂ hp₂_B).domain α z hz)]
          obtain_dep ⟨q', a, ha_kp, hq', hPfn', _⟩ := ZF.pfn_insert_l I_k hZF hp₂_Fn.1 hα_η hs_chk_C hNoα
          have hav : a = v := kpair_unique_l M hZF.1 ha_kp hv_kp
          subst hav
          have hqq' : q = q' := hZF.1.eq_of_same_members q q' (fun w => (hqv w).trans (hq' w).symm)
          subst hqq'
          exact (hBdec q).mpr ⟨hPfn', by balance [ZF.finite_insert_l, hp₂_Fn.2]⟩
      exact ⟨q, hq_Dδ, hq_Bdec, hqp_Vδ⟩
    · -- 极限阶段 `δ`
      have hδLim := limit_of_non_zero_non_succ_l hZF hδ_ord hZeroNe hSucc
      obtain_dep ⟨F', H', hF'F, hH'H, hIter', hLim⟩ := row_iteration_limit_l hZF hω hRule hIter hδLim hDδ hVδ
      obtain_dep ⟨hLimD, hLimV⟩ := row_limit_union_l hZF hIter'.1 hω hZeroNe hIter'.2.1 hLim
      obtain_dep ⟨α, B_α, hBα_F', hp_Bα⟩ := (hLimD p).mp hp
      have hα_δ : M.mem α δ := ((hIter'.1.conditions.2.2 α).mpr ⟨B_α, hBα_F'⟩)
      obtain ⟨R_α, hRα_H'⟩ := (hIter'.1.relations.2.2 α).mp hα_δ
      have hBα_F : Entry_d M α B_α F := ((hF'F.2 α B_α).mp hBα_F').2
      have hRα_H : Entry_d M α R_α H := ((hH'H.2 α R_α).mp hRα_H').2
      obtain_dep ⟨q, hq_Bα, hq_Bdec, hqp_Rα⟩ := hIH α hα_δ B_α R_α p hBα_F hRα_H hp_Bα
      exact ⟨q, (hLimD q).mpr ⟨α, B_α, hBα_F', hq_Bα⟩, hq_Bdec,
        (hLimV q p).mpr ⟨α, B_α, R_α, hBα_F', hRα_H', hq_Bα, hp_Bα, hqp_Rα⟩⟩

/-- 决定条件子集 `D_dec = D_η ∩ B_dec` 与基数 `η` 等势。 -/
theoremₛ ma_decided_equinumerous_l (hZFC)
    {ω κ η K_sq P_chk G_pair C_chk G_chk A_κ T_triv B_dec Φ F H e₀ sη D_η D_dec}
    (hω hκ hη)
    (hκη : M.CardinalLessOrEqual (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ η)
    (hΦ he₀ hA hChk hPair hTriv hBdec hsη hIter hDη)
    (hDdec : ∀ p, M.mem p D_dec ↔ M.mem p D_η ∧ M.mem p B_dec) :
    M.Equinumerous (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) D_dec η := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I_k := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  let ρ_iter := ma_iter_rule_env_l Φ A_κ G_pair T_triv
  have hRule := ma_iter_rule_l hZF hω hκ hΦ he₀ hA hPair hTriv
  obtain_dep ⟨e', he', he'ω⟩ := hω.1.1
  have heq' : e₀ = e' := hZF.1.eq_of_same_members e₀ e' (fun x => iff_of_false (he₀ x) (he' x))
  have hωκ := hω.subset_limitOrdinal hKP (ZF.infiniteCardinal_isLimitOrdinal hZF I_k hω (ZF.omega_cardinal_l I_k hZF hω) hκ)
  have he₀ω : M.mem e₀ ω := heq' ▸ he'ω
  have he₀κ : M.mem e₀ κ := hωκ e₀ he₀ω
  obtain ⟨V_η, hVη⟩ := (hIter.1.relations.2.2 η).mp hsη.predecessor_mem
  obtain_dep ⟨c₀, hc₀_C, he₀c₀⟩ := hChk.2.1.1.1.2.2 e₀ he₀κ
  have hc₀_chk : Check_d M e₀ e₀ c₀ := ((hChk.2.2 e₀ c₀).mp he₀c₀).2
  have hC_ne : ∃ c, M.mem c C_chk := ⟨c₀, hc₀_C⟩
  have hC_le_η : M.CardinalLessOrEqual I_k C_chk η := by
    obtainₛ f_inv, hf_inv := ⟪invₛ(G_chk)⟫ via hChk.2.1
    obtain ⟨g_κ, hg_κ⟩ := hκη
    balance [ZF.exists_compositionInjection, hf_inv.1]
  have hB_eq : M.Equinumerous I_k B_dec η := by balance [b_dec_equinumerous_l]
  obtain_dep ⟨f_B, hf_B⟩ := hB_eq
  obtainₛ inc_D, hinc_D := ⟪D_dec ↪ B_dec⟫ using I_k via (fun p hp => ((hDdec p).mp hp).2)
  have hUpper : M.CardinalLessOrEqual I_k D_dec η := by balance [ZF.exists_compositionInjection, hf_B.1]
  -- 下界：送 `α ∈ η` 至 `q_α = {⟨α, s₁⟩} ∈ D_{succ α} ∩ B_dec ⊆ D_dec`
  obtain_dep ⟨one, hone_s, hone_ω⟩ := hω.1.2 e₀ he₀ω
  have hone_κ : M.mem one κ := hωκ one hone_ω
  obtain_dep ⟨s₁, hs₁_C, hone_s₁⟩ := hChk.2.1.1.1.2.2 one hone_κ
  have hs₁_chk : Check_d M e₀ one s₁ := ((hChk.2.2 one s₁).mp hone_s₁).2
  have hs₁_ne : s₁ ≠ e₀ := by
    obtain_dep ⟨v₀, _, hv₀⟩ := (check_entry_l M hZF.1 (check_ind_l M hZF) (KP.exists_pair hKP) hs₁_chk c₀ e₀).mpr
      ⟨rfl, e₀, hone_s.predecessor_mem, hc₀_chk⟩
    intro heq
    exact he₀ v₀ (heq ▸ hv₀)
  obtainₛ F_inj, fn, edge := ⟪α ∈ η ↦ q ∈ D_dec | ∃ v, KPair_d(v, α, s₁) ∧ ∀ w, w ∈ q ↔ w = v⟫ using I_k
  case total =>
    intro α _
    obtain_dep ⟨v, hv⟩ := I_k.total α s₁
    obtain_dep ⟨q, hq⟩ := KP.exists_singleton hKP v
    exact ⟨q, ⟨v, hv, hq⟩⟩
  case unique =>
    intro _ _ q₁ q₂ h1 h2
    obtain_dep ⟨v₁, hv₁, hq₁⟩ := h1
    obtain_dep ⟨v₂, hv₂, hq₂⟩ := h2
    have hv : v₁ = v₂ := kpair_unique_l M hZF.1 hv₁ hv₂
    subst v₂
    exact hZF.1.eq_of_same_members q₁ q₂ (fun w => (hq₁ w).trans (hq₂ w).symm)
  case bound =>
    intro α q hαη h
    obtain_dep ⟨v, hv, hq⟩ := h
    have he_fn : Fn_d I_k ω η C_chk e₀ := by balance [ZF.fn_empty_l]
    have hNoα : ¬ ∃ z, M.PairMember I_k α z e₀ := fun ⟨_, _, _, hz⟩ => he₀ _ hz
    obtain_dep ⟨q', a, ha, hq', hPfn', _⟩ := ZF.pfn_insert_l I_k hZF he_fn.1 hαη hs₁_C hNoα
    have hav : a = v := kpair_unique_l M hZF.1 ha hv
    subst hav
    have hqq' : q = q' := hZF.1.eq_of_same_members q q' (fun w => (hq w).trans ⟨fun he => (hq' w).mpr (Or.inr he),
      fun hw => ((hq' w).mp hw).elim (fun hx => False.elim (he₀ w hx)) id⟩)
    have hq_Bdec : M.mem q B_dec := hqq' ▸ (hBdec q').mpr ⟨hPfn', by balance [ZF.finite_insert_l, he_fn.2]⟩
    obtain ⟨s_α, hs_α⟩ := KP.exists_successor hKP α
    have hsα_η : M.mem s_α η := by balance [infinite_cardinal_succ_mem_l]
    have hsα_sη : M.mem s_α sη := (hsη s_α).mpr (Or.inl hsα_η)
    obtain_dep ⟨D_s, hD_s⟩ := (hIter.1.conditions.2.2 s_α).mp hsα_sη
    obtain_dep ⟨R_s, hR_s⟩ := (hIter.1.relations.2.2 s_α).mp hsα_sη
    obtain_dep ⟨A, C, hAF, hCH, hIter', hAct⟩ := row_iteration_step_l hZF hω hRule hIter hD_s hR_s
    obtain_dep ⟨D₁, V₁, hDen₁, _, _⟩ := hRule s_α A C e₀ hIter'.1 hIter'.2.1 ⟨α, hs_α⟩
    obtain_dep ⟨D_act, V_act, _, _, hActUniq⟩ := row_action_l hZF hω hRule hIter'.1 hIter'.2.1
    obtain_dep ⟨hDeq, hVeq⟩ := hActUniq D_s R_s hAct
    obtain ⟨hD1eq, hV1eq⟩ := hActUniq D₁ V₁ (Or.inl ⟨⟨α, hs_α⟩, by
      rw [row_rule_env_cons_l ρ_iter s_α A C e₀]
      exact hDen₁⟩)
    have hDen_s : ma_iter_rule_s.denote (row_rule_env_l ρ_iter s_α A C e₀) D_s R_s :=
      (hDeq.trans hD1eq.symm) ▸ (hVeq.trans hV1eq.symm) ▸ hDen₁
    obtain_dep ⟨α', B_α, R_α, _, _, hsα', hBα_A, hRα_C, _, _, W, C_two, _, hW, hTwo, hRepr⟩ :=
      (ma_iter_rule_denote_l I_k hZF.1 Φ A_κ G_pair T_triv s_α A C e₀ D_s R_s).mp hDen_s
    have hαeq : α' = α := by
      balance [successor_predecessor_unique_l (hE := hZF.1), KP.successor_isOrdinal, hη.1.1.mem]
    subst α'
    have hBα_F : Entry_d M α B_α F := ((hAF.2 α B_α).mp hBα_A).2
    have hRα_H : Entry_d M α R_α H := ((hCH.2 α R_α).mp hRα_C).2
    have hStage_α := hIter.1.stages α B_α R_α hBα_F hRα_H
    have hEnt_s₁ : Entry_d M s₁ e₀ A_κ :=
      (check_entry_l M hZF.1 (check_ind_l M hZF) (KP.exists_pair hKP) hA s₁ e₀).mpr ⟨rfl, one, hone_κ, hs₁_chk⟩
    have hs₁_W : M.mem s₁ W := (supp_entry_l M hW.closed hW.left hEnt_s₁).1
    have he₀_ne : e₀ ≠ B_α := fun heq => KP.mem_irrefl_d hKP B_α (heq ▸ hStage_α.base)
    have he₀_e₀ : Below_d M B_α R_α B_α e₀ e₀ := ⟨hStage_α.base, he₀_ne, hStage_α.top e₀ hStage_α.base⟩
    have hMem_s₁ : Mem_force_d M B_α R_α B_α e₀ s₁ A_κ := by
      balance [check_mem_force_l, hStage_α.top, hStage_α.base, hStage_α.order]
    obtain_dep ⟨c, hc_kp⟩ := I_k.total e₀ s₁
    have hc_C : M.mem c C_two := (two_step_mem_l hTwo hc_kp).mpr ⟨hs₁_W, he₀_e₀, hMem_s₁⟩
    have hApp : Row_append_d M α e₀ e₀ s₁ q :=
      Or.inr ⟨hs₁_ne, a, ha, fun w => (hq w).trans ⟨fun he => Or.inr he, fun hw => hw.elim (fun hx => False.elim (he₀ w hx)) id⟩⟩
    have hq_Ds : M.mem q D_s := (hRepr.conditions q).mpr ⟨c, hc_C, e₀, s₁, hc_kp, hApp⟩
    have hSub_sα : M.MemberSubset s_α η := fun z hz => by
      rcases (hs_α z).mp hz with hzα | hSame
      · balance [hη.1.1.transitive]
      · exact (hZF.1.eq_of_same_members z α hSame) ▸ hαη
    have hq_Dη : M.mem q D_η := (hIter.1.links s_α η D_s R_s D_η V_η hD_s hR_s hDη hVη hSub_sα).mem q hq_Ds
    exact (hDdec q).mpr ⟨hq_Dη, hq_Bdec⟩
  have hF_inj : M.IsSetInjectionFromTo I_k F_inj η D_dec := by
    refine ⟨fn, ?_⟩
    intro α₁ α₂ q e₁ e₂
    obtain ⟨_, h1⟩ := (edge α₁ q).mp e₁
    obtain ⟨_, h2⟩ := (edge α₂ q).mp e₂
    obtain_dep ⟨v₁, hv₁, hq₁⟩ := h1
    obtain_dep ⟨v₂, hv₂, hq₂⟩ := h2
    have hv_eq : v₁ = v₂ := (hq₂ v₁).mp ((hq₁ v₁).mpr rfl)
    subst v₂
    exact (kpair_injective_l M hv₁ hv₂).1
  exact ZF.equinumerous_of_cardinalLessOrEqual hZF I_k hUpper ⟨F_inj, hF_inj⟩

/-- 总装配：存在长度为 `succ(η)` 的 ω-c.c. 迭代及其稠密、大小为 `η` 的决定条件子偏序 `(D_dec, V_dec)`。 -/
theoremₛ ma_decided_suborder_l (hZFC)
    ..
    (hω hκ hη hκη hΦ)
    {e₀} (he₀ hA hChk hPair hTriv hBdec) :
    let I_k := kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))
    ∃ sη F H D_η V_η D_dec V_dec F_emb,
      M.SuccessorOf sη η ∧
      Row_iteration_d I_k false ω e₀ ma_iter_rule_s (ma_iter_rule_env_l Φ A_κ G_pair T_triv) sη F H ∧
      Entry_d M η D_η F ∧ Entry_d M η V_η H ∧
      (∀ p, M.mem p D_dec ↔ M.mem p D_η ∧ M.mem p B_dec) ∧
      (∀ p q, Entry_d M p q V_dec ↔ M.mem p D_dec ∧ M.mem q D_dec ∧ Entry_d M p q V_η) ∧
      (∀ p q, Entry_d M p q F_emb ↔ M.mem p D_dec ∧ q = p) ∧
      Cond_order_d M D_dec V_dec D_dec ∧
      Dense_embed_d M D_dec V_dec D_dec D_η V_η D_η F_emb ∧
      Ccc_d M I_k ω D_η V_η D_η ∧ Ccc_d M I_k ω D_dec V_dec D_dec ∧
      M.Equinumerous I_k D_dec η := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I_k := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  obtainₛ sη, hsη := ⟪succₛ(η)⟫
  have hsη_ord := KP.successor_isOrdinal hKP hη.1.1 hsη
  have hRule := ma_iter_rule_l hZF hω hκ hΦ he₀ hA hPair hTriv
  have hCRule := ma_iter_ccc_rule_l hZF hω hκ (Φ := Φ) he₀ hA hPair hTriv
  obtain_dep ⟨F, H, hIter, hCCC⟩ := row_iteration_ccc_exists_l hZFC hω he₀ hsη_ord hRule hCRule
  obtain ⟨D_η, hDη⟩ := (hIter.1.conditions.2.2 η).mp hsη.predecessor_mem
  obtain ⟨V_η, hVη⟩ := (hIter.1.relations.2.2 η).mp hsη.predecessor_mem
  have hCCCη := hCCC η D_η V_η hDη hVη
  have hStageη := hIter.1.stages η D_η V_η hDη hVη
  have hDense := ma_decided_dense_l hZFC hω hκ hη hΦ he₀ hA hChk hPair hTriv hBdec hsη hIter hDη hVη
  obtainₛ D_dec, specD := ⟪p ∈ D_η | p ∈ B_dec⟫
  have hSub : M.MemberSubset D_dec D_η := fun p hp => ((specD p).mp hp).1
  have hzP : ¬ M.mem D_η D_dec := fun h => KP.mem_irrefl_d hKP D_η (hSub D_η h)
  obtain_dep ⟨V_dec, F_emb, _, hVdec, hFemb, hOdec, hEmb, hCccSub⟩ :=
    dense_suborder_l hZF hStageη.order hSub hzP (fun p hp hpne => by
      obtain_dep ⟨q, hqD, hqB, hqp⟩ := hDense p hp
      have hqDec := (specD q).mpr ⟨hqD, hqB⟩
      exact ⟨q, hqDec, hqD, fun he => hzP (he ▸ hqDec), hqp⟩)
  have hEq := ma_decided_equinumerous_l hZFC hω hκ hη hκη hΦ he₀ hA hChk hPair hTriv hBdec hsη hIter hDη specD
  exact_pack ⟨sη, F, H, D_η, V_η, D_dec, V_dec, F_emb, hsη, hIter, hDη, hVη, specD, hVdec, hFemb,
    hOdec, hEmb, hCCCη, hCccSub I_k ω hCCCη, hEq⟩

end DecidedIteration

end YesMetaZFC.SetTheory.Pmax.Prep


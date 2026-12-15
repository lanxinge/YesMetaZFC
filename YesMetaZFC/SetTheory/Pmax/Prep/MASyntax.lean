import YesMetaZFC.Model.Forcing.CCC.Syntax
import YesMetaZFC.Model.Forcing.TwoStep.Basic
import YesMetaZFC.Model.Forcing.Proper.Master.Syntax
import YesMetaZFC.SetTheory.HereditaryCover
import YesMetaZFC.Model.SetTheory.Reflection.RankSkolem
import YesMetaZFC.Model.Forcing.Proper.Elementary.Membership
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Choice
import YesMetaZFC.SetTheory.FunctionRetraction

/-! # Martin 公理语法、同构不变性与 κ-载体归约

为 `P-MA` 准备三项基础工具：
1. `Poset_filter_d` 与 `Ma_d`（及其一阶公式 `poset_filter_m`、`ma_m` 及求值不变性）；
2. `Ma_d` 在任意结构 `∈`-同构双射下的保持定理 `ma_iso_l`；
3. 将任意 CCC 偏序压缩到 `κ`-载体（`e = ∅` 为顶元）的缩回定理 `ma_carrier_retract_l`，
   以及在 `ZFC` 中经由 `H_χ` 内大小为 `κ` 的初等外壳 `N ≺ H_χ` 完成的等价定理
   `ma_iff_carrier_l`（将 `Ma_d I ω κ` 完全化归为载体固定为 `κ`、顶元固定为 `∅` 的偏序）。
-/

namespace YesMetaZFC.SetTheory.Pmax.Prep
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
universe u

section Syntax

variable (M : Structure.{u})

/-- 偏序 `(P, R, z)` 中的非空、向上封闭、两两相容滤子。 -/
set_predicate Poset_filter_d[M] / poset_filter_m (P R z F) in M :=
  ⟪(∀ q ∈ F, q ∈ P ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(q, z)) ∧
    (∃ q, q ∈ F) ∧
    (∀ q r, q ∈ F → r ∈ P → entry_sat_l(q, r, R) → r ∈ F) ∧
    (∀ q t, q ∈ F → t ∈ F → ∃ r ∈ F, entry_sat_l(r, q, R) ∧ entry_sat_l(r, t, R))⟫

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 每个非空 ω-c.c. 偏序都有滤子穿过给定的少于 κ 个稠密集。 -/
set_predicate Ma_d[M] / ma_m[𝒞] (ω κ) in M using I :=
  ⟪∀ P R D, (∃ p, p ∈ P) → cond_order_sat_l(P, R, P) → ccc_sat_l(ω, P, R, P) →
    ¬ Formula.satisfies_cardinalLessOrEqual_iff(κ, D) →
    (∀ S ∈ D, dense_set_sat_l(P, R, P, S)) →
    ∃ F, Poset_filter_d(P, R, P, F) ∧ (∀ S ∈ D, ∃ q ∈ F, q ∈ S)⟫

end

/-- 仅量化固定载体 `κ` 与顶元 `∅` 上的 ω-c.c. 偏序之 Martin 公理。 -/
noncomputable def Ma_carrier_d {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (ω κ : M.Domain) : Prop :=
  ∀ R 𝒟, (∃ e, (∀ x, ¬ M.mem x e) ∧ ∀ p, M.mem p κ → Entry_d M p e R) →
    Cond_order_d M κ R κ → Ccc_d M I ω κ R κ →
    ¬ M.CardinalLessOrEqual I κ 𝒟 →
    (∀ D, M.mem D 𝒟 → Dense_set_d M κ R κ D) →
    ∃ F, Poset_filter_d M κ R κ F ∧ ∀ D, M.mem D 𝒟 → ∃ q, M.mem q F ∧ M.mem q D

end Syntax

section Isomorphism

theoremₛ iso_extensional_l {E N : Structure.{u}} (e : E.Domain → N.Domain)
    (hs : Function.Surjective e) (hm : ∀ x y, E.mem x y ↔ N.mem (e x) (e y))
    (hE : Extensional E) : Extensional N where
  eq_of_same_members a b hmem := by
    obtain ⟨x, rfl⟩ := hs a
    obtain ⟨y, rfl⟩ := hs b
    congr 1
    apply hE.eq_of_same_members
    intro z
    exact (hm z x).trans ((hmem (e z)).trans (hm z y).symm)

theoremₛ iso_kpair_l .. (e)
    (hi : Function.Injective e) (hs hm) (p a b : E.Domain) :
    KPair_d E p a b ↔ KPair_d N (e p) (e a) (e b) := by
  have pairIff (x u v : E.Domain) : Pair_d E x u v ↔ Pair_d N (e x) (e u) (e v) := by
    constructor
    · intro h z; obtain ⟨w, rfl⟩ := hs z
      exact (hm w x).symm.trans ((h w).trans (or_congr hi.eq_iff.symm hi.eq_iff.symm))
    · intro h w; exact (hm w x).trans ((h (e w)).trans (or_congr hi.eq_iff hi.eq_iff))
  have singIff (x u : E.Domain) : E.IsSingletonOf x u ↔ N.IsSingletonOf (e x) (e u) := by
    simpa only [Structure.IsSingletonOf, Pair_d, or_self] using pairIff x u u
  constructor
  · rintro ⟨s, t, h1, h2, h3⟩
    exact ⟨e s, e t, (singIff s a).mp h1, (pairIff t a b).mp h2, (pairIff p s t).mp h3⟩
  · rintro ⟨s', t', h1, h2, h3⟩
    obtain ⟨s, rfl⟩ := hs s'; obtain ⟨t, rfl⟩ := hs t'
    exact ⟨s, t, (singIff s a).mpr h1, (pairIff t a b).mpr h2, (pairIff p s t).mpr h3⟩

theoremₛ iso_entry_l .. (e hi hs hm) (a b R : E.Domain) :
    Entry_d E a b R ↔ Entry_d N (e a) (e b) (e R) := by
  constructor
  · rintro ⟨p, hp, hpR⟩; exact ⟨e p, (iso_kpair_l e hi hs hm p a b).mp hp, (hm p R).mp hpR⟩
  · rintro ⟨p', hp', hpR'⟩; obtain ⟨p, rfl⟩ := hs p'
    exact ⟨p, (iso_kpair_l e hi hs hm p a b).mpr hp', (hm p R).mpr hpR'⟩

/-- Martin 公理 `Ma_d` 在任意结构 `∈`-同构双射下不变。 -/
theoremₛ ma_iso_l {E N : Structure.{u}} (hEE : Extensional E) (hEN : Extensional N)
    (I_E : kpair_convention_l.Interpretation E) (I_N : kpair_convention_l.Interpretation N)
    (e : E.Domain → N.Domain) (hi : Function.Injective e) (hs : Function.Surjective e)
    (hm : ∀ x y, E.mem x y ↔ N.mem (e x) (e y)) {ω κ : E.Domain} :
    Ma_d E I_E ω κ → Ma_d N I_N (e ω) (e κ) := by
  let _ := hi
  transferₛ via e

end Isomorphism

section CarrierReduction

variable {M : Structure.{u}}
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "K" => ZF.modelsKP Z

/-- 极限序数在后继运算下封闭。 -/
theoremₛ succ_mem_limit_l (hZF : M.Models ZF) {κ α s}
    (hκ : M.IsLimitOrdinal κ) (hα : M.mem α κ) (hs : M.SuccessorOf s α) : M.mem s κ := by
  let hKP := ZF.modelsKP hZF
  obtain_dep ⟨β, hβκ, hαβ⟩ := hκ.2.2 α hα
  have hβord := hκ.1.mem hβκ
  rcases KP.ordinal_trichotomy_l hKP (KP.successor_isOrdinal hKP (hκ.1.mem hα) hs) hβord with rfl | hsβ | hβs
  · exact hβκ
  · balance [hκ.1.transitive]
  · rcases (hs β).mp hβs with hβα | hre
    · exact (KP.mem_irrefl_d hKP β (hβord.transitive α hαβ β hβα)).elim
    · exact (KP.mem_irrefl_d hKP α (hZF.1.eq_of_same_members β α hre ▸ hαβ)).elim

/-- 在 `ZFC` 中，任何不大于等于基数 `κ` 的集合均可单射回 `κ`。 -/
theoremₛ not_card_le_imp_le_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (hZFC : M.Models ZFC) {κ X : M.Domain} (hκ : M.IsCardinal I κ)
    (hnot : ¬ M.CardinalLessOrEqual I κ X) : M.CardinalLessOrEqual I X κ := by
  obtain_dep ⟨δ, E, hδ, hE, hSurj⟩ := ZFC.ordinal_enum_l hZFC I X
  -- 对每个 x ∈ X，选取其在 E 下的 ∈-极小原像 α ∈ δ
  letₛ J := ⟪x ∈ X ↦ α ∈ δ | α ∈ δ ∧ ⟨α, x⟩[_] ∈ E ∧ ∀ β ∈ α, ¬ ⟨β, x⟩[_] ∈ E⟫ using I
  case total =>
    intro x hx
    letₛ S := ⟪α ∈ δ | ⟨α, x⟩[_] ∈ E⟫ using I
    obtain_dep ⟨ξ, hξδ, hξE⟩ := hSurj x hx
    obtain_dep ⟨α, hαS, hmin⟩ := hδ.wellOrder.least S (fun a ha => ((hS a).mp ha).1) ⟨ξ, (hS ξ).mpr ⟨hξδ, hξE⟩⟩
    obtain ⟨hαδ, hαE⟩ := (hS α).mp hαS
    refine ⟨α, hαδ, hαE, fun β hβα hβE => ?_⟩
    have hβδ := hδ.transitive α hαδ β hβα
    rcases hmin β ((hS β).mpr ⟨hβδ, hβE⟩) with hsame | hlt
    · exact KP.mem_irrefl_d K β (Z.1.eq_of_same_members α β hsame ▸ hβα)
    · exact KP.mem_irrefl_d K α ((hδ.mem hαδ).transitive β hβα α hlt)
  case unique =>
    intro x _ α₁ α₂ ⟨h1δ, h1E, hm1⟩ ⟨h2δ, h2E, hm2⟩
    rcases KP.ordinal_trichotomy_l K (hδ.mem h1δ) (hδ.mem h2δ) with heq | h12 | h21
    · exact heq
    · exact (hm2 α₁ h12 h1E).elim
    · exact (hm1 α₂ h21 h2E).elim
  have hJInj : M.IsSetInjectionFromTo I J X δ :=
    ⟨hJ, fun x y α e₁ e₂ => hE.1.2 α x y ((eJ x α).mp e₁).2.2.1 ((eJ y α).mp e₂).2.2.1⟩
  obtain_dep ⟨μ, H, hμ, hBij⟩ := ZF.bounded_cardinal_l I Z hδ ⟨J, hJInj⟩
  rcases KP.ordinal_trichotomy_l K hμ.1 hκ.1 with rfl | hμκ | hκμ
  · exact letₛ H' := ⟪invₛ(H)⟫ using I in ⟨H', hH'.1⟩
  · letₛ H' := ⟪invₛ(H)⟫ using I
    letₛ K_inj := ⟪μ ↪ κ⟫ using I via (hκ.1.transitive μ hμκ)
    balance [ZF.exists_compositionInjection, Z, hH'.1]
  · letₛ K_inj := ⟪κ ↪ μ⟫ using I via (hμ.1.transitive κ hκμ)
    exact (hnot (ZF.exists_compositionInjection Z I hK_inj hBij.1)).elim

local_alias "I" => kpair_interpretation_l M hZFC.1 (KP.exists_pair K)

/-- 若从 `X` 出发的映射至多漏掉一个额外元素 `E₀` 就覆盖 `Y`，且 `κ ≰ X`，则 `κ ≰ Y`。 -/
private theoremₛ not_le_surj_extra_l (hZFC) {ω κ X Y Ψ E₀}
    (hω : M.IsOmega ω) (hκ : M.IsInfiniteCardinal I ω κ)
    (hSm : ¬ M.CardinalLessOrEqual I κ X) (hΨ : M.IsSetFunctionFromTo I Ψ X Y)
    (hCov : ∀ y, M.mem y Y → y = E₀ ∨ ∃ x, M.mem x X ∧ M.PairMember I x y Ψ) :
    ¬ M.CardinalLessOrEqual I κ Y := by
  classical
  have hκLim := ZF.infiniteCardinal_isLimitOrdinal Z I hω (ZF.omega_cardinal_l I Z hω) hκ
  rintro ⟨J, hJ⟩
  -- 先消去可能撞上 E₀ 的单一原像 α₀：用平移把 κ 避开 α₀ 单射进 Y \ {E₀}
  have hAvoid : ∃ J', M.IsSetInjectionFromTo I J' κ Y ∧ ∀ α, ¬ M.PairMember I α E₀ J' := by
    by_cases hHit : ∃ α₀, M.mem α₀ κ ∧ M.PairMember I α₀ E₀ J
    · obtain_dep ⟨α₀, hα₀κ, hα₀E⟩ := hHit
      letₛ (point) S := ⟪α ∈ κ ↦ β ∈ κ |
        (α ∈ α₀ ∧ β = α) ∨ (α ∉ α₀ ∧ Formula.satisfies_isSuccessor_iff(β, α))⟫ using I
      case value =>
        intro α hα
        by_cases h : M.mem α α₀
        · refine ⟨α, hα, Or.inl ⟨h, rfl⟩, ?_⟩
          rintro β (⟨_, rfl⟩ | ⟨hm, _⟩)
          · rfl
          · exact (hm h).elim
        · obtain ⟨β, hβ⟩ := KP.exists_successor K α
          refine ⟨β, by balance [succ_mem_limit_l, Z], Or.inr ⟨h, hβ⟩, ?_⟩
          rintro β₂ (⟨hm, _⟩ | ⟨_, hβ₂⟩)
          · exact (h hm).elim
          · exact hβ.eq Z.1 hβ₂
      have hSInj : M.IsSetInjectionFromTo I S κ κ := by
        refine ⟨hS, fun α₁ α₂ β h1 h2 => ?_⟩
        obtain ⟨hα₁, h1'⟩ := (eS α₁ β).mp h1
        obtain ⟨hα₂, h2'⟩ := (eS α₂ β).mp h2
        rcases h1' with ⟨hm1, hβ1⟩ | ⟨hm1, hs1⟩ <;> rcases h2' with ⟨hm2, hβ2⟩ | ⟨hm2, hs2⟩
        · exact hβ1.symm.trans hβ2
        · exact (hm2 ((hκLim.1.mem hα₀κ).transitive α₁ hm1 α₂ (hβ1 ▸ hs2.predecessor_mem))).elim
        · exact (hm1 ((hκLim.1.mem hα₀κ).transitive α₂ hm2 α₁ (hβ2 ▸ hs1.predecessor_mem))).elim
        · exact hs1.predecessor_eq Z.1 (hκLim.1.mem hα₁) hs2
      have hSne α β (hab : M.PairMember I α β S) : β ≠ α₀ := by
        intro he; subst β
        obtain ⟨hα, ⟨hm, hEq⟩ | ⟨hm, hs⟩⟩ := (eS α α₀).mp hab
        · exact KP.mem_irrefl_d K α (hEq ▸ hm)
        · exact hm hs.predecessor_mem
      letₛ J' := ⟪J ∘ S⟫ via hSInj.1, hJ.1
      refine ⟨J', ⟨hJ', fun α₁ α₂ y h1 h2 => ?_⟩, fun α hα => ?_⟩
      · obtain_dep ⟨_, β₁, hb1, hy1⟩ := (eJ' α₁ y).mp h1
        obtain_dep ⟨_, β₂, hb2, hy2⟩ := (eJ' α₂ y).mp h2
        have := hJ.2 β₁ β₂ y hy1 hy2; subst β₂
        balance [hSInj.2]
      · obtain_dep ⟨_, β, hb, hy⟩ := (eJ' α E₀).mp hα
        exact hSne α β hb (hJ.2 β α₀ E₀ hy hα₀E)
    · exact ⟨J, hJ, fun α hα => hHit ⟨α, hJ.1.input_mem_of_pairMember hα, hα⟩⟩
  obtain_dep ⟨J', hJ', hAvoidE⟩ := hAvoid
  obtain_dep ⟨C_X, hCX⟩ := ZFC.selector_l hZFC I X
  letₛ (point) K_inj := ⟪α ∈ κ ↦ x ∈ X | ∃ y S, ⟨α, y⟩[_] ∈ J' ∧
      (∀ u, u ∈ S ↔ u ∈ X ∧ ⟨u, y⟩[_] ∈ Ψ) ∧ x ∈ S ∧ ⟨S, x⟩[_] ∈ C_X⟫ using I
  case value =>
    intro α hα
    obtain_dep ⟨y, hyY, hαy⟩ := hJ'.1.2.2 α hα
    have hyne : y ≠ E₀ := fun he => hAvoidE α (he ▸ hαy)
    letₛ S := ⟪u ∈ X | ⟨u, y⟩[_] ∈ Ψ⟫ using I
    obtain_dep ⟨x₀, hx₀X, hx₀Ψ⟩ := (hCov y hyY).resolve_left hyne
    obtain_dep ⟨x, hxS, hxC, hUniq⟩ := hCX S (fun u hu => ((hS u).mp hu).1) ⟨x₀, (hS x₀).mpr ⟨hx₀X, hx₀Ψ⟩⟩
    refine ⟨x, ((hS x).mp hxS).1, ⟨y, S, hαy, hS, hxS, hxC⟩, ?_⟩
    rintro x₂ ⟨y₂, S₂, hαy₂, hS₂, hx₂S, hx₂C⟩
    have := hJ'.1.1.2 α y y₂ hαy hαy₂; subst y₂
    have := Z.1.eq_of_same_members S S₂ fun u => (hS u).trans (hS₂ u).symm; subst S₂
    exact (hUniq x₂ hx₂S hx₂C).symm
  apply hSm
  refine ⟨K_inj, hK_inj, fun α₁ α₂ x h1 h2 => ?_⟩
  obtain_dep ⟨_, y₁, _, hy1, hS1, hx1S, _⟩ := (eK_inj α₁ x).mp h1
  obtain_dep ⟨_, y₂, _, hy2, hS2, hx2S, _⟩ := (eK_inj α₂ x).mp h2
  have := hΨ.1.2 x y₁ y₂ ((hS1 x).mp hx1S).2 ((hS2 x).mp hx2S).2; subst y₂
  balance [hJ'.2]

/-- 将大小 `≤ κ` 的非空 CCC 偏序缩回载体 `κ`（顶元为 `∅`），将 `Ma_carrier_d` 的滤子回传给原偏序。 -/
theoremₛ ma_carrier_retract_l (hZFC) {ω κ P R 𝒟}
    (hω) (hκ : M.IsInfiniteCardinal I ω κ) (hMA : Ma_carrier_d M I ω κ)
    (hne : ∃ p, M.mem p P) (O : Cond_order_d M P R P) (hCcc : Ccc_d M I ω P R P)
    (hLe : M.CardinalLessOrEqual I P κ) (hSm : ¬ M.CardinalLessOrEqual I κ 𝒟)
    (hD : ∀ D, M.mem D 𝒟 → Dense_set_d M P R P D) :
    ∃ F, Poset_filter_d M P R P F ∧ ∀ D, M.mem D 𝒟 → ∃ q, M.mem q F ∧ M.mem q D := by
  classical
  obtain ⟨p₀, hp₀⟩ := hne
  letₛ e₀ := ⟪∅[M]⟫
  have hκLim := ZF.infiniteCardinal_isLimitOrdinal Z I hω (ZF.omega_cardinal_l I Z hω) hκ
  have hωκ := hω.subset_limitOrdinal K hκLim
  have he₀κ : M.mem e₀ κ := by
    obtain_dep ⟨e', he', he'ω⟩ := hω.1.1
    exact Z.1.eq_of_same_members e₀ e' (fun x => iff_of_false (he₀ x) (he' x)) ▸ hωκ e' he'ω
  obtain ⟨F₀, hF₀⟩ := hLe
  -- 1. 构造避开 `e₀` 的单射 `F' : P ↪ κ` (`p ↦ succ(F₀ p)`)
  letₛ (point) F' := ⟪p ∈ P ↦ s ∈ κ | ∃ α, ⟨p, α⟩[_] ∈ F₀ ∧ Formula.satisfies_isSuccessor_iff(s, α)⟫ using I
  case value =>
    intro p hp
    obtain_dep ⟨α, _, hpα⟩ := hF₀.1.2.2 p hp
    obtain_dep ⟨s, hs⟩ := KP.exists_successor K α
    refine ⟨s, by balance [succ_mem_limit_l, Z, hF₀.1.output_mem_of_pairMember] , ⟨α, hpα, hs⟩, ?_⟩
    rintro s₂ ⟨α₂, h2α, h2s⟩
    have := hF₀.1.1.2 p α α₂ hpα h2α; subst α₂
    exact hs.eq Z.1 h2s
  have hF'Inj : M.IsSetInjectionFromTo I F' P κ := by
    refine ⟨hF', fun p q s h1 h2 => ?_⟩
    obtain_dep ⟨α, hpα, hps⟩ := ((eF' p s).mp h1).2
    obtain_dep ⟨β, hqβ, hqs⟩ := ((eF' q s).mp h2).2
    have := hps.predecessor_eq Z.1 (hκLim.1.mem (hF₀.1.output_mem_of_pairMember hpα)) hqs; subst β
    balance [hF₀.2]
  have hF'ne {p s} (hps : M.PairMember I p s F') : s ≠ e₀ := by
    intro he; subst s
    obtain_dep ⟨α, _, hs⟩ := ((eF' p e₀).mp hps).2
    exact he₀ α hs.predecessor_mem
  -- 2. 沿 F' 构造缩回函数 `G : κ → P` (`G (F' p) = p`)
  obtain_dep ⟨G, hG, hRet⟩ := ZF.injection_retract_l I Z hF'Inj (fun _ h => h) hp₀
  -- 3. 在 `κ` 上定义令 `e₀` 严格为顶元的序关系 `R'`
  letₛ R' := ⟪α, β ∈ κ |
    (β = e₀ ∨ (α ≠ e₀ ∧ β ≠ e₀ ∧ ∃ p q, ⟨α, p⟩[_] ∈ G ∧ ⟨β, q⟩[_] ∈ G ∧ Entry_d(p, q, R)))⟫ using I
  have hO' : Cond_order_d M κ R' κ := by
    refine ⟨fun α hα => (eR' α α).mpr ⟨hα, hα, ?_⟩, fun α β γ hα hβ hγ hαβ hβγ => ?_,
      fun α _ hακ => (KP.mem_irrefl_d K κ ((eR' α κ).mp hακ).2.1).elim⟩
    · by_cases hae : α = e₀
      · exact Or.inl hae
      · obtain_dep ⟨p, hp, hαp⟩ := hG.2.2 α hα
        exact Or.inr ⟨hae, hae, p, p, hαp, hαp, O.refl p hp⟩
    · refine (eR' α γ).mpr ⟨hα, hγ, ?_⟩
      rcases ((eR' β γ).mp hβγ).2.2 with rfl | ⟨hβe, hγe, q, r, hβq, hγr, hqr⟩
      · exact Or.inl rfl
      · rcases ((eR' α β).mp hαβ).2.2 with rfl | ⟨hαe, _, p, q', hαp, hβq', hpq⟩
        · exact (hβe rfl).elim
        · have := hG.1.2 β q q' hβq hβq'; subst q'
          exact Or.inr ⟨hαe, hγe, p, r, hαp, hγr, by balance [O.trans, hG.output_mem_of_pairMember]⟩
  have hCcc' : Ccc_d M I ω κ R' κ := by
    intro A hA
    by_cases he₀A : M.mem e₀ A
    · obtain_dep ⟨e₁, he₁, he₁ω⟩ := hω.1.1
      have hsub : M.MemberSubset A ω := by
        intro α hαA
        have hακ := (hA.1 α hαA).1
        have := hA.2 α e₀ hαA he₀A ⟨α, ⟨hακ, (hA.1 α hαA).2, hO'.refl α hακ⟩,
          (eR' α e₀).mpr ⟨hακ, he₀κ, Or.inl rfl⟩⟩; subst α
        exact Z.1.eq_of_same_members e₀ e₁ (fun x => iff_of_false (he₀ x) (he₁ x)) ▸ he₁ω
      exact ZF.exists_inclusionInjection Z I hsub
    · letₛ A' := ⟪p ∈ P | ∃ α ∈ A, ⟨α, p⟩[_] ∈ G⟫ using I
      have hAntA' : Antichain_d M P R P A' := by
        refine ⟨fun p hp => ⟨((hA' p).mp hp).1, fun hpe => KP.mem_irrefl_d K P (hpe ▸ ((hA' p).mp hp).1)⟩,
          fun p₁ p₂ hp1 hp2 ⟨r, hr, hr2⟩ => ?_⟩
        obtain_dep ⟨_, α₁, hα1A, h1G⟩ := (hA' p₁).mp hp1
        obtain_dep ⟨_, α₂, hα2A, h2G⟩ := (hA' p₂).mp hp2
        have hα1ne : α₁ ≠ e₀ := fun he => he₀A (he ▸ hα1A)
        have hα2ne : α₂ ≠ e₀ := fun he => he₀A (he ▸ hα2A)
        obtain_dep ⟨γ, hγκ, hrγ⟩ := hF'Inj.1.2.2 r hr.1
        have hγne := hF'ne hrγ
        have hγr := hRet r γ hrγ
        have hcmp : Cmp_d M κ R' κ α₁ α₂ :=
          ⟨γ, ⟨hγκ, fun he => KP.mem_irrefl_d K κ (he ▸ hγκ),
            (eR' γ α₁).mpr ⟨hγκ, (hA.1 α₁ hα1A).1, Or.inr ⟨hγne, hα1ne, r, p₁, hγr, h1G, hr.2.2⟩⟩⟩,
            (eR' γ α₂).mpr ⟨hγκ, (hA.1 α₂ hα2A).1, Or.inr ⟨hγne, hα2ne, r, p₂, hγr, h2G, hr2⟩⟩⟩
        have := hA.2 α₁ α₂ hα1A hα2A hcmp; subst α₂
        balance [hG.1.2]
      obtain_dep ⟨J_A', hJ_A'⟩ := hCcc A' hAntA'
      letₛ (via [hA.1, hG.2.2]) J_AG := ⟪α ∈ A ↦ p ∈ A' | ⟨α, p⟩[_] ∈ G⟫ using I
      case bound =>
        intro α p hα hpG
        exact (hA' p).mpr ⟨hG.output_mem_of_pairMember hpG, α, hα, hpG⟩
      have hInj_AG : M.IsSetInjectionFromTo I J_AG A A' := by
        refine ⟨hJ_AG, fun α₁ α₂ p h1 h2 => ?_⟩
        have hα1A := hJ_AG.input_mem_of_pairMember h1
        have hα2A := hJ_AG.input_mem_of_pairMember h2
        have h1G := ((eJ_AG α₁ p).mp h1).2
        have h2G := ((eJ_AG α₂ p).mp h2).2
        have hpP := hG.output_mem_of_pairMember h1G
        exact hA.2 α₁ α₂ hα1A hα2A ⟨α₁, ⟨(hA.1 α₁ hα1A).1, (hA.1 α₁ hα1A).2, hO'.refl α₁ (hA.1 α₁ hα1A).1⟩,
          (eR' α₁ α₂).mpr ⟨(hA.1 α₁ hα1A).1, (hA.1 α₂ hα2A).1, Or.inr
            ⟨fun h => he₀A (h ▸ hα1A), fun h => he₀A (h ▸ hα2A), p, p, h1G, h2G, O.refl p hpP⟩⟩⟩
      balance [ZF.exists_compositionInjection, Z]
  -- 4. 构造搬运后的稠密集族 `𝒟'`
  letₛ (point) Ψ := ⟪D ∈ 𝒟 ↦ D' ∈ (𝒫(κ) as Powκ) | ∀ α, α ∈ D' ↔ α ∈ κ ∧ α ≠ e₀ ∧ ∃ p, ⟨α, p⟩[_] ∈ G ∧ p ∈ D⟫ using I
  case value =>
    intro D _
    exact letₛ D' := ⟪α ∈ κ | α ≠ e₀ ∧ ∃ p, ⟨α, p⟩[_] ∈ G ∧ p ∈ D⟫ using I in
      ⟨D', (hPowκ D').mpr fun α hα => ((hD' α).mp hα).1, hD',
        fun D₂ h₂ => Z.1.eq_of_same_members D' D₂ fun α => (hD' α).trans (h₂ α).symm⟩
  letₛ D_all := ⟪α ∈ κ | α ≠ e₀⟫
  letₛ 𝒟' := ⟪(ranₛ(Ψ) as 𝒟₀) ∪ {D_all}⟫
  have hΨinto : M.IsSetFunctionFromTo I Ψ 𝒟 𝒟' :=
    ⟨hΨ.1, hΨ.2.1, fun D hD0 =>
      let ⟨D', _, hPD'⟩ := hΨ.2.2 D hD0
      ⟨D', (h𝒟' D').mpr (Or.inl ((h𝒟₀ D').mpr ⟨D, hPD'⟩)), hPD'⟩⟩
  have hSm' : ¬ M.CardinalLessOrEqual I κ 𝒟' := by
    refine not_le_surj_extra_l hZFC hω hκ hSm hΨinto (E₀ := D_all) fun E hE => ?_
    rcases (h𝒟' E).mp hE with hE0 | rfl
    · obtain_dep ⟨D, hPD⟩ := (h𝒟₀ E).mp hE0
      exact Or.inr ⟨D, hΨ.input_mem_of_pairMember hPD, hPD⟩
    · exact Or.inl rfl
  have hDen' : ∀ E, M.mem E 𝒟' → Dense_set_d M κ R' κ E := by
    intro E hE
    rcases (h𝒟' E).mp hE with hE0 | rfl
    · obtain_dep ⟨D, hPD⟩ := (h𝒟₀ E).mp hE0
      obtain_dep ⟨hDmem, specE⟩ := (eΨ D E).mp hPD
      refine ⟨fun α hα => ⟨(specE α |>.mp hα).1, fun he => KP.mem_irrefl_d K κ (he ▸ (specE α |>.mp hα).1)⟩,
        fun α hα _ => ?_⟩
      by_cases hae : α = e₀
      · subst α
        obtain_dep ⟨q, hqB, hqD⟩ := (hD D hDmem).2 p₀ hp₀ (fun he => KP.mem_irrefl_d K P (he ▸ hp₀))
        obtain_dep ⟨β, hβκ, hqβ⟩ := hF'Inj.1.2.2 q hqB.1
        exact ⟨β, ⟨hβκ, fun he => KP.mem_irrefl_d K κ (he ▸ hβκ), (eR' β e₀).mpr ⟨hβκ, he₀κ, Or.inl rfl⟩⟩,
          (specE β).mpr ⟨hβκ, hF'ne hqβ, q, hRet q β hqβ, hqD⟩⟩
      · obtain_dep ⟨p, hpP, hαp⟩ := hG.2.2 α hα
        obtain_dep ⟨q, hqB, hqD⟩ := (hD D hDmem).2 p hpP (fun he => KP.mem_irrefl_d K P (he ▸ hpP))
        obtain_dep ⟨β, hβκ, hqβ⟩ := hF'Inj.1.2.2 q hqB.1
        exact ⟨β, ⟨hβκ, fun he => KP.mem_irrefl_d K κ (he ▸ hβκ),
          (eR' β α).mpr ⟨hβκ, hα, Or.inr ⟨hF'ne hqβ, hae, q, p, hRet q β hqβ, hαp, hqB.2.2⟩⟩⟩,
          (specE β).mpr ⟨hβκ, hF'ne hqβ, q, hRet q β hqβ, hqD⟩⟩
    · refine ⟨fun α hα => ⟨((hD_all α).mp hα).1, fun he => KP.mem_irrefl_d K κ (he ▸ ((hD_all α).mp hα).1)⟩,
        fun α hα _ => ?_⟩
      obtain_dep ⟨β, hβκ, hp₀β⟩ := hF'Inj.1.2.2 p₀ hp₀
      by_cases hae : α = e₀
      · subst α
        exact ⟨β, ⟨hβκ, fun he => KP.mem_irrefl_d K κ (he ▸ hβκ), (eR' β e₀).mpr ⟨hβκ, he₀κ, Or.inl rfl⟩⟩,
          (hD_all β).mpr ⟨hβκ, hF'ne hp₀β⟩⟩
      · exact ⟨α, ⟨hα, fun he => KP.mem_irrefl_d K κ (he ▸ hα), hO'.refl α hα⟩, (hD_all α).mpr ⟨hα, hae⟩⟩
  obtain_dep ⟨F_κ, hF_κ, hMeet_κ⟩ := hMA R' 𝒟' ⟨e₀, he₀, fun α hα => (eR' α e₀).mpr ⟨hα, he₀κ, Or.inl rfl⟩⟩
    hO' hCcc' hSm' hDen'
  -- 5. 将 `F_κ` 推前并在 P 中向上封闭为滤子 `F`
  letₛ F := ⟪q ∈ P | ∃ α ∈ F_κ, α ≠ e₀ ∧ ∃ p, ⟨α, p⟩[_] ∈ G ∧ entry_sat_l(p, q, R)⟫ using I
  refine ⟨F, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro q hq
    exact ⟨((hF q).mp hq).1, fun he => KP.mem_irrefl_d K P (he ▸ ((hF q).mp hq).1)⟩
  · obtain_dep ⟨α₀, hα₀F, hα₀All⟩ := hMeet_κ D_all ((h𝒟' D_all).mpr (Or.inr rfl))
    obtain ⟨hα₀κ, hα₀ne⟩ := (hD_all α₀).mp hα₀All
    obtain_dep ⟨p, hpP, hα₀p⟩ := hG.2.2 α₀ hα₀κ
    exact ⟨p, (hF p).mpr ⟨hpP, α₀, hα₀F, hα₀ne, p, hα₀p, O.refl p hpP⟩⟩
  · intro q r hq hr hqr
    obtain_dep ⟨hqP, α, hαF, hαne, p, hαp, hpq⟩ := (hF q).mp hq
    exact (hF r).mpr ⟨hr, α, hαF, hαne, p, hαp, by balance [O.trans, hG.output_mem_of_pairMember]⟩
  · intro q₁ q₂ hq₁ hq₂
    obtain_dep ⟨hq₁P, α₁, hα₁F, hα₁ne, p₁, hα₁p₁, hp₁q₁⟩ := (hF q₁).mp hq₁
    obtain_dep ⟨hq₂P, α₂, hα₂F, hα₂ne, p₂, hα₂p₂, hp₂q₂⟩ := (hF q₂).mp hq₂
    obtain_dep ⟨γ, hγF, hγα₁, hγα₂⟩ := hF_κ.2.2.2 α₁ α₂ hα₁F hα₂F
    rcases ((eR' γ α₁).mp hγα₁).2.2 with rfl | ⟨hγne, _, s, p₁', hγs, hα₁p₁', hsp₁⟩
    · exact (hα₁ne rfl).elim
    · rcases ((eR' γ α₂).mp hγα₂).2.2 with rfl | ⟨_, _, s', p₂', hγs', hα₂p₂', hsp₂⟩
      · exact (hα₂ne rfl).elim
      · have := hG.1.2 γ s s' hγs hγs'; subst s'
        have := hG.1.2 α₁ p₁ p₁' hα₁p₁ hα₁p₁'; subst p₁'
        have := hG.1.2 α₂ p₂ p₂' hα₂p₂ hα₂p₂'; subst p₂'
        have hsP := hG.output_mem_of_pairMember hγs
        exact ⟨s, (hF s).mpr ⟨hsP, γ, hγF, hγne, s, hγs, O.refl s hsP⟩,
          by balance [O.trans, hG.output_mem_of_pairMember] ,
          by balance [O.trans, hG.output_mem_of_pairMember]⟩
  · intro D hDm
    obtain_dep ⟨D', _, hPD'⟩ := hΨ.2.2 D hDm
    obtain_dep ⟨α, hαF, hαD'⟩ := hMeet_κ D' ((h𝒟' D').mpr (Or.inl ((h𝒟₀ D').mpr ⟨D, hPD'⟩)))
    obtain_dep ⟨_, hαne, p, hαp, hpD⟩ := ((eΨ D D').mp hPD').2 α |>.mp hαD'
    have hpP := ((hD D hDm).1 p hpD).1
    exact ⟨p, (hF p).mpr ⟨hpP, α, hαF, hαne, p, hαp, O.refl p hpP⟩, hpD⟩

/-- 在 `ZFC` 中，`Ma_d I ω κ` 等价于仅考察载体为 `κ`、顶元为 `∅` 的情形 `Ma_carrier_d I ω κ`。 -/
theoremₛ ma_iff_carrier_l (hZFC) {ω κ} (hω) (hκ : M.IsInfiniteCardinal I ω κ) :
    Ma_d M I ω κ ↔ Ma_carrier_d M I ω κ := by
  constructor
  · intro hMA R 𝒟 ⟨e, he, _⟩ hO hC hSm hD
    obtain_dep ⟨e₀, he₀, he₀ω⟩ := hω.1.1
    have hωκ := hω.subset_limitOrdinal K (ZF.infiniteCardinal_isLimitOrdinal Z I hω (ZF.omega_cardinal_l I Z hω) hκ)
    have heq := Z.1.eq_of_same_members e e₀ (fun x => iff_of_false (he x) (he₀ x))
    exact hMA κ R 𝒟 ⟨e, heq ▸ hωκ e₀ he₀ω⟩ hO hC hSm hD
  · intro hMA P R 𝒟 ⟨p₀, hp₀⟩ O hCcc hSm hD
    have h𝒟κ : M.CardinalLessOrEqual I 𝒟 κ := not_card_le_imp_le_l I hZFC hκ.1 hSm
    letₛ A := ⟪((((𝒟 ∪ {ω} as A₁) ∪ {κ} as A₂) ∪ {P} as A₃) ∪ {R} as A₄) ∪ {p₀}⟫
    have hAκ : M.CardinalLessOrEqual I A κ := ZF.infinite_insert_l I Z hω hκ
      (ZF.infinite_insert_l I Z hω hκ (ZF.infinite_insert_l I Z hω hκ
        (ZF.infinite_insert_l I Z hω hκ (ZF.infinite_insert_l I Z hω hκ h𝒟κ hA₁) hA₂) hA₃) hA₄) hA
    have hA_mem x : M.mem x A ↔ M.mem x 𝒟 ∨ x = ω ∨ x = κ ∨ x = P ∨ x = R ∨ x = p₀ := by
      simp only [hA, hA₄, hA₃, hA₂, hA₁, or_assoc]
    obtain_dep ⟨χ, H, hχ, hωχ, hH, hAH⟩ := ZFC.h_cover_l I hZFC hω A
    have hHtr := ZF.h_transitive_l I Z hH
    have hA_sub : M.MemberSubset A H := fun x hx => hHtr A hAH x hx
    have hωH : M.mem ω H := hA_sub ω ((hA_mem ω).mpr (Or.inr (Or.inl rfl)))
    obtain_dep ⟨c, T, hModel, hMem⟩ := smdl_membership_l I Z ⟨ω, hωH⟩
    obtain_dep ⟨u, C_sk, S_sk, T_sk, D_sk, K_sk, N, hSsk, hHull, hNκ, huN, hClosed⟩ :=
      ssk_hull_bound_l I hZFC hω hκ hModel hA_sub hAκ
    obtain_dep ⟨d, S', hSubN, hElem⟩ := selem_of_skolem_l I Z hω hModel hSsk.codes hHull.2.1 huN hClosed
    have hAN : M.MemberSubset A N := fun x hx => hHull.1 x hx
    have hPN : M.mem P N := hAN P ((hA_mem P).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    have hRN : M.mem R N := hAN R ((hA_mem R).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    have hp₀N : M.mem p₀ N := hAN p₀ ((hA_mem p₀).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    -- 1. 取交偏序 `(P_N, R_N)`，大小不超过 `κ`
    letₛ P_N := ⟪x ∈ P | x ∈ N⟫
    letₛ R_N := ⟪a, b ∈ P_N | Entry_d(a, b, R)⟫ using I
    have hON : Cond_order_d M P_N R_N P_N :=
      ⟨fun a ha => (eR_N a a).mpr ⟨ha, ha, O.refl a ((hP_N a).mp ha).1⟩,
       fun a b c ha hb hc hab hbc => (eR_N a c).mpr ⟨ha, hc, O.trans a b c
         ((hP_N a).mp ha).1 ((hP_N b).mp hb).1 ((hP_N c).mp hc).1
         ((eR_N a b).mp hab).2.2 ((eR_N b c).mp hbc).2.2⟩,
       fun a _ haP => (KP.mem_irrefl_d K P_N ((eR_N a P_N).mp haP).2.1).elim⟩
    have hPN_le : M.CardinalLessOrEqual I P_N κ := by
      letₛ J := ⟪P_N ↪ N⟫ using I via (fun x hx => ((hP_N x).mp hx).2)
      balance [ZF.exists_compositionInjection, Z] via [hNκ]
    -- 2. 由初等性 `N ≺ H` 导出 `(P_N, R_N)` 继承 CCC
    have hMSrcExt := smem_ext_l I hSubN.source hMem hHtr Z.1
    have hCccN : Ccc_d M I ω P_N R_N P_N := by
      intro B hB
      apply hCcc B
      refine ⟨fun p hp => ⟨((hP_N p).mp (hB.1 p hp).1).1, fun he =>
        KP.mem_irrefl_d K P (he ▸ ((hP_N p).mp (hB.1 p hp).1).1)⟩,
        fun p q hp hq ⟨r, hr, hrq⟩ => ?_⟩
      obtain_dep ⟨hpP, hpN⟩ := (hP_N p).mp (hB.1 p hp).1
      obtain_dep ⟨hqP, hqN⟩ := (hP_N q).mp (hB.1 q hq).1
      let ρW : Env (smdl_structure_l I (R := T) hSubN.source.2.1) 4 :=
        ⟨Fin.cases ⟨q, hSubN.subset q hqN⟩ (Fin.cases ⟨p, hSubN.subset p hpN⟩
          (Fin.cases ⟨R, hSubN.subset R hRN⟩ (fun _ => ⟨P, hSubN.subset P hPN⟩))), fun _ => ⟨P, hSubN.subset P hPN⟩⟩
      let ηW : Env (smdl_structure_l I (R := S') hSubN.target.2.1) 4 :=
        ⟨Fin.cases ⟨q, hqN⟩ (Fin.cases ⟨p, hpN⟩ (Fin.cases ⟨R, hRN⟩ (fun _ => ⟨P, hPN⟩))), fun _ => ⟨P, hPN⟩⟩
      let φW : UnarySchema 4 := {
        code := closedₛ .conj (.mem .newest (.bound 4))
          (.conj (.neg (Formula.extensionalEq .newest (.bound 4)))
            (.conj (entry_m .newest (.bound 2) (.bound 3)) (entry_m .newest (.bound 1) (.bound 3)))) }
      have hφW (x' : (smdl_structure_l I (R := T) hSubN.source.2.1).Domain) : φW.denote ρW x' ↔
          M.mem x'.val P ∧ x'.val ≠ P ∧ Entry_d M x'.val p R ∧ Entry_d M x'.val q R := by
        simp only [schema_eval, φW, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
          Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hMSrcExt,
          entry_sat_l _ hMSrcExt, Definitional.Term.eval_newest, Term.eval_bound,
          smem_member_l I hSubN.source hMem, smem_entry_l I hSubN.source hMem hHtr]
        exact and_congr Iff.rfl (and_congr (not_congr ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩) Iff.rfl)
      obtain_dep ⟨r', hr'⟩ := selem_witness_l I Z hω hSubN hElem φW ρW ηW
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))
        ⟨⟨r, hHtr P (hSubN.subset P hPN) r hr.1⟩, (hφW _).mpr ⟨hr.1, hr.2.1, hr.2.2, hrq⟩⟩
      obtain_dep ⟨hr'P, _, hr'p, hr'q⟩ := (hφW _).mp hr'
      have hr'PN : M.mem r'.val P_N := (hP_N r'.val).mpr ⟨hr'P, r'.property⟩
      exact hB.2 p q hp hq ⟨r'.val, ⟨hr'PN, fun he => KP.mem_irrefl_d K P_N (he ▸ hr'PN),
        (eR_N r'.val p).mpr ⟨hr'PN, (hP_N p).mpr ⟨hpP, hpN⟩, hr'p⟩⟩,
        (eR_N r'.val q).mpr ⟨hr'PN, (hP_N q).mpr ⟨hqP, hqN⟩, hr'q⟩⟩
    -- 3. 映入截断稠密集族 `𝒟_N = { D ∩ P_N : D ∈ 𝒟 }`
    letₛ (point) Ψ := ⟪D ∈ 𝒟 ↦ E ∈ (𝒫(P_N) as PowN) | ∀ x, x ∈ E ↔ x ∈ P_N ∧ x ∈ D⟫ using I
    case value =>
      intro D _
      exact letₛ E := ⟪x ∈ P_N | x ∈ D⟫ in
        ⟨E, (hPowN E).mpr fun x hx => ((hE x).mp hx).1, hE,
          fun E₂ h₂ => Z.1.eq_of_same_members E E₂ fun x => (hE x).trans (h₂ x).symm⟩
    letₛ 𝒟_N := ⟪ranₛ(Ψ)⟫
    have hΨinto : M.IsSetFunctionFromTo I Ψ 𝒟 𝒟_N :=
      ⟨hΨ.1, hΨ.2.1, fun D hD0 => let ⟨E, _, hDE⟩ := hΨ.2.2 D hD0; ⟨E, (h𝒟_N E).mpr ⟨D, hDE⟩, hDE⟩⟩
    have hSmN : ¬ M.CardinalLessOrEqual I κ 𝒟_N :=
      letₛ e₀ := ⟪∅[M]⟫ in
      not_le_surj_extra_l hZFC hω hκ hSm hΨinto (E₀ := e₀) fun E hE =>
        let ⟨D, hDE⟩ := (h𝒟_N E).mp hE; Or.inr ⟨D, hΨ.input_mem_of_pairMember hDE, hDE⟩
    have hDenN : ∀ E, M.mem E 𝒟_N → Dense_set_d M P_N R_N P_N E := by
      intro E hE
      obtain_dep ⟨D, hDE⟩ := (h𝒟_N E).mp hE
      obtain_dep ⟨hDmem, specE⟩ := (eΨ D E).mp hDE
      refine ⟨fun x hx => ⟨(specE x |>.mp hx).1, fun he => KP.mem_irrefl_d K P_N (he ▸ (specE x |>.mp hx).1)⟩,
        fun p hp _ => ?_⟩
      obtain_dep ⟨hpP, hpN⟩ := (hP_N p).mp hp
      have hDN : M.mem D N := hAN D ((hA_mem D).mpr (Or.inl hDmem))
      obtain_dep ⟨r₀, hr₀, hr₀D⟩ := (hD D hDmem).2 p hpP (fun he => KP.mem_irrefl_d K P (he ▸ hpP))
      let ρW : Env (smdl_structure_l I (R := T) hSubN.source.2.1) 4 :=
        ⟨Fin.cases ⟨p, hSubN.subset p hpN⟩ (Fin.cases ⟨D, hSubN.subset D hDN⟩
          (Fin.cases ⟨R, hSubN.subset R hRN⟩ (fun _ => ⟨P, hSubN.subset P hPN⟩))), fun _ => ⟨P, hSubN.subset P hPN⟩⟩
      let ηW : Env (smdl_structure_l I (R := S') hSubN.target.2.1) 4 :=
        ⟨Fin.cases ⟨p, hpN⟩ (Fin.cases ⟨D, hDN⟩ (Fin.cases ⟨R, hRN⟩ (fun _ => ⟨P, hPN⟩))), fun _ => ⟨P, hPN⟩⟩
      let φW : UnarySchema 4 := {
        code := closedₛ .conj (.mem .newest (.bound 4))
          (.conj (.neg (Formula.extensionalEq .newest (.bound 4)))
            (.conj (entry_m .newest (.bound 1) (.bound 3)) (.mem .newest (.bound 2)))) }
      have hφW (x' : (smdl_structure_l I (R := T) hSubN.source.2.1).Domain) : φW.denote ρW x' ↔
          M.mem x'.val P ∧ x'.val ≠ P ∧ Entry_d M x'.val p R ∧ M.mem x'.val D := by
        simp only [schema_eval, φW, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
          Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hMSrcExt,
          entry_sat_l _ hMSrcExt, Definitional.Term.eval_newest, Term.eval_bound,
          smem_member_l I hSubN.source hMem, smem_entry_l I hSubN.source hMem hHtr]
        exact and_congr Iff.rfl (and_congr (not_congr ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩) Iff.rfl)
      obtain_dep ⟨r, hr⟩ := selem_witness_l I Z hω hSubN hElem φW ρW ηW
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))
        ⟨⟨r₀, hHtr P (hSubN.subset P hPN) r₀ hr₀.1⟩, (hφW _).mpr ⟨hr₀.1, hr₀.2.1, hr₀.2.2, hr₀D⟩⟩
      obtain_dep ⟨hrP, _, hrp, hrD⟩ := (hφW _).mp hr
      have hrPN : M.mem r.val P_N := (hP_N r.val).mpr ⟨hrP, r.property⟩
      exact ⟨r.val, ⟨hrPN, fun he => KP.mem_irrefl_d K P_N (he ▸ hrPN), (eR_N r.val p).mpr ⟨hrPN, hp, hrp⟩⟩,
        (specE r.val).mpr ⟨hrPN, hrD⟩⟩
    -- 4. 召回 `ma_carrier_retract_l` 得到 `F_N`，向上封闭成 `(P, R)` 滤子 `F`
    obtain_dep ⟨F_N, hF_N, hMeet_N⟩ := ma_carrier_retract_l hZFC hω hκ hMA ⟨p₀, (hP_N p₀).mpr ⟨hp₀, hp₀N⟩⟩
      hON hCccN hPN_le hSmN hDenN
    letₛ F := ⟪q ∈ P | ∃ p ∈ F_N, entry_sat_l(p, q, R)⟫
    refine ⟨F, ⟨fun q hq => ⟨((hF q).mp hq).1, fun he => KP.mem_irrefl_d K P (he ▸ ((hF q).mp hq).1)⟩,
      ?_, ?_, ?_⟩, fun D hDm => ?_⟩
    · obtain_dep ⟨p, hp⟩ := hF_N.2.1
      have hpP := ((hP_N p).mp (hF_N.1 p hp).1).1
      exact ⟨p, (hF p).mpr ⟨hpP, p, hp, O.refl p hpP⟩⟩
    · intro q r hq hr hqr
      obtain_dep ⟨hqP, p, hp, hpq⟩ := (hF q).mp hq
      exact (hF r).mpr ⟨hr, p, hp, by balance [O.trans, ((hP_N p).mp (hF_N.1 p hp).1).1]⟩
    · intro q₁ q₂ hq₁ hq₂
      obtain_dep ⟨hq₁P, p₁, hp₁, hp₁q₁⟩ := (hF q₁).mp hq₁
      obtain_dep ⟨hq₂P, p₂, hp₂, hp₂q₂⟩ := (hF q₂).mp hq₂
      obtain_dep ⟨r, hrF, hrp₁, hrp₂⟩ := hF_N.2.2.2 p₁ p₂ hp₁ hp₂
      have hrP := ((hP_N r).mp (hF_N.1 r hrF).1).1
      exact ⟨r, (hF r).mpr ⟨hrP, r, hrF, O.refl r hrP⟩,
        by balance [O.trans, ((hP_N p₁).mp (hF_N.1 p₁ hp₁).1).1, ((eR_N r p₁).mp hrp₁).2.2] ,
        by balance [O.trans, ((hP_N p₂).mp (hF_N.1 p₂ hp₂).1).1, ((eR_N r p₂).mp hrp₂).2.2]⟩
    · obtain_dep ⟨E, hEN, hDE⟩ := hΨinto.2.2 D hDm
      obtain_dep ⟨q, hqF, hqE⟩ := hMeet_N E hEN
      obtain_dep ⟨_, hEspec⟩ := (eΨ D E).mp hDE
      have hqP := ((hP_N q).mp (hEspec q |>.mp hqE).1).1
      exact ⟨q, (hF q).mpr ⟨hqP, q, hqF, O.refl q hqP⟩, (hEspec q |>.mp hqE).2⟩

end CarrierReduction

end YesMetaZFC.SetTheory.Pmax.Prep


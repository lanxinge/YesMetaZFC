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

theorem iso_extensional_l {E N : Structure.{u}} (e : E.Domain → N.Domain)
    (hs : Function.Surjective e) (hm : ∀ x y, E.mem x y ↔ N.mem (e x) (e y))
    (hE : Extensional E) : Extensional N where
  eq_of_same_members a b hmem := by
    obtain ⟨x, rfl⟩ := hs a
    obtain ⟨y, rfl⟩ := hs b
    congr 1
    apply hE.eq_of_same_members
    intro z
    exact (hm z x).trans ((hmem (e z)).trans (hm z y).symm)

theorem iso_kpair_l {E N : Structure.{u}} (e : E.Domain → N.Domain)
    (hi : Function.Injective e) (hs : Function.Surjective e)
    (hm : ∀ x y, E.mem x y ↔ N.mem (e x) (e y)) (p a b : E.Domain) :
    KPair_d E p a b ↔ KPair_d N (e p) (e a) (e b) := by
  have singIff (x u : E.Domain) : E.IsSingletonOf x u ↔ N.IsSingletonOf (e x) (e u) := by
    constructor
    · intro h z
      obtain ⟨w, rfl⟩ := hs z
      exact (hm w x).symm.trans ((h w).trans ⟨fun h' => congrArg e h', fun h' => hi h'⟩)
    · intro h w
      exact (hm w x).trans ((h (e w)).trans ⟨fun h' => hi h', fun h' => congrArg e h'⟩)
  have pairIff (x u v : E.Domain) : Pair_d E x u v ↔ Pair_d N (e x) (e u) (e v) := by
    constructor
    · intro h z
      obtain ⟨w, rfl⟩ := hs z
      exact (hm w x).symm.trans ((h w).trans (or_congr ⟨fun h' => congrArg e h', fun h' => hi h'⟩
        ⟨fun h' => congrArg e h', fun h' => hi h'⟩))
    · intro h w
      exact (hm w x).trans ((h (e w)).trans (or_congr ⟨fun h' => hi h', fun h' => congrArg e h'⟩
        ⟨fun h' => hi h', fun h' => congrArg e h'⟩))
  constructor
  · rintro ⟨s, t, h1, h2, h3⟩
    exact ⟨e s, e t, (singIff s a).mp h1, (pairIff t a b).mp h2, (pairIff p s t).mp h3⟩
  · rintro ⟨s', t', h1, h2, h3⟩
    obtain ⟨s, rfl⟩ := hs s'
    obtain ⟨t, rfl⟩ := hs t'
    exact ⟨s, t, (singIff s a).mpr h1, (pairIff t a b).mpr h2, (pairIff p s t).mpr h3⟩

theorem iso_entry_l {E N : Structure.{u}} (e : E.Domain → N.Domain)
    (hi : Function.Injective e) (hs : Function.Surjective e)
    (hm : ∀ x y, E.mem x y ↔ N.mem (e x) (e y)) (a b R : E.Domain) :
    Entry_d E a b R ↔ Entry_d N (e a) (e b) (e R) := by
  constructor
  · rintro ⟨p, hp, hpR⟩
    exact ⟨e p, (iso_kpair_l e hi hs hm p a b).mp hp, (hm p R).mp hpR⟩
  · rintro ⟨p', hp', hpR'⟩
    obtain ⟨p, rfl⟩ := hs p'
    exact ⟨p, (iso_kpair_l e hi hs hm p a b).mpr hp', (hm p R).mpr hpR'⟩

private theorem iso_kpair_code_l {E : Structure.{u}} (hExt : Extensional E)
    (I : kpair_convention_l.Interpretation E) (p a b : E.Domain) :
    I.Codes p a b ↔ KPair_d E p a b := by
  let ρ : Env E 3 := ((⟨fun _ => p, fun _ => p⟩ : Env E 1).push a).push b
  have h1 := I.satisfies_code_iff ρ (.bound 2) (.bound 1) .newest
  have h2 := kpair_sat_l E hExt ρ (.bound 2) (.bound 1) .newest
  exact h1.symm.trans h2

private theorem iso_card_le_l {E N : Structure.{u}} (hEE : Extensional E) (hEN : Extensional N)
    (I_E : kpair_convention_l.Interpretation E) (I_N : kpair_convention_l.Interpretation N)
    (e : E.Domain → N.Domain) (hi : Function.Injective e) (hs : Function.Surjective e)
    (hm : ∀ x y, E.mem x y ↔ N.mem (e x) (e y)) (X Y : E.Domain) :
    E.CardinalLessOrEqual I_E X Y ↔ N.CardinalLessOrEqual I_N (e X) (e Y) := by
  have pm (F x y : E.Domain) : E.PairMember I_E x y F ↔ N.PairMember I_N (e x) (e y) (e F) := by
    constructor
    · rintro ⟨p, hC, hp⟩
      exact ⟨e p, (iso_kpair_code_l hEN I_N (e p) (e x) (e y)).mpr
        ((iso_kpair_l e hi hs hm p x y).mp ((iso_kpair_code_l hEE I_E p x y).mp hC)), (hm p F).mp hp⟩
    · rintro ⟨p', hC, hp⟩
      obtain ⟨p, rfl⟩ := hs p'
      exact ⟨p, (iso_kpair_code_l hEE I_E p x y).mpr
        ((iso_kpair_l e hi hs hm p x y).mpr ((iso_kpair_code_l hEN I_N (e p) (e x) (e y)).mp hC)), (hm p F).mpr hp⟩
  have inj (F : E.Domain) :
      E.IsSetInjectionFromTo I_E F X Y ↔ N.IsSetInjectionFromTo I_N (e F) (e X) (e Y) := by
    constructor
    · rintro ⟨⟨⟨hRel, hFun⟩, hDom, hTgt⟩, hInj⟩
      refine ⟨⟨⟨fun p' hp' => ?_, fun a' b' c' hab hac => ?_⟩, fun a' => ?_, fun a' ha' => ?_⟩,
        fun a' b' c' hac hbc => ?_⟩
      · obtain ⟨p, rfl⟩ := hs p'
        obtain_dep ⟨a, b, hC⟩ := hRel p ((hm p F).mpr hp')
        exact ⟨e a, e b, (iso_kpair_code_l hEN I_N (e p) (e a) (e b)).mpr
          ((iso_kpair_l e hi hs hm p a b).mp ((iso_kpair_code_l hEE I_E p a b).mp hC))⟩
      · obtain ⟨a, rfl⟩ := hs a'; obtain ⟨b, rfl⟩ := hs b'; obtain ⟨c, rfl⟩ := hs c'
        exact congrArg e (hFun a b c ((pm F a b).mpr hab) ((pm F a c).mpr hac))
      · obtain ⟨a, rfl⟩ := hs a'
        constructor
        · intro ha
          obtain_dep ⟨b, hb⟩ := (hDom a).mp ((hm a X).mpr ha)
          exact ⟨e b, (pm F a b).mp hb⟩
        · rintro ⟨b', hb'⟩
          obtain ⟨b, rfl⟩ := hs b'
          exact (hm a X).mp ((hDom a).mpr ⟨b, (pm F a b).mpr hb'⟩)
      · obtain ⟨a, rfl⟩ := hs a'
        obtain_dep ⟨b, hb, hab⟩ := hTgt a ((hm a X).mpr ha')
        exact ⟨e b, (hm b Y).mp hb, (pm F a b).mp hab⟩
      · obtain ⟨a, rfl⟩ := hs a'; obtain ⟨b, rfl⟩ := hs b'; obtain ⟨c, rfl⟩ := hs c'
        exact congrArg e (hInj a b c ((pm F a c).mpr hac) ((pm F b c).mpr hbc))
    · rintro ⟨⟨⟨hRel, hFun⟩, hDom, hTgt⟩, hInj⟩
      refine ⟨⟨⟨fun p hp => ?_, fun a b c hab hac => ?_⟩, fun a => ?_, fun a ha => ?_⟩,
        fun a b c hac hbc => ?_⟩
      · obtain_dep ⟨a', b', hC⟩ := hRel (e p) ((hm p F).mp hp)
        obtain ⟨a, rfl⟩ := hs a'; obtain ⟨b, rfl⟩ := hs b'
        exact ⟨a, b, (iso_kpair_code_l hEE I_E p a b).mpr
          ((iso_kpair_l e hi hs hm p a b).mpr ((iso_kpair_code_l hEN I_N (e p) (e a) (e b)).mp hC))⟩
      · exact hi (hFun (e a) (e b) (e c) ((pm F a b).mp hab) ((pm F a c).mp hac))
      · constructor
        · intro ha
          obtain_dep ⟨b', hb'⟩ := (hDom (e a)).mp ((hm a X).mp ha)
          obtain ⟨b, rfl⟩ := hs b'
          exact ⟨b, (pm F a b).mpr hb'⟩
        · rintro ⟨b, hb⟩
          exact (hm a X).mpr ((hDom (e a)).mpr ⟨e b, (pm F a b).mp hb⟩)
      · obtain_dep ⟨b', hb', hab'⟩ := hTgt (e a) ((hm a X).mp ha)
        obtain ⟨b, rfl⟩ := hs b'
        exact ⟨b, (hm b Y).mpr hb', (pm F a b).mpr hab'⟩
      · exact hi (hInj (e a) (e b) (e c) ((pm F a c).mp hac) ((pm F b c).mp hbc))
  exact ⟨fun ⟨F, hF⟩ => ⟨e F, (inj F).mp hF⟩, fun ⟨F', hF'⟩ =>
    let ⟨F, hFe⟩ := hs F'; ⟨F, (inj F).mpr (hFe ▸ hF')⟩⟩

/-- Martin 公理 `Ma_d` 在任意结构 `∈`-同构双射下不变。 -/
theorem ma_iso_l {E N : Structure.{u}} (hEE : Extensional E) (hEN : Extensional N)
    (I_E : kpair_convention_l.Interpretation E) (I_N : kpair_convention_l.Interpretation N)
    (e : E.Domain → N.Domain) (hi : Function.Injective e) (hs : Function.Surjective e)
    (hm : ∀ x y, E.mem x y ↔ N.mem (e x) (e y)) {ω κ : E.Domain} :
    Ma_d E I_E ω κ → Ma_d N I_N (e ω) (e κ) := by
  have condIff (P R : E.Domain) : Cond_order_d E P R P ↔ Cond_order_d N (e P) (e R) (e P) := by
    constructor
    · intro hO
      refine ⟨fun x hx => ?_, fun x y z hx hy hz hxy hyz => ?_, fun x hx hxz => ?_⟩
      · obtain ⟨a, rfl⟩ := hs x
        exact (iso_entry_l e hi hs hm a a R).mp (hO.refl a ((hm a P).mpr hx))
      · obtain ⟨a, rfl⟩ := hs x; obtain ⟨b, rfl⟩ := hs y; obtain ⟨c, rfl⟩ := hs z
        exact (iso_entry_l e hi hs hm a c R).mp (hO.trans a b c ((hm a P).mpr hx) ((hm b P).mpr hy)
          ((hm c P).mpr hz) ((iso_entry_l e hi hs hm a b R).mpr hxy) ((iso_entry_l e hi hs hm b c R).mpr hyz))
      · obtain ⟨a, rfl⟩ := hs x
        exact congrArg e (hO.zero a ((hm a P).mpr hx) ((iso_entry_l e hi hs hm a P R).mpr hxz))
    · intro hO
      refine ⟨fun a ha => ?_, fun a b c ha hb hc hab hbc => ?_, fun a ha hap => ?_⟩
      · exact (iso_entry_l e hi hs hm a a R).mpr (hO.refl (e a) ((hm a P).mp ha))
      · exact (iso_entry_l e hi hs hm a c R).mpr (hO.trans (e a) (e b) (e c) ((hm a P).mp ha)
          ((hm b P).mp hb) ((hm c P).mp hc) ((iso_entry_l e hi hs hm a b R).mp hab)
          ((iso_entry_l e hi hs hm b c R).mp hbc))
      · exact hi (hO.zero (e a) ((hm a P).mp ha) ((iso_entry_l e hi hs hm a P R).mp hap))
  have belowIff (P R a b : E.Domain) : Below_d E P R P a b ↔ Below_d N (e P) (e R) (e P) (e a) (e b) := by
    simp only [Below_d, hm a P, hi.eq_iff, iso_entry_l e hi hs hm a b R]
  have cmpIff (P R a b : E.Domain) : Cmp_d E P R P a b ↔ Cmp_d N (e P) (e R) (e P) (e a) (e b) := by
    constructor
    · rintro ⟨r, hr, hrb⟩
      exact ⟨e r, (belowIff P R r a).mp hr, (iso_entry_l e hi hs hm r b R).mp hrb⟩
    · rintro ⟨r', hr', hrb'⟩
      obtain ⟨r, rfl⟩ := hs r'
      exact ⟨r, (belowIff P R r a).mpr hr', (iso_entry_l e hi hs hm r b R).mpr hrb'⟩
  have antiIff (P R A : E.Domain) : Antichain_d E P R P A ↔ Antichain_d N (e P) (e R) (e P) (e A) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun x hx => ?_, fun x y hx hy hcmp => ?_⟩
      · obtain ⟨a, rfl⟩ := hs x
        exact ⟨(hm a P).mp (h1 a ((hm a A).mpr hx)).1, fun he => (h1 a ((hm a A).mpr hx)).2 (hi he)⟩
      · obtain ⟨a, rfl⟩ := hs x; obtain ⟨b, rfl⟩ := hs y
        exact congrArg e (h2 a b ((hm a A).mpr hx) ((hm b A).mpr hy) ((cmpIff P R a b).mpr hcmp))
    · rintro ⟨h1, h2⟩
      refine ⟨fun a ha => ?_, fun a b ha hb hcmp => ?_⟩
      · exact ⟨(hm a P).mpr (h1 (e a) ((hm a A).mp ha)).1, fun he => (h1 (e a) ((hm a A).mp ha)).2 (congrArg e he)⟩
      · exact hi (h2 (e a) (e b) ((hm a A).mp ha) ((hm b A).mp hb) ((cmpIff P R a b).mp hcmp))
  have cccIff (P R : E.Domain) : Ccc_d E I_E ω P R P ↔ Ccc_d N I_N (e ω) (e P) (e R) (e P) := by
    constructor
    · intro hc A' hA'
      obtain ⟨A, rfl⟩ := hs A'
      exact (iso_card_le_l hEE hEN I_E I_N e hi hs hm A ω).mp (hc A ((antiIff P R A).mpr hA'))
    · intro hc A hA
      exact (iso_card_le_l hEE hEN I_E I_N e hi hs hm A ω).mpr (hc (e A) ((antiIff P R A).mp hA))
  have denseIff (P R D : E.Domain) : Dense_set_d E P R P D ↔ Dense_set_d N (e P) (e R) (e P) (e D) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun x hx => ?_, fun x hx hne => ?_⟩
      · obtain ⟨a, rfl⟩ := hs x
        exact ⟨(hm a P).mp (h1 a ((hm a D).mpr hx)).1, fun he => (h1 a ((hm a D).mpr hx)).2 (hi he)⟩
      · obtain ⟨a, rfl⟩ := hs x
        obtain_dep ⟨b, hb, hbD⟩ := h2 a ((hm a P).mpr hx) (fun he => hne (congrArg e he))
        exact ⟨e b, (belowIff P R b a).mp hb, (hm b D).mp hbD⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun a ha => ?_, fun a ha hne => ?_⟩
      · exact ⟨(hm a P).mpr (h1 (e a) ((hm a D).mp ha)).1, fun he => (h1 (e a) ((hm a D).mp ha)).2 (congrArg e he)⟩
      · obtain_dep ⟨b', hb', hbD'⟩ := h2 (e a) ((hm a P).mp ha) (fun he => hne (hi he))
        obtain ⟨b, rfl⟩ := hs b'
        exact ⟨b, (belowIff P R b a).mpr hb', (hm b D).mpr hbD'⟩
  have filtIff (P R F : E.Domain) : Poset_filter_d E P R P F ↔ Poset_filter_d N (e P) (e R) (e P) (e F) := by
    constructor
    · rintro ⟨h1, ⟨q, hq⟩, h3, h4⟩
      refine ⟨fun x hx => ?_, ⟨e q, (hm q F).mp hq⟩, fun x y hx hy hxy => ?_, fun x y hx hy => ?_⟩
      · obtain ⟨a, rfl⟩ := hs x
        exact ⟨(hm a P).mp (h1 a ((hm a F).mpr hx)).1, fun he => (h1 a ((hm a F).mpr hx)).2 (hi he)⟩
      · obtain ⟨a, rfl⟩ := hs x; obtain ⟨b, rfl⟩ := hs y
        exact (hm b F).mp (h3 a b ((hm a F).mpr hx) ((hm b P).mpr hy) ((iso_entry_l e hi hs hm a b R).mpr hxy))
      · obtain ⟨a, rfl⟩ := hs x; obtain ⟨b, rfl⟩ := hs y
        obtain_dep ⟨c, hcF, hca, hcb⟩ := h4 a b ((hm a F).mpr hx) ((hm b F).mpr hy)
        exact ⟨e c, (hm c F).mp hcF, (iso_entry_l e hi hs hm c a R).mp hca, (iso_entry_l e hi hs hm c b R).mp hcb⟩
    · rintro ⟨h1, ⟨q', hq'⟩, h3, h4⟩
      obtain ⟨q, rfl⟩ := hs q'
      refine ⟨fun a ha => ?_, ⟨q, (hm q F).mpr hq'⟩, fun a b ha hb hab => ?_, fun a b ha hb => ?_⟩
      · exact ⟨(hm a P).mpr (h1 (e a) ((hm a F).mp ha)).1, fun he => (h1 (e a) ((hm a F).mp ha)).2 (congrArg e he)⟩
      · exact (hm b F).mpr (h3 (e a) (e b) ((hm a F).mp ha) ((hm b P).mp hb) ((iso_entry_l e hi hs hm a b R).mp hab))
      · obtain_dep ⟨c', hcF', hca', hcb'⟩ := h4 (e a) (e b) ((hm a F).mp ha) ((hm b F).mp hb)
        obtain ⟨c, rfl⟩ := hs c'
        exact ⟨c, (hm c F).mpr hcF', (iso_entry_l e hi hs hm c a R).mpr hca', (iso_entry_l e hi hs hm c b R).mpr hcb'⟩
  intro hMA P' R' 𝒟' ⟨p', hp'⟩ hO' hC' hSm' hD'
  obtain ⟨P, rfl⟩ := hs P'; obtain ⟨R, rfl⟩ := hs R'; obtain ⟨𝒟, rfl⟩ := hs 𝒟'
  obtain ⟨p, rfl⟩ := hs p'
  have hD : ∀ D, E.mem D 𝒟 → Dense_set_d E P R P D := fun D hD0 =>
    (denseIff P R D).mpr (hD' (e D) ((hm D 𝒟).mp hD0))
  obtain_dep ⟨F, hF, hMeet⟩ := hMA P R 𝒟 ⟨p, (hm p P).mpr hp'⟩ ((condIff P R).mpr hO')
    ((cccIff P R).mpr hC') (fun hc => hSm' ((iso_card_le_l hEE hEN I_E I_N e hi hs hm κ 𝒟).mp hc)) hD
  refine ⟨e F, (filtIff P R F).mp hF, fun D' hD0' => ?_⟩
  obtain ⟨D, rfl⟩ := hs D'
  obtain_dep ⟨q, hqF, hqD⟩ := hMeet D ((hm D 𝒟).mpr hD0')
  exact ⟨e q, (hm q F).mp hqF, (hm q D).mp hqD⟩

end Isomorphism

section CarrierReduction

variable {M : Structure.{u}}

/-- 极限序数在后继运算下封闭。 -/
theorem succ_mem_limit_l (hZF : M.Models ZF) {κ α s}
    (hκ : M.IsLimitOrdinal κ) (hα : M.mem α κ) (hs : M.SuccessorOf s α) : M.mem s κ := by
  obtain_dep ⟨β, hβκ, hαβ⟩ := hκ.2.2 α hα
  have hβord := hκ.1.mem hβκ
  have hsord := KP.successor_isOrdinal (ZF.modelsKP hZF) (hκ.1.mem hα) hs
  rcases Structure.IsOrdinal.trichotomy hZF.1 hsord hβord
      (KP.difference_exists_d (ZF.modelsKP hZF)) (KP.intersection_exists_d (ZF.modelsKP hZF) s β) with
    heq | hsβ | hβs
  · exact (hZF.1.eq_of_same_members s β heq).symm ▸ hβκ
  · exact hκ.1.transitive β hβκ s hsβ
  · rcases (hs β).mp hβs with hβα | hre
    · exact False.elim (hβord.wellOrder.linear.irrefl β (hβord.transitive α hαβ β hβα)
        (hβord.transitive α hαβ β hβα))
    · exact False.elim (hβord.wellOrder.linear.irrefl α hαβ ((hZF.1.eq_of_same_members β α hre) ▸ hαβ))

/-- 在 `ZFC` 中，任何不大于等于基数 `κ` 的集合均可单射回 `κ`。 -/
theorem not_card_le_imp_le_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (hZFC : M.Models ZFC) {κ X : M.Domain} (hκ : M.IsCardinal I κ)
    (hnot : ¬ M.CardinalLessOrEqual I κ X) : M.CardinalLessOrEqual I X κ := by
  let hZF := ZFC.models_zf_l hZFC
  obtain_dep ⟨δ, E, hδ, hE, hSurj⟩ := ZFC.ordinal_enum_l hZFC I X
  -- 对每个 x ∈ X，选取其在 E 下的 ∈-极小原像 α ∈ δ
  let ρ : Env M 2 := (⟨fun _ => δ, fun _ => δ⟩ : Env M 1).push E
  let φ : BinarySchema 2 := {
    code := closedₛ .conj (.mem .newest (.bound 3))
      (.conj (Formula.orderedPairMem 𝒞 .newest (.bound 1) (.bound 2))
        (Formula.forallMem .newest (.neg (Formula.orderedPairMem 𝒞 .newest (.bound 2) (.bound 3))))) }
  have hφ x α : φ.denote ρ x α ↔
      M.mem α δ ∧ M.PairMember I α x E ∧ ∀ β, M.mem β α → ¬ M.PairMember I β x E := by
    simp only [schema_eval, φ, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_forallMem_iff, Formula.satisfies_neg_iff]
    rfl
  obtain_dep ⟨J, hJ⟩ := ZF.exists_setInjectionFromTo_of_denote hZF I φ ρ (source := X) (target := δ)
    (fun x hx => by
      let ψ : UnarySchema 2 := { code := closedₛ Formula.orderedPairMem 𝒞 .newest (.bound 2) (.bound 1) }
      obtain_dep ⟨S, hS⟩ := ZF.separation_exists_d hZF ψ ((⟨fun _ => x, fun _ => x⟩ : Env M 1).push E) δ
      have hS_iff α : M.mem α S ↔ M.mem α δ ∧ M.PairMember I α x E := by
        refine (hS α).trans (and_congr_right fun _ => ?_)
        simp only [schema_read, ψ, Formula.satisfies_orderedPairMem_iff I]
        rfl
      obtain_dep ⟨ξ, hξδ, hξE⟩ := hSurj x hx
      obtain_dep ⟨α, hαS, hmin⟩ := hδ.wellOrder.least S (fun a ha => ((hS_iff a).mp ha).1) ⟨ξ, (hS_iff ξ).mpr ⟨hξδ, hξE⟩⟩
      obtain ⟨hαδ, hαE⟩ := (hS_iff α).mp hαS
      exact ⟨α, (hφ x α).mpr ⟨hαδ, hαE, fun β hβα hβE => by
        have hβδ := hδ.transitive α hαδ β hβα
        rcases hmin β ((hS_iff β).mpr ⟨hβδ, hβE⟩) with hsame | hlt
        · exact hδ.wellOrder.linear.irrefl β hβδ ((hZF.1.eq_of_same_members α β hsame) ▸ hβα)
        · exact hδ.wellOrder.linear.irrefl α hαδ (hδ.wellOrder.linear.trans α hαδ β hβδ α hαδ hlt hβα)⟩⟩)
    (fun x _ α₁ α₂ h₁ h₂ => by
      obtain_dep ⟨h1δ, h1E, hm1⟩ := (hφ x α₁).mp h₁
      obtain_dep ⟨h2δ, h2E, hm2⟩ := (hφ x α₂).mp h₂
      rcases hδ.wellOrder.linear.compare α₁ h1δ α₂ h2δ with heq | h12 | h21
      · exact hZF.1.eq_of_same_members α₁ α₂ heq
      · exact False.elim (hm2 α₁ h12 h1E)
      · exact False.elim (hm1 α₂ h21 h2E))
    (fun x α _ h => ((hφ x α).mp h).1)
    (fun x y α _ _ hx hy => hE.1.2 α x y ((hφ x α).mp hx).2.1 ((hφ y α).mp hy).2.1)
  obtain_dep ⟨μ, H, hμ, hBij⟩ := ZF.bounded_cardinal_l I hZF hδ ⟨J, hJ⟩
  rcases Structure.IsOrdinal.trichotomy hZF.1 hμ.1 hκ.1
      (KP.difference_exists_d (ZF.modelsKP hZF)) (KP.intersection_exists_d (ZF.modelsKP hZF) μ κ) with
    heq | hμκ | hκμ
  · obtain_dep ⟨H', hH'⟩ := (show M.Equinumerous I μ X from ⟨H, hBij⟩).symm hZF I
    have heq' := hZF.1.eq_of_same_members μ κ heq
    subst κ
    exact ⟨H', hH'.1⟩
  · have hμsub : M.MemberSubset μ κ := hκ.1.transitive μ hμκ
    obtain_dep ⟨H', hH'⟩ := (show M.Equinumerous I μ X from ⟨H, hBij⟩).symm hZF I
    obtain_dep ⟨K, hK⟩ := ZF.exists_inclusionInjection hZF I hμsub
    exact ZF.exists_compositionInjection hZF I hH'.1 hK
  · obtain_dep ⟨K, hK⟩ := ZF.exists_inclusionInjection hZF I (hμ.1.transitive κ hκμ)
    exact False.elim (hnot (ZF.exists_compositionInjection hZF I hK hBij.1))

/-- 若从 `X` 出发的映射至多漏掉一个额外元素 `E₀` 就覆盖 `Y`，且 `κ ≰ X`，则 `κ ≰ Y`。 -/
private theorem not_le_surj_extra_l (hZFC : M.Models ZFC) {ω κ X Y Ψ E₀ : M.Domain}
    (hω : M.IsOmega ω) (hκ : M.IsInfiniteCardinal (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ)
    (hSm : ¬ M.CardinalLessOrEqual (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ X)
    (hΨ : M.IsSetFunctionFromTo (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) Ψ X Y)
    (hCov : ∀ y, M.mem y Y → y = E₀ ∨ ∃ x, M.mem x X ∧ M.PairMember (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) x y Ψ) :
    ¬ M.CardinalLessOrEqual (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ Y := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  have hκLim := ZF.infiniteCardinal_isLimitOrdinal hZF I hω (ZF.omega_cardinal_l I hZF hω) hκ
  rintro ⟨J, hJ⟩
  -- 先消去可能撞上 E₀ 的单一原像 α₀：用平移把 κ 避开 α₀ 单射进 Y \ {E₀}
  have hAvoid : ∃ J', M.IsSetInjectionFromTo I J' κ Y ∧ ∀ α, ¬ M.PairMember I α E₀ J' := by
    by_cases hHit : ∃ α₀, M.mem α₀ κ ∧ M.PairMember I α₀ E₀ J
    · obtain_dep ⟨α₀, hα₀κ, hα₀E⟩ := hHit
      let ρS : Env M 1 := ⟨fun _ => α₀, fun _ => α₀⟩
      let φS : BinarySchema 1 := {
        code := closedₛ .disj (.conj (.mem (.bound 1) (.bound 2)) (Formula.extensionalEq .newest (.bound 1)))
          (.conj (.neg (.mem (.bound 1) (.bound 2))) (Formula.isSuccessor .newest (.bound 1))) }
      have hφS α β : φS.denote ρS α β ↔
          (M.mem α α₀ ∧ β = α) ∨ (¬ M.mem α α₀ ∧ M.SuccessorOf β α) := by
        simp only [schema_eval, φS, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
          Formula.satisfies_mem_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
          Formula.satisfies_neg_iff, Formula.satisfies_isSuccessor_iff,
          Definitional.Term.eval_newest, Term.eval_bound]
        rfl
      obtain_dep ⟨S, hSFn, hS⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φS ρS (source := κ) (target := κ)
        (fun α _ => by
          by_cases h : M.mem α α₀
          · exact ⟨α, (hφS α α).mpr (Or.inl ⟨h, rfl⟩)⟩
          · obtain ⟨β, hβ⟩ := KP.exists_successor hKP α
            exact ⟨β, (hφS α β).mpr (Or.inr ⟨h, hβ⟩)⟩)
        (fun α _ β₁ β₂ h1 h2 => by
          rcases (hφS α β₁).mp h1 with h1 | h1 <;> rcases (hφS α β₂).mp h2 with h2 | h2
          · exact h1.2.trans h2.2.symm
          · exact False.elim (h2.1 h1.1)
          · exact False.elim (h1.1 h2.1)
          · exact h1.2.eq hZF.1 h2.2)
        (fun α β hα h => by
          rcases (hφS α β).mp h with ⟨_, rfl⟩ | ⟨_, hs⟩
          · exact hα
          · exact succ_mem_limit_l hZF hκLim hα hs)
      have hSInj : M.IsSetInjectionFromTo I S κ κ := by
        refine ⟨hSFn, fun α₁ α₂ β h1 h2 => ?_⟩
        obtain ⟨hα₁, h1'⟩ := (hS α₁ β).mp h1
        obtain ⟨hα₂, h2'⟩ := (hS α₂ β).mp h2
        rcases (hφS α₁ β).mp h1' with ⟨hm1, hβ1⟩ | ⟨hm1, hs1⟩ <;>
          rcases (hφS α₂ β).mp h2' with ⟨hm2, hβ2⟩ | ⟨hm2, hs2⟩
        · exact hβ1.symm.trans hβ2
        · have h2β : M.mem α₂ β := (hs2 α₂).mpr (Or.inr fun _ => Iff.rfl)
          exact False.elim (hm2 ((hκLim.1.mem hα₀κ).transitive α₁ hm1 α₂ (hβ1 ▸ h2β)))
        · have h1β : M.mem α₁ β := (hs1 α₁).mpr (Or.inr fun _ => Iff.rfl)
          exact False.elim (hm1 ((hκLim.1.mem hα₀κ).transitive α₂ hm2 α₁ (hβ2 ▸ h1β)))
        · have h1s : M.mem α₁ β := (hs1 α₁).mpr (Or.inr fun _ => Iff.rfl)
          have h2s : M.mem α₂ β := (hs2 α₂).mpr (Or.inr fun _ => Iff.rfl)
          rcases (hs2 α₁).mp h1s with h12 | hsame
          · rcases (hs1 α₂).mp h2s with h21 | hsame'
            · exact False.elim (hκLim.1.wellOrder.linear.irrefl α₁ hα₁
                (hκLim.1.wellOrder.linear.trans α₁ hα₁ α₂ hα₂ α₁ hα₁ h12 h21))
            · exact hZF.1.eq_of_same_members α₁ α₂ (fun z => (hsame' z).symm)
          · exact hZF.1.eq_of_same_members α₁ α₂ hsame
      have hSne α β (hab : M.PairMember I α β S) : β ≠ α₀ := by
        intro heq
        subst β
        obtain ⟨hα, h1⟩ := (hS α α₀).mp hab
        rcases (hφS α α₀).mp h1 with ⟨hm, hEq⟩ | ⟨hm, hs⟩
        · exact hκLim.1.wellOrder.linear.irrefl α hα (hEq ▸ hm)
        · exact hm ((hs α).mpr (Or.inr fun _ => Iff.rfl))
      obtain_dep ⟨J', hJ'Fn, hJ'⟩ := ZF.exists_compositionFunction hZF I hSInj.1 hJ.1
      refine ⟨J', ⟨hJ'Fn, fun α₁ α₂ y h1 h2 => ?_⟩, fun α hα => ?_⟩
      · obtain_dep ⟨_, β₁, hb1, hy1⟩ := (hJ' α₁ y).mp h1
        obtain_dep ⟨_, β₂, hb2, hy2⟩ := (hJ' α₂ y).mp h2
        have he := hJ.2 β₁ β₂ y hy1 hy2
        subst β₂
        exact hSInj.2 α₁ α₂ β₁ hb1 hb2
      · obtain_dep ⟨_, β, hb, hy⟩ := (hJ' α E₀).mp hα
        exact hSne α β hb (hJ.2 β α₀ E₀ hy hα₀E)
    · exact ⟨J, hJ, fun α hα => hHit ⟨α, hJ.1.input_mem_of_pairMember hα, hα⟩⟩
  obtain_dep ⟨J', hJ', hAvoidE⟩ := hAvoid
  obtain_dep ⟨C_X, hCX⟩ := ZFC.selector_l hZFC I X
  let ρF : Env M 4 := (((⟨fun _ => J', fun _ => J'⟩ : Env M 1).push Ψ).push C_X).push X
  let φF : BinarySchema 4 := {
    code := closedₛ .existsE (.existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 3) (.bound 1) (.bound 7))
      (.conj (.forallE (.iff (.mem .newest (.bound 1)) (.conj (.mem .newest (.bound 5))
        (Formula.orderedPairMem kpair_convention_l .newest (.bound 2) (.bound 7)))))
        (.conj (.mem (.bound 2) .newest) (Formula.orderedPairMem kpair_convention_l .newest (.bound 2) (.bound 5)))))) }
  have hφF α x : φF.denote ρF α x ↔ ∃ y S, M.PairMember I α y J' ∧
      (∀ u, M.mem u S ↔ M.mem u X ∧ M.PairMember I u y Ψ) ∧ M.mem x S ∧ M.PairMember I S x C_X := by
    simp only [schema_eval, φF, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff, Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  apply hSm
  refine ZF.exists_setInjectionFromTo_of_denote hZF I φF ρF (source := κ) (target := X)
    (fun α hα => by
      obtain_dep ⟨y, hyY, hαy⟩ := hJ'.1.2.2 α hα
      have hyne : y ≠ E₀ := fun he => hAvoidE α (he ▸ hαy)
      let ψS : UnarySchema 2 := { code := closedₛ Formula.orderedPairMem kpair_convention_l .newest (.bound 2) (.bound 1) }
      obtain_dep ⟨S, hS⟩ := ZF.separation_exists_d hZF ψS ((⟨fun _ => y, fun _ => y⟩ : Env M 1).push Ψ) X
      have hS_iff u : M.mem u S ↔ M.mem u X ∧ M.PairMember I u y Ψ := by
        refine (hS u).trans (and_congr_right fun _ => ?_)
        simp only [schema_read, ψS, Formula.satisfies_orderedPairMem_iff I]
        rfl
      obtain_dep ⟨x₀, hx₀X, hx₀Ψ⟩ := (hCov y hyY).resolve_left hyne
      obtain_dep ⟨x, hxS, hxC, _⟩ := hCX S (fun u hu => ((hS_iff u).mp hu).1) ⟨x₀, (hS_iff x₀).mpr ⟨hx₀X, hx₀Ψ⟩⟩
      exact ⟨x, (hφF α x).mpr ⟨y, S, hαy, hS_iff, hxS, hxC⟩⟩)
    (fun α _ x₁ x₂ h1 h2 => by
      obtain_dep ⟨y₁, S₁, hy1, hS1, hx1S, hx1⟩ := (hφF α x₁).mp h1
      obtain_dep ⟨y₂, S₂, hy2, hS2, hx2S, hx2⟩ := (hφF α x₂).mp h2
      have rfl_y := hJ'.1.1.2 α y₁ y₂ hy1 hy2
      subst y₂
      have rfl_S := hZF.1.eq_of_same_members S₁ S₂ (fun u => (hS1 u).trans (hS2 u).symm)
      subst S₂
      obtain ⟨x₀, hx₀⟩ := (hCov y₁ (hJ'.1.output_mem_of_pairMember hy1)).resolve_left
        (fun he => hAvoidE α (he ▸ hy1))
      obtain_dep ⟨x, _, _, hUniq⟩ := hCX S₁ (fun u hu => ((hS1 u).mp hu).1) ⟨x₀, (hS1 x₀).mpr hx₀⟩
      exact (hUniq x₁ hx1S hx1).trans (hUniq x₂ hx2S hx2).symm)
    (fun α x _ h => by
      obtain_dep ⟨_, _, _, hS, hxS, _⟩ := (hφF α x).mp h
      exact ((hS x).mp hxS).1)
    (fun α₁ α₂ x _ _ h1 h2 => by
      obtain_dep ⟨y₁, _, hy1, hS1, hx1S, _⟩ := (hφF α₁ x).mp h1
      obtain_dep ⟨y₂, _, hy2, hS2, hx2S, _⟩ := (hφF α₂ x).mp h2
      have heq_y := hΨ.1.2 x y₁ y₂ ((hS1 x).mp hx1S).2 ((hS2 x).mp hx2S).2
      subst y₂
      exact hJ'.2 α₁ α₂ y₁ hy1 hy2)

/-- 将大小 `≤ κ` 的非空 CCC 偏序缩回载体 `κ`（顶元为 `∅`），将 `Ma_carrier_d` 的滤子回传给原偏序。 -/
theorem ma_carrier_retract_l (hZFC : M.Models ZFC) {ω κ P R 𝒟 : M.Domain}
    (hω : M.IsOmega ω) (hκ : M.IsInfiniteCardinal (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ)
    (hMA : Ma_carrier_d M (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ)
    (hne : ∃ p, M.mem p P) (O : Cond_order_d M P R P)
    (hCcc : Ccc_d M (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω P R P)
    (hLe : M.CardinalLessOrEqual (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) P κ)
    (hSm : ¬ M.CardinalLessOrEqual (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ 𝒟)
    (hD : ∀ D, M.mem D 𝒟 → Dense_set_d M P R P D) :
    ∃ F, Poset_filter_d M P R P F ∧ ∀ D, M.mem D 𝒟 → ∃ q, M.mem q F ∧ M.mem q D := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨e₀, he₀⟩ := KP.exists_empty hKP
  have hκLim := ZF.infiniteCardinal_isLimitOrdinal hZF I hω (ZF.omega_cardinal_l I hZF hω) hκ
  have hωκ := hω.subset_limitOrdinal hKP hκLim
  have he₀κ : M.mem e₀ κ := by
    obtain_dep ⟨e', he', he'ω⟩ := hω.1.1
    exact (hZF.1.eq_of_same_members e₀ e' (fun x => iff_of_false (he₀ x) (he' x))) ▸ hωκ e' he'ω
  obtain ⟨F₀, hF₀⟩ := hLe
  -- 1. 构造避开 `e₀` 的单射 `F' : P ↪ κ` (`p ↦ succ(F₀ p)`)
  let ρF' : Env M 1 := ⟨fun _ => F₀, fun _ => F₀⟩
  let φF' : BinarySchema 1 := {
    code := closedₛ .existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 2) .newest (.bound 3))
      (Formula.isSuccessor (.bound 1) .newest)) }
  have hφF' p s : φF'.denote ρF' p s ↔ ∃ α, M.PairMember I p α F₀ ∧ M.SuccessorOf s α := by
    simp only [schema_eval, φF', Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_isSuccessor_iff]
    rfl
  obtain_dep ⟨F', hF'Fn, hF'⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φF' ρF' (source := P) (target := κ)
    (fun p hp => by
      obtain_dep ⟨α, _, hpα⟩ := hF₀.1.2.2 p hp
      obtain_dep ⟨s, hs⟩ := KP.exists_successor hKP α
      exact ⟨s, (hφF' p s).mpr ⟨α, hpα, hs⟩⟩)
    (fun p _ s₁ s₂ h1 h2 => by
      obtain_dep ⟨α₁, h1α, h1s⟩ := (hφF' p s₁).mp h1
      obtain_dep ⟨α₂, h2α, h2s⟩ := (hφF' p s₂).mp h2
      have rfl_α := hF₀.1.1.2 p α₁ α₂ h1α h2α
      subst α₂
      exact h1s.eq hZF.1 h2s)
    (fun p s _ h => by
      obtain_dep ⟨α, hα, hs⟩ := (hφF' p s).mp h
      exact succ_mem_limit_l hZF hκLim (hF₀.1.output_mem_of_pairMember hα) hs)
  have hF'Inj : M.IsSetInjectionFromTo I F' P κ := by
    refine ⟨hF'Fn, fun p q s h1 h2 => ?_⟩
    obtain_dep ⟨α, hpα, hps⟩ := (hφF' p s).mp ((hF' p s).mp h1).2
    obtain_dep ⟨β, hqβ, hqs⟩ := (hφF' q s).mp ((hF' q s).mp h2).2
    have hακ := hF₀.1.output_mem_of_pairMember hpα
    have hβκ := hF₀.1.output_mem_of_pairMember hqβ
    have hαβ : α = β := by
      have h1s : M.mem α s := (hps α).mpr (Or.inr fun _ => Iff.rfl)
      have h2s : M.mem β s := (hqs β).mpr (Or.inr fun _ => Iff.rfl)
      rcases (hqs α).mp h1s with h12 | hsame
      · rcases (hps β).mp h2s with h21 | hsame'
        · exact False.elim (hκLim.1.wellOrder.linear.irrefl α hακ
            (hκLim.1.wellOrder.linear.trans α hακ β hβκ α hακ h12 h21))
        · exact hZF.1.eq_of_same_members α β (fun z => (hsame' z).symm)
      · exact hZF.1.eq_of_same_members α β hsame
    subst β
    exact hF₀.2 p q α hpα hqβ
  have hF'ne {p s} (hps : M.PairMember I p s F') : s ≠ e₀ := by
    intro heq
    subst s
    obtain_dep ⟨α, _, hs⟩ := (hφF' p e₀).mp ((hF' p e₀).mp hps).2
    exact he₀ α ((hs α).mpr (Or.inr (fun _ => Iff.rfl)))
  -- 2. 沿 F' 构造缩回函数 `G : κ → P` (`G (F' p) = p`)
  obtain_dep ⟨G, hG, hRet⟩ := ZF.injection_retract_l I hZF hF'Inj (fun _ h => h) hp₀
  -- 3. 在 `κ` 上定义令 `e₀` 严格为顶元的序关系 `R'`
  let ρR : Env M 3 := ((⟨fun _ => e₀, fun _ => e₀⟩ : Env M 1).push G).push R
  let φR : BinarySchema 3 := {
    code := closedₛ .disj (Formula.extensionalEq .newest (.bound 4))
      (.conj (.neg (Formula.extensionalEq (.bound 1) (.bound 4)))
        (.conj (.neg (Formula.extensionalEq .newest (.bound 4)))
          (.existsE (.existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 3) (.bound 1) (.bound 5))
            (.conj (Formula.orderedPairMem kpair_convention_l (.bound 2) .newest (.bound 5))
              (entry_m (.bound 1) .newest (.bound 4)))))))) }
  have hφR α β : φR.denote ρR α β ↔
      β = e₀ ∨ (α ≠ e₀ ∧ β ≠ e₀ ∧ ∃ p q, M.PairMember I α p G ∧ M.PairMember I β q G ∧ Entry_d M p q R) := by
    simp only [schema_eval, φR, Formula.satisfies_disj_iff,
      Formula.satisfies_extensionalEq_iff_eq hZF.1, Formula.satisfies_conj_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_exists_iff,
      Formula.satisfies_orderedPairMem_iff I, entry_sat_l M hZF.1,
      Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  obtain_dep ⟨R', _, hR'⟩ := ZF.exists_setRelationOn_of_denote hZF I φR ρR κ
  have specR α β : Entry_d M α β R' ↔ M.mem α κ ∧ M.mem β κ ∧
      (β = e₀ ∨ (α ≠ e₀ ∧ β ≠ e₀ ∧ ∃ p q, M.PairMember I α p G ∧ M.PairMember I β q G ∧ Entry_d M p q R)) :=
    (hR' α β).trans (and_congr_right fun _ => and_congr_right fun _ => hφR α β)
  have hO' : Cond_order_d M κ R' κ := by
    refine ⟨fun α hα => (specR α α).mpr ⟨hα, hα, ?_⟩, fun α β γ hα hβ hγ hαβ hβγ => ?_,
      fun α hα hακ => False.elim (KP.mem_irrefl_d hKP κ ((specR α κ).mp hακ).2.1)⟩
    · by_cases hae : α = e₀
      · exact Or.inl hae
      · obtain_dep ⟨p, hp, hαp⟩ := hG.2.2 α hα
        exact Or.inr ⟨hae, hae, p, p, hαp, hαp, O.refl p hp⟩
    · refine (specR α γ).mpr ⟨hα, hγ, ?_⟩
      rcases ((specR β γ).mp hβγ).2.2 with rfl | ⟨hβe, hγe, q, r, hβq, hγr, hqr⟩
      · exact Or.inl rfl
      · rcases ((specR α β).mp hαβ).2.2 with rfl | ⟨hαe, _, p, q', hαp, hβq', hpq⟩
        · exact False.elim (hβe rfl)
        · have heq := hG.1.2 β q q' hβq hβq'
          subst q'
          exact Or.inr ⟨hαe, hγe, p, r, hαp, hγr, O.trans p q r
            (hG.output_mem_of_pairMember hαp) (hG.output_mem_of_pairMember hβq) (hG.output_mem_of_pairMember hγr) hpq hqr⟩
  have hCcc' : Ccc_d M I ω κ R' κ := by
    intro A hA
    by_cases he₀A : M.mem e₀ A
    · obtain_dep ⟨e₁, he₁, he₁ω⟩ := hω.1.1
      have hsub : M.MemberSubset A ω := by
        intro α hαA
        have hακ := (hA.1 α hαA).1
        obtain_dep ⟨p, hp, hαp⟩ := hG.2.2 α hακ
        have hcmp : Cmp_d M κ R' κ α e₀ := ⟨α, ⟨hακ, (hA.1 α hαA).2, hO'.refl α hακ⟩,
          (specR α e₀).mpr ⟨hακ, he₀κ, Or.inl rfl⟩⟩
        have rfl_α := hA.2 α e₀ hαA he₀A hcmp
        subst α
        exact (hZF.1.eq_of_same_members e₀ e₁ (fun x => iff_of_false (he₀ x) (he₁ x))) ▸ he₁ω
      exact ZF.exists_inclusionInjection hZF I hsub
    · let ρA : Env M 2 := (⟨fun _ => G, fun _ => G⟩ : Env M 1).push A
      let φA : UnarySchema 2 := {
        code := closedₛ .existsE (.conj (.mem .newest (.bound 2))
          (Formula.orderedPairMem kpair_convention_l .newest (.bound 1) (.bound 3))) }
      obtain_dep ⟨A', hA'⟩ := ZF.separation_exists_d hZF φA ρA P
      have specA' p : M.mem p A' ↔ M.mem p P ∧ ∃ α, M.mem α A ∧ M.PairMember I α p G := by
        refine (hA' p).trans (and_congr_right fun _ => ?_)
        simp only [schema_read, φA, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
          Formula.satisfies_orderedPairMem_iff I, Definitional.Term.eval_newest, Term.eval_bound]
        rfl
      have hAntA' : Antichain_d M P R P A' := by
        refine ⟨fun p hp => ⟨((specA' p).mp hp).1, fun hpe => KP.mem_irrefl_d hKP P (hpe ▸ ((specA' p).mp hp).1)⟩,
          fun p₁ p₂ hp1 hp2 ⟨r, hr, hr2⟩ => ?_⟩
        obtain_dep ⟨hp1P, α₁, hα1A, h1G⟩ := (specA' p₁).mp hp1
        obtain_dep ⟨hp2P, α₂, hα2A, h2G⟩ := (specA' p₂).mp hp2
        have hα1ne : α₁ ≠ e₀ := fun he => he₀A (he ▸ hα1A)
        have hα2ne : α₂ ≠ e₀ := fun he => he₀A (he ▸ hα2A)
        obtain_dep ⟨γ, hγκ, hrγ⟩ := hF'Inj.1.2.2 r hr.1
        have hγne := hF'ne hrγ
        have hγr := hRet r γ hrγ
        have hcmp : Cmp_d M κ R' κ α₁ α₂ :=
          ⟨γ, ⟨hγκ, fun he => KP.mem_irrefl_d hKP κ (he ▸ hγκ),
            (specR γ α₁).mpr ⟨hγκ, (hA.1 α₁ hα1A).1, Or.inr ⟨hγne, hα1ne, r, p₁, hγr, h1G, hr.2.2⟩⟩⟩,
            (specR γ α₂).mpr ⟨hγκ, (hA.1 α₂ hα2A).1, Or.inr ⟨hγne, hα2ne, r, p₂, hγr, h2G, hr2⟩⟩⟩
        have heq := hA.2 α₁ α₂ hα1A hα2A hcmp
        subst α₂
        exact hG.1.2 α₁ p₁ p₂ h1G h2G
      obtain_dep ⟨J_A', hJ_A'⟩ := hCcc A' hAntA'
      let φJ : BinarySchema 1 := { code := closedₛ Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 2) }
      have hφJ α p : φJ.denote (⟨fun _ => G, fun _ => G⟩ : Env M 1) α p ↔ M.PairMember I α p G :=
        readₛ Formula.satisfies_orderedPairMem_iff I _ _ _ _
      obtain_dep ⟨J_AG, hJ_AG, hPairs⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φJ
        (⟨fun _ => G, fun _ => G⟩ : Env M 1) (source := A) (target := A')
        (fun α hα => by
          obtain_dep ⟨p, hpP, hαp⟩ := hG.2.2 α (hA.1 α hα).1
          exact ⟨p, (hφJ α p).mpr hαp⟩)
        (fun α _ p₁ p₂ h1 h2 => hG.1.2 α p₁ p₂ ((hφJ α p₁).mp h1) ((hφJ α p₂).mp h2))
        (fun α p hα h => by
          have hpG := (hφJ α p).mp h
          exact (specA' p).mpr ⟨hG.output_mem_of_pairMember hpG, α, hα, hpG⟩)
      have hInj_AG : M.IsSetInjectionFromTo I J_AG A A' := by
        refine ⟨hJ_AG, fun α₁ α₂ p h1 h2 => ?_⟩
        have hα1A := hJ_AG.input_mem_of_pairMember h1
        have hα2A := hJ_AG.input_mem_of_pairMember h2
        have h1G := (hφJ α₁ p).mp ((hPairs α₁ p).mp h1).2
        have h2G := (hφJ α₂ p).mp ((hPairs α₂ p).mp h2).2
        have hpP := hG.output_mem_of_pairMember h1G
        exact hA.2 α₁ α₂ hα1A hα2A ⟨α₁, ⟨(hA.1 α₁ hα1A).1, (hA.1 α₁ hα1A).2, hO'.refl α₁ (hA.1 α₁ hα1A).1⟩,
          (specR α₁ α₂).mpr ⟨(hA.1 α₁ hα1A).1, (hA.1 α₂ hα2A).1, Or.inr
            ⟨fun h => he₀A (h ▸ hα1A), fun h => he₀A (h ▸ hα2A), p, p, h1G, h2G, O.refl p hpP⟩⟩⟩
      exact ZF.exists_compositionInjection hZF I hInj_AG hJ_A'
  -- 4. 构造搬运后的稠密集族 `𝒟'`
  obtain ⟨Powκ, hPowκ⟩ := ZF.exists_powerSet hZF κ
  let ρD : Env M 3 := ((⟨fun _ => G, fun _ => G⟩ : Env M 1).push e₀).push κ
  let φD : BinarySchema 3 := {
    code := closedₛ .forallE (.iff (.mem .newest (.bound 1))
      (.conj (.mem .newest (.bound 3))
        (.conj (.neg (Formula.extensionalEq .newest (.bound 4)))
          (.existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 6))
            (.mem .newest (.bound 3))))))) }
  have hφD D D' : φD.denote ρD D D' ↔ ∀ α, M.mem α D' ↔
      M.mem α κ ∧ α ≠ e₀ ∧ ∃ p, M.PairMember I α p G ∧ M.mem p D := by
    simp only [schema_eval, φD, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
      Formula.satisfies_extensionalEq_iff_eq hZF.1, Formula.satisfies_exists_iff,
      Formula.satisfies_orderedPairMem_iff I]
    rfl
  obtain_dep ⟨Ψ, hΨFn, hΨ⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φD ρD (source := 𝒟) (target := Powκ)
    (fun D _ => by
      let ψD : UnarySchema 4 := {
        code := closedₛ .conj (.neg (Formula.extensionalEq .newest (.bound 3)))
          (.existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 5))
            (.mem .newest (.bound 2)))) }
      obtain_dep ⟨D', hD'⟩ := ZF.separation_exists_d hZF ψD (ρD.push D) κ
      refine ⟨D', (hφD D D').mpr fun α => (hD' α).trans (and_congr_right fun _ => ?_)⟩
      simp only [schema_read, ψD, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
        Formula.satisfies_extensionalEq_iff_eq hZF.1, Formula.satisfies_exists_iff,
        Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_mem_iff]
      rfl)
    (fun D _ D₁ D₂ h1 h2 => hZF.1.eq_of_same_members D₁ D₂ fun α =>
      ((hφD D D₁).mp h1 α).trans ((hφD D D₂).mp h2 α).symm)
    (fun D D' _ h => (hPowκ D').mpr fun α hα => ((hφD D D').mp h α).mp hα |>.1)
  obtain ⟨𝒟₀, h𝒟₀⟩ := ZF.exists_range_of_setFunction hZF I hΨFn.1 hΨFn.2.1
  let ψAll : UnarySchema 1 := { code := closedₛ .neg (Formula.extensionalEq .newest (.bound 1)) }
  obtain_dep ⟨D_all, hD_all⟩ := ZF.separation_exists_d hZF ψAll (⟨fun _ => e₀, fun _ => e₀⟩ : Env M 1) κ
  have specAll α : M.mem α D_all ↔ M.mem α κ ∧ α ≠ e₀ := by
    refine (hD_all α).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, ψAll, Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1]
    rfl
  obtain ⟨𝒟', h𝒟'⟩ := KP.exists_insert hKP 𝒟₀ D_all
  have hΨinto : M.IsSetFunctionFromTo I Ψ 𝒟 𝒟' :=
    ⟨hΨFn.1, hΨFn.2.1, fun D hD0 => by
      obtain_dep ⟨D', _, hPD'⟩ := hΨFn.2.2 D hD0
      exact ⟨D', (h𝒟' D').mpr (Or.inl ((h𝒟₀ D').mpr ⟨D, hPD'⟩)), hPD'⟩⟩
  have hSm' : ¬ M.CardinalLessOrEqual I κ 𝒟' := by
    refine not_le_surj_extra_l hZFC hω hκ hSm hΨinto (E₀ := D_all) (fun E hE => ?_)
    rcases (h𝒟' E).mp hE with hE0 | rfl
    · obtain_dep ⟨D, hPD⟩ := (h𝒟₀ E).mp hE0
      exact Or.inr ⟨D, hΨFn.input_mem_of_pairMember hPD, hPD⟩
    · exact Or.inl rfl
  have hDen' : ∀ E, M.mem E 𝒟' → Dense_set_d M κ R' κ E := by
    intro E hE
    rcases (h𝒟' E).mp hE with hE0 | rfl
    · obtain_dep ⟨D, hPD⟩ := (h𝒟₀ E).mp hE0
      obtain_dep ⟨hDmem, hDspec⟩ := (hΨ D E).mp hPD
      have specE α : M.mem α E ↔ M.mem α κ ∧ α ≠ e₀ ∧ ∃ p, M.PairMember I α p G ∧ M.mem p D :=
        (hφD D E).mp hDspec α
      refine ⟨fun α hα => ⟨((specE α).mp hα).1, fun he => KP.mem_irrefl_d hKP κ (he ▸ ((specE α).mp hα).1)⟩,
        fun α hα _ => ?_⟩
      by_cases hae : α = e₀
      · subst α
        have hDenD := hD D hDmem
        obtain_dep ⟨q, hqB, hqD⟩ := hDenD.2 p₀ hp₀ (fun he => KP.mem_irrefl_d hKP P (he ▸ hp₀))
        obtain_dep ⟨β, hβκ, hqβ⟩ := hF'Inj.1.2.2 q hqB.1
        have hβne := hF'ne hqβ
        have hβq := hRet q β hqβ
        refine ⟨β, ⟨hβκ, fun he => KP.mem_irrefl_d hKP κ (he ▸ hβκ),
          (specR β e₀).mpr ⟨hβκ, he₀κ, Or.inl rfl⟩⟩, (specE β).mpr ⟨hβκ, hβne, q, hβq, hqD⟩⟩
      · obtain_dep ⟨p, hpP, hαp⟩ := hG.2.2 α hα
        obtain_dep ⟨q, hqB, hqD⟩ := (hD D hDmem).2 p hpP (fun he => KP.mem_irrefl_d hKP P (he ▸ hpP))
        obtain_dep ⟨β, hβκ, hqβ⟩ := hF'Inj.1.2.2 q hqB.1
        have hβne := hF'ne hqβ
        have hβq := hRet q β hqβ
        exact ⟨β, ⟨hβκ, fun he => KP.mem_irrefl_d hKP κ (he ▸ hβκ),
          (specR β α).mpr ⟨hβκ, hα, Or.inr ⟨hβne, hae, q, p, hβq, hαp, hqB.2.2⟩⟩⟩,
          (specE β).mpr ⟨hβκ, hβne, q, hβq, hqD⟩⟩
    · refine ⟨fun α hα => ⟨((specAll α).mp hα).1, fun he => KP.mem_irrefl_d hKP κ (he ▸ ((specAll α).mp hα).1)⟩,
        fun α hα _ => ?_⟩
      obtain_dep ⟨β, hβκ, hp₀β⟩ := hF'Inj.1.2.2 p₀ hp₀
      have hβne := hF'ne hp₀β
      by_cases hae : α = e₀
      · subst α
        exact ⟨β, ⟨hβκ, fun he => KP.mem_irrefl_d hKP κ (he ▸ hβκ),
          (specR β e₀).mpr ⟨hβκ, he₀κ, Or.inl rfl⟩⟩, (specAll β).mpr ⟨hβκ, hβne⟩⟩
      · exact ⟨α, ⟨hα, fun he => KP.mem_irrefl_d hKP κ (he ▸ hα), hO'.refl α hα⟩, (specAll α).mpr ⟨hα, hae⟩⟩
  obtain_dep ⟨F_κ, hF_κ, hMeet_κ⟩ := hMA R' 𝒟' ⟨e₀, he₀, fun α hα => (specR α e₀).mpr ⟨hα, he₀κ, Or.inl rfl⟩⟩
    hO' hCcc' hSm' hDen'
  -- 5. 将 `F_κ` 推前并在 P 中向上封闭为滤子 `F`
  let ρFil : Env M 4 := (((⟨fun _ => F_κ, fun _ => F_κ⟩ : Env M 1).push e₀).push G).push R
  let φFil : UnarySchema 4 := {
    code := closedₛ .existsE (.conj (.mem .newest (.bound 5))
      (.conj (.neg (Formula.extensionalEq .newest (.bound 4)))
        (.existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 4))
          (entry_m .newest (.bound 2) (.bound 3)))))) }
  obtain_dep ⟨F, hF⟩ := ZF.separation_exists_d hZF φFil ρFil P
  have specFil q : M.mem q F ↔ M.mem q P ∧
      ∃ α, M.mem α F_κ ∧ α ≠ e₀ ∧ ∃ p, M.PairMember I α p G ∧ Entry_d M p q R := by
    refine (hF q).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, φFil, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
      Formula.satisfies_orderedPairMem_iff I, entry_sat_l M hZF.1,
      Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  refine ⟨F, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro q hq
    exact ⟨((specFil q).mp hq).1, fun he => KP.mem_irrefl_d hKP P (he ▸ ((specFil q).mp hq).1)⟩
  · obtain_dep ⟨α₀, hα₀F, hα₀All⟩ := hMeet_κ D_all ((h𝒟' D_all).mpr (Or.inr rfl))
    obtain ⟨hα₀κ, hα₀ne⟩ := (specAll α₀).mp hα₀All
    obtain_dep ⟨p, hpP, hα₀p⟩ := hG.2.2 α₀ hα₀κ
    exact ⟨p, (specFil p).mpr ⟨hpP, α₀, hα₀F, hα₀ne, p, hα₀p, O.refl p hpP⟩⟩
  · intro q r hq hr hqr
    obtain_dep ⟨hqP, α, hαF, hαne, p, hαp, hpq⟩ := (specFil q).mp hq
    exact (specFil r).mpr ⟨hr, α, hαF, hαne, p, hαp, O.trans p q r (hG.output_mem_of_pairMember hαp) hqP hr hpq hqr⟩
  · intro q₁ q₂ hq₁ hq₂
    obtain_dep ⟨hq₁P, α₁, hα₁F, hα₁ne, p₁, hα₁p₁, hp₁q₁⟩ := (specFil q₁).mp hq₁
    obtain_dep ⟨hq₂P, α₂, hα₂F, hα₂ne, p₂, hα₂p₂, hp₂q₂⟩ := (specFil q₂).mp hq₂
    obtain_dep ⟨γ, hγF, hγα₁, hγα₂⟩ := hF_κ.2.2.2 α₁ α₂ hα₁F hα₂F
    have hγκ := (hF_κ.1 γ hγF).1
    rcases ((specR γ α₁).mp hγα₁).2.2 with rfl | ⟨hγne, _, s, p₁', hγs, hα₁p₁', hsp₁⟩
    · exact False.elim (hα₁ne rfl)
    · rcases ((specR γ α₂).mp hγα₂).2.2 with rfl | ⟨_, _, s', p₂', hγs', hα₂p₂', hsp₂⟩
      · exact False.elim (hα₂ne rfl)
      · have hs' := hG.1.2 γ s s' hγs hγs'; subst s'
        have hp₁' := hG.1.2 α₁ p₁ p₁' hα₁p₁ hα₁p₁'; subst p₁'
        have hp₂' := hG.1.2 α₂ p₂ p₂' hα₂p₂ hα₂p₂'; subst p₂'
        have hsP := hG.output_mem_of_pairMember hγs
        exact ⟨s, (specFil s).mpr ⟨hsP, γ, hγF, hγne, s, hγs, O.refl s hsP⟩,
          O.trans s p₁ q₁ hsP (hG.output_mem_of_pairMember hα₁p₁) hq₁P hsp₁ hp₁q₁,
          O.trans s p₂ q₂ hsP (hG.output_mem_of_pairMember hα₂p₂) hq₂P hsp₂ hp₂q₂⟩
  · intro D hDm
    obtain_dep ⟨D', _, hPD'⟩ := hΨFn.2.2 D hDm
    have hD'mem : M.mem D' 𝒟' := (h𝒟' D').mpr (Or.inl ((h𝒟₀ D').mpr ⟨D, hPD'⟩))
    obtain_dep ⟨α, hαF, hαD'⟩ := hMeet_κ D' hD'mem
    obtain_dep ⟨_, hαne, p, hαp, hpD⟩ := (hφD D D').mp ((hΨ D D').mp hPD').2 α |>.mp hαD'
    have hpP := (hD D hDm).1 p hpD |>.1
    exact ⟨p, (specFil p).mpr ⟨hpP, α, hαF, hαne, p, hαp, O.refl p hpP⟩, hpD⟩

/-- 在 `ZFC` 中，`Ma_d I ω κ` 等价于仅考察载体为 `κ`、顶元为 `∅` 的情形 `Ma_carrier_d I ω κ`。 -/
theorem ma_iff_carrier_l (hZFC : M.Models ZFC) {ω κ : M.Domain}
    (hω : M.IsOmega ω) (hκ : M.IsInfiniteCardinal (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ) :
    Ma_d M (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ ↔
    Ma_carrier_d M (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  constructor
  · intro hMA R 𝒟 ⟨e, he, _⟩ hO hC hSm hD
    obtain_dep ⟨e₀, he₀, he₀ω⟩ := hω.1.1
    have hωκ := hω.subset_limitOrdinal hKP
      (ZF.infiniteCardinal_isLimitOrdinal hZF I hω (ZF.omega_cardinal_l I hZF hω) hκ)
    have heq := hZF.1.eq_of_same_members e e₀ (fun x => iff_of_false (he x) (he₀ x))
    exact hMA κ R 𝒟 ⟨e, heq ▸ hωκ e₀ he₀ω⟩ hO hC hSm hD
  · intro hMA P R 𝒟 ⟨p₀, hp₀⟩ O hCcc hSm hD
    have h𝒟κ : M.CardinalLessOrEqual I 𝒟 κ := not_card_le_imp_le_l I hZFC hκ.1 hSm
    obtain ⟨A₁, hA₁⟩ := KP.exists_insert hKP 𝒟 ω
    obtain ⟨A₂, hA₂⟩ := KP.exists_insert hKP A₁ κ
    obtain ⟨A₃, hA₃⟩ := KP.exists_insert hKP A₂ P
    obtain ⟨A₄, hA₄⟩ := KP.exists_insert hKP A₃ R
    obtain_dep ⟨A, hA⟩ := KP.exists_insert hKP A₄ p₀
    have hAκ : M.CardinalLessOrEqual I A κ := ZF.infinite_insert_l I hZF hω hκ
      (ZF.infinite_insert_l I hZF hω hκ (ZF.infinite_insert_l I hZF hω hκ
        (ZF.infinite_insert_l I hZF hω hκ (ZF.infinite_insert_l I hZF hω hκ h𝒟κ hA₁) hA₂) hA₃) hA₄) hA
    have hA_mem x : M.mem x A ↔ M.mem x 𝒟 ∨ x = ω ∨ x = κ ∨ x = P ∨ x = R ∨ x = p₀ := by
      simp only [hA, hA₄, hA₃, hA₂, hA₁, or_assoc]
    obtain_dep ⟨χ, H, hχ, hωχ, hH, hAH⟩ := ZFC.h_cover_l I hZFC hω A
    have hHtr := ZF.h_transitive_l I hZF hH
    have hA_sub : M.MemberSubset A H := fun x hx => hHtr A hAH x hx
    have hωH : M.mem ω H := hA_sub ω ((hA_mem ω).mpr (Or.inr (Or.inl rfl)))
    obtain_dep ⟨c, T, hModel, hMem⟩ := smdl_membership_l I hZF ⟨ω, hωH⟩
    obtain_dep ⟨u, C_sk, S_sk, T_sk, D_sk, K_sk, N, hSsk, hHull, hNκ, huN, hClosed⟩ :=
      ssk_hull_bound_l I hZFC hω hκ hModel hA_sub hAκ
    obtain_dep ⟨d, S', hSubN, hElem⟩ := selem_of_skolem_l I hZF hω hModel hSsk.codes hHull.2.1 huN hClosed
    have hAN : M.MemberSubset A N := fun x hx => hHull.1 x hx
    have hPN : M.mem P N := hAN P ((hA_mem P).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    have hRN : M.mem R N := hAN R ((hA_mem R).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    have hp₀N : M.mem p₀ N := hAN p₀ ((hA_mem p₀).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    -- 1. 取交偏序 `(P_N, R_N)`，大小不超过 `κ`
    obtain_dep ⟨P_N, hP_N⟩ := ZF.separation_exists_d hZF { code := .mem 0 1 }
      (⟨fun _ => N, fun _ => N⟩ : Env M 1) P
    have specPN x : M.mem x P_N ↔ M.mem x P ∧ M.mem x N := hP_N x
    obtain_dep ⟨R_N, _, hR_N⟩ := ZF.exists_setRelationOn_of_denote hZF I
      { code := closedₛ entry_m (.bound 1) .newest (.bound 2) } (⟨fun _ => R, fun _ => R⟩ : Env M 1) P_N
    have specRN a b : Entry_d M a b R_N ↔ M.mem a P_N ∧ M.mem b P_N ∧ Entry_d M a b R :=
      (hR_N a b).trans (and_congr_right fun _ => and_congr_right fun _ => readₛ entry_sat_l M hZF.1 _ _ _ _)
    have hON : Cond_order_d M P_N R_N P_N :=
      ⟨fun a ha => (specRN a a).mpr ⟨ha, ha, O.refl a ((specPN a).mp ha).1⟩,
       fun a b c ha hb hc hab hbc => (specRN a c).mpr ⟨ha, hc, O.trans a b c
         ((specPN a).mp ha).1 ((specPN b).mp hb).1 ((specPN c).mp hc).1
         ((specRN a b).mp hab).2.2 ((specRN b c).mp hbc).2.2⟩,
       fun a ha haP => False.elim (KP.mem_irrefl_d hKP P_N ((specRN a P_N).mp haP).2.1)⟩
    have hPN_le : M.CardinalLessOrEqual I P_N κ := by
      obtain_dep ⟨J, hJ⟩ := ZF.exists_inclusionInjection hZF I (fun x hx => ((specPN x).mp hx).2)
      obtain ⟨J₂, hJ₂⟩ := hNκ
      exact ZF.exists_compositionInjection hZF I hJ hJ₂
    -- 2. 由初等性 `N ≺ H` 导出 `(P_N, R_N)` 继承 CCC
    have hMSrcExt := smem_ext_l I hSubN.source hMem hHtr hZF.1
    have hCccN : Ccc_d M I ω P_N R_N P_N := by
      intro B hB
      apply hCcc B
      refine ⟨fun p hp => ⟨((specPN p).mp (hB.1 p hp).1).1, fun he =>
        KP.mem_irrefl_d hKP P (he ▸ ((specPN p).mp (hB.1 p hp).1).1)⟩,
        fun p q hp hq ⟨r, hr, hrq⟩ => ?_⟩
      obtain_dep ⟨hpP, hpN⟩ := (specPN p).mp (hB.1 p hp).1
      obtain_dep ⟨hqP, hqN⟩ := (specPN q).mp (hB.1 q hq).1
      have hrH : M.mem r H := hHtr P (hSubN.subset P hPN) r hr.1
      let ρW : Env (smdl_structure_l I (R := T) hSubN.source.2.1) 4 :=
        (((⟨fun _ => ⟨P, hSubN.subset P hPN⟩, fun _ => ⟨P, hSubN.subset P hPN⟩⟩ :
          Env (smdl_structure_l I (R := T) hSubN.source.2.1) 1).push
          ⟨R, hSubN.subset R hRN⟩).push ⟨p, hSubN.subset p hpN⟩).push ⟨q, hSubN.subset q hqN⟩
      let ηW : Env (smdl_structure_l I (R := S') hSubN.target.2.1) 4 :=
        (((⟨fun _ => ⟨P, hPN⟩, fun _ => ⟨P, hPN⟩⟩ :
          Env (smdl_structure_l I (R := S') hSubN.target.2.1) 1).push
          ⟨R, hRN⟩).push ⟨p, hpN⟩).push ⟨q, hqN⟩
      let φW : UnarySchema 4 := {
        code := closedₛ .conj (.mem .newest (.bound 4))
          (.conj (.neg (Formula.extensionalEq .newest (.bound 4)))
            (.conj (entry_m .newest (.bound 2) (.bound 3)) (entry_m .newest (.bound 1) (.bound 3)))) }
      have hφW (x' : (smdl_structure_l I (R := T) hSubN.source.2.1).Domain) : φW.denote ρW x' ↔
          M.mem x'.val P ∧ x'.val ≠ P ∧ Entry_d M x'.val p R ∧ Entry_d M x'.val q R := by
        simp only [schema_eval, φW, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
          Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hMSrcExt,
          entry_sat_l _ hMSrcExt, Definitional.Term.eval_newest, Term.eval_bound]
        refine and_congr (smem_member_l I hSubN.source hMem x' ⟨P, hSubN.subset P hPN⟩)
          (and_congr (not_congr ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩)
            (and_congr (smem_entry_l I hSubN.source hMem hHtr x' ⟨p, hSubN.subset p hpN⟩ ⟨R, hSubN.subset R hRN⟩)
              (smem_entry_l I hSubN.source hMem hHtr x' ⟨q, hSubN.subset q hqN⟩ ⟨R, hSubN.subset R hRN⟩)))
      obtain_dep ⟨r', hr'⟩ := selem_witness_l I hZF hω hSubN hElem φW ρW ηW
        (fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl)
        ⟨⟨r, hrH⟩, (hφW ⟨r, hrH⟩).mpr ⟨hr.1, hr.2.1, hr.2.2, hrq⟩⟩
      obtain_dep ⟨hr'P, _, hr'p, hr'q⟩ := (hφW ⟨r'.val, hSubN.subset r'.val r'.property⟩).mp hr'
      have hr'PN : M.mem r'.val P_N := (specPN r'.val).mpr ⟨hr'P, r'.property⟩
      exact hB.2 p q hp hq ⟨r'.val, ⟨hr'PN, fun he => KP.mem_irrefl_d hKP P_N (he ▸ hr'PN),
        (specRN r'.val p).mpr ⟨hr'PN, (specPN p).mpr ⟨hpP, hpN⟩, hr'p⟩⟩,
        (specRN r'.val q).mpr ⟨hr'PN, (specPN q).mpr ⟨hqP, hqN⟩, hr'q⟩⟩
    -- 3. 映入截断稠密集族 `𝒟_N = { D ∩ P_N : D ∈ 𝒟 }`
    obtain_dep ⟨PowN, hPowN⟩ := ZF.exists_powerSet hZF P_N
    let ρΨ : Env M 1 := ⟨fun _ => P_N, fun _ => P_N⟩
    let φΨ1 : BinarySchema 1 := {
      code := closedₛ .forallE (.iff (.mem .newest (.bound 1)) (.conj (.mem .newest (.bound 3)) (.mem .newest (.bound 2)))) }
    have hφΨ D E : φΨ1.denote ρΨ D E ↔ ∀ x, M.mem x E ↔ M.mem x P_N ∧ M.mem x D := by
      simp only [schema_eval, φΨ1, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
        Formula.satisfies_mem_iff]
      rfl
    obtain_dep ⟨Ψ, hΨFn, hΨ⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φΨ1 ρΨ (source := 𝒟) (target := PowN)
      (fun D _ => by
        obtain_dep ⟨E, hE⟩ := ZF.separation_exists_d hZF { code := .mem 0 1 } (⟨fun _ => D, fun _ => D⟩ : Env M 1) P_N
        exact ⟨E, (hφΨ D E).mpr fun x => hE x⟩)
      (fun D _ E₁ E₂ h1 h2 => hZF.1.eq_of_same_members E₁ E₂ fun x => ((hφΨ D E₁).mp h1 x).trans ((hφΨ D E₂).mp h2 x).symm)
      (fun D E _ h => (hPowN E).mpr fun x hx => ((hφΨ D E).mp h x).mp hx |>.1)
    obtain ⟨𝒟_N, h𝒟_N⟩ := ZF.exists_range_of_setFunction hZF I hΨFn.1 hΨFn.2.1
    have hΨinto : M.IsSetFunctionFromTo I Ψ 𝒟 𝒟_N :=
      ⟨hΨFn.1, hΨFn.2.1, fun D hD0 => let ⟨E, _, hDE⟩ := hΨFn.2.2 D hD0; ⟨E, (h𝒟_N E).mpr ⟨D, hDE⟩, hDE⟩⟩
    obtain ⟨e₀, _⟩ := KP.exists_empty hKP
    have hSmN : ¬ M.CardinalLessOrEqual I κ 𝒟_N :=
      not_le_surj_extra_l hZFC hω hκ hSm hΨinto (E₀ := e₀) (fun E hE =>
        let ⟨D, hDE⟩ := (h𝒟_N E).mp hE; Or.inr ⟨D, hΨFn.input_mem_of_pairMember hDE, hDE⟩)
    have hDenN : ∀ E, M.mem E 𝒟_N → Dense_set_d M P_N R_N P_N E := by
      intro E hE
      obtain_dep ⟨D, hDE⟩ := (h𝒟_N E).mp hE
      obtain_dep ⟨hDmem, hEspec⟩ := (hΨ D E).mp hDE
      have specE x : M.mem x E ↔ M.mem x P_N ∧ M.mem x D := (hφΨ D E).mp hEspec x
      refine ⟨fun x hx => ⟨((specE x).mp hx).1, fun he => KP.mem_irrefl_d hKP P_N (he ▸ ((specE x).mp hx).1)⟩,
        fun p hp _ => ?_⟩
      obtain_dep ⟨hpP, hpN⟩ := (specPN p).mp hp
      have hDN : M.mem D N := hAN D ((hA_mem D).mpr (Or.inl hDmem))
      obtain_dep ⟨r₀, hr₀, hr₀D⟩ := (hD D hDmem).2 p hpP (fun he => KP.mem_irrefl_d hKP P (he ▸ hpP))
      have hr₀H : M.mem r₀ H := hHtr P (hSubN.subset P hPN) r₀ hr₀.1
      let ρW : Env (smdl_structure_l I (R := T) hSubN.source.2.1) 4 :=
        (((⟨fun _ => ⟨P, hSubN.subset P hPN⟩, fun _ => ⟨P, hSubN.subset P hPN⟩⟩ :
          Env (smdl_structure_l I (R := T) hSubN.source.2.1) 1).push
          ⟨R, hSubN.subset R hRN⟩).push ⟨D, hSubN.subset D hDN⟩).push ⟨p, hSubN.subset p hpN⟩
      let ηW : Env (smdl_structure_l I (R := S') hSubN.target.2.1) 4 :=
        (((⟨fun _ => ⟨P, hPN⟩, fun _ => ⟨P, hPN⟩⟩ :
          Env (smdl_structure_l I (R := S') hSubN.target.2.1) 1).push
          ⟨R, hRN⟩).push ⟨D, hDN⟩).push ⟨p, hpN⟩
      let φW : UnarySchema 4 := {
        code := closedₛ .conj (.mem .newest (.bound 4))
          (.conj (.neg (Formula.extensionalEq .newest (.bound 4)))
            (.conj (entry_m .newest (.bound 1) (.bound 3)) (.mem .newest (.bound 2)))) }
      have hφW (x' : (smdl_structure_l I (R := T) hSubN.source.2.1).Domain) : φW.denote ρW x' ↔
          M.mem x'.val P ∧ x'.val ≠ P ∧ Entry_d M x'.val p R ∧ M.mem x'.val D := by
        simp only [schema_eval, φW, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
          Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hMSrcExt,
          entry_sat_l _ hMSrcExt, Definitional.Term.eval_newest, Term.eval_bound]
        refine and_congr (smem_member_l I hSubN.source hMem x' ⟨P, hSubN.subset P hPN⟩)
          (and_congr (not_congr ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩)
            (and_congr (smem_entry_l I hSubN.source hMem hHtr x' ⟨p, hSubN.subset p hpN⟩ ⟨R, hSubN.subset R hRN⟩)
              (smem_member_l I hSubN.source hMem x' ⟨D, hSubN.subset D hDN⟩)))
      obtain_dep ⟨r, hr⟩ := selem_witness_l I hZF hω hSubN hElem φW ρW ηW
        (fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl)
        ⟨⟨r₀, hr₀H⟩, (hφW ⟨r₀, hr₀H⟩).mpr ⟨hr₀.1, hr₀.2.1, hr₀.2.2, hr₀D⟩⟩
      obtain_dep ⟨hrP, _, hrp, hrD⟩ := (hφW ⟨r.val, hSubN.subset r.val r.property⟩).mp hr
      have hrPN : M.mem r.val P_N := (specPN r.val).mpr ⟨hrP, r.property⟩
      exact ⟨r.val, ⟨hrPN, fun he => KP.mem_irrefl_d hKP P_N (he ▸ hrPN), (specRN r.val p).mpr ⟨hrPN, hp, hrp⟩⟩,
        (specE r.val).mpr ⟨hrPN, hrD⟩⟩
    -- 4. 召回 `ma_carrier_retract_l` 得到 `F_N`，向上封闭成 `(P, R)` 滤子 `F`
    obtain_dep ⟨F_N, hF_N, hMeet_N⟩ := ma_carrier_retract_l hZFC hω hκ hMA ⟨p₀, (specPN p₀).mpr ⟨hp₀, hp₀N⟩⟩
      hON hCccN hPN_le hSmN hDenN
    let ρF : Env M 2 := (⟨fun _ => F_N, fun _ => F_N⟩ : Env M 1).push R
    let φF : UnarySchema 2 := { code := closedₛ .existsE (.conj (.mem .newest (.bound 3)) (entry_m .newest (.bound 1) (.bound 2))) }
    obtain_dep ⟨F, hF⟩ := ZF.separation_exists_d hZF φF ρF P
    have specF q : M.mem q F ↔ M.mem q P ∧ ∃ p, M.mem p F_N ∧ Entry_d M p q R := by
      refine (hF q).trans (and_congr_right fun _ => ?_)
      simp only [schema_read, φF, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
        entry_sat_l M hZF.1, Definitional.Term.eval_newest, Term.eval_bound]
      rfl
    refine ⟨F, ⟨fun q hq => ⟨((specF q).mp hq).1, fun he => KP.mem_irrefl_d hKP P (he ▸ ((specF q).mp hq).1)⟩,
      ?_, ?_, ?_⟩, fun D hDm => ?_⟩
    · obtain_dep ⟨p, hp⟩ := hF_N.2.1
      have hpP := ((specPN p).mp (hF_N.1 p hp).1).1
      exact ⟨p, (specF p).mpr ⟨hpP, p, hp, O.refl p hpP⟩⟩
    · intro q r hq hr hqr
      obtain_dep ⟨hqP, p, hp, hpq⟩ := (specF q).mp hq
      exact (specF r).mpr ⟨hr, p, hp, O.trans p q r ((specPN p).mp (hF_N.1 p hp).1).1 hqP hr hpq hqr⟩
    · intro q₁ q₂ hq₁ hq₂
      obtain_dep ⟨hq₁P, p₁, hp₁, hp₁q₁⟩ := (specF q₁).mp hq₁
      obtain_dep ⟨hq₂P, p₂, hp₂, hp₂q₂⟩ := (specF q₂).mp hq₂
      obtain_dep ⟨r, hrF, hrp₁, hrp₂⟩ := hF_N.2.2.2 p₁ p₂ hp₁ hp₂
      have hrP := ((specPN r).mp (hF_N.1 r hrF).1).1
      exact ⟨r, (specF r).mpr ⟨hrP, r, hrF, O.refl r hrP⟩,
        O.trans r p₁ q₁ hrP ((specPN p₁).mp (hF_N.1 p₁ hp₁).1).1 hq₁P ((specRN r p₁).mp hrp₁).2.2 hp₁q₁,
        O.trans r p₂ q₂ hrP ((specPN p₂).mp (hF_N.1 p₂ hp₂).1).1 hq₂P ((specRN r p₂).mp hrp₂).2.2 hp₂q₂⟩
    · obtain_dep ⟨E, hEN, hDE⟩ := hΨinto.2.2 D hDm
      obtain_dep ⟨q, hqF, hqE⟩ := hMeet_N E hEN
      obtain_dep ⟨_, hEspec⟩ := (hΨ D E).mp hDE
      have hqPN := ((hφΨ D E).mp hEspec q).mp hqE |>.1
      have hqP := ((specPN q).mp hqPN).1
      exact ⟨q, (specF q).mpr ⟨hqP, q, hqF, O.refl q hqP⟩, ((hφΨ D E).mp hEspec q).mp hqE |>.2⟩

end CarrierReduction

end YesMetaZFC.SetTheory.Pmax.Prep


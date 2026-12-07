import YesMetaZFC.SetTheory.Pmax.Prep.MABookkeeping
import YesMetaZFC.Model.Forcing.CCC.Predense
import YesMetaZFC.Model.Forcing.CCC.Bounds
import YesMetaZFC.Model.Forcing.Iteration.Stage.Embedding
import YesMetaZFC.Model.Forcing.Iteration.Names.Representation
import YesMetaZFC.Model.Forcing.TwoStep.Generic.Recovery
import YesMetaZFC.Model.Forcing.Stage.NameMap.Check
import YesMetaZFC.Model.Forcing.Extension.GenericSet
import YesMetaZFC.SetTheory.Card.PowerFunction
import YesMetaZFC.SetTheory.Card.Cantor
import YesMetaZFC.SetTheory.Continuum

/-! # MA 迭代的基数保持与连续统计算 `2^ω = e(η)`

为后续 `MAExtension.lean` 中的 Solovay–Tennenbaum 主定理与一阶包装 `Ma_prep_rel_d`
提供三项基础支撑：
1. **后继基数与 c.c.c. 基数保持**：由 `IsHartogsNumber κ ω` 与 `IsCardinalSuccessor η κ`
   推出无限基数关系，并证明任意 ω-c.c. 扩张保持 `ω`、`ω₁ = e(κ)` 与 `ω₂ = e(η)`，且
   `< e(η)` 即 `≤ e(κ)`（`card_le_pred_of_lt_succ_l`）。
2. **双原子测试偏序 `R_two` 与任务 `τ_two`**：在基数 `κ` 上构造仅含两个不等价非顶类
   `[one]`、`[two]` 的 ω-c.c. 偏序 `R_two` 及其在每阶段 `α ∈ Φ⁻¹(τ_two)` 的无条件
   `Ma_good` 强制。
3. **连续统等式 `2^ω = e(η)`**：
   - 下界 `e(η) ≤ 𝒫(e(ω))`：利用 `F_{τ_two}` 产生 `η × ω`-many 独立阶段并用
     `Row_link_d.splice` 直接证明各 `δ₁ ≠ δ₂` 在某个 `n ∈ ω` 处分离；
   - 上界 `𝒫(e(ω)) ≤ e(η)`（在 `2^κ ≤ η` 下）：经 `D' = D_dec ∪ {D_dec}` 将
     `Func(ω, 𝒫^{≤ω}(D_dec))` 嵌入 `Func(ω, Func(ω, D')) ≤ 𝒫(κ) ≤ η`，再于 `E_dec` 内
     对泛型实数求值图使用 `ZFC.surjection_bound_l`。
-/

namespace YesMetaZFC.SetTheory.Pmax.Prep
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
universe u

section Cardinals

theorem succ_cardinal_inf_l {M : Structure.{u}} (hZF : M.Models ZF)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) {ω κ η : M.Domain}
    (hω : M.IsOmega ω) (hκ : M.IsHartogsNumber I κ ω) (hη : M.IsCardinalSuccessor I η κ) :
    M.IsInfiniteCardinal I ω κ ∧ M.IsInfiniteCardinal I ω η ∧
    M.CardinalLessOrEqual I κ η ∧ ¬ M.CardinalLessOrEqual I η κ := by
  have hKP := ZF.modelsKP hZF
  obtain_dep ⟨f, hf⟩ := ZF.exists_identityBijection hZF I ω
  have hωκ := (hκ.2 ω (hω.isOrdinal hKP)).mpr ⟨f, hf.1⟩
  have hκInf : M.IsInfiniteCardinal I ω κ :=
    ⟨hκ.isCardinal hZF I, ZF.exists_inclusionInjection hZF I (hκ.1.transitive ω hωκ)⟩
  have hκη : M.CardinalLessOrEqual I κ η :=
    ZF.exists_inclusionInjection hZF I (hη.1.1.transitive κ hη.2.1)
  obtain ⟨g₁, hg₁⟩ := hκInf.2
  obtain ⟨g₂, hg₂⟩ := id hκη
  have hηInf : M.IsInfiniteCardinal I ω η :=
    ⟨hη.1, ZF.exists_compositionInjection hZF I hg₁ hg₂⟩
  exact ⟨hκInf, hηInf, hκη, ZF.cardinal_not_le_member_l I hZF hη.1 hη.2.1⟩

private theorem image_bijection_l {M N : Structure.{u}} {hEM : Extensional M}
    {hPM : ∀ a b, ∃ p, Pair_d M p a b} {hEN : Extensional N} {hPN : ∀ a b, ∃ p, Pair_d N p a b}
    (e : M.Domain → N.Domain) (hi : Function.Injective e)
    (he : ∀ a y, N.mem y (e a) ↔ ∃ c, M.mem c a ∧ e c = y) {F X Y : M.Domain}
    (hF : M.IsSetBijectionFromTo (kpair_interpretation_l M hEM hPM) F X Y) :
    N.IsSetBijectionFromTo (kpair_interpretation_l N hEN hPN) (e F) (e X) (e Y) := by
  refine ⟨image_injection_l (hEM := hEM) (hPM := hPM) (hEN := hEN) (hPN := hPN) e hi he hF.1,
    fun y hy => ?_⟩
  obtain ⟨b, hb, rfl⟩ := (he Y y).mp hy
  obtain_dep ⟨a, ha, hab⟩ := hF.2 b hb
  exact ⟨e a, (image_member_l e hi he).mpr ha,
    (image_entries_l e he hF.1.1.1.1 (e a) (e b)).mpr ⟨a, b, hab, rfl, rfl⟩⟩

/-- 在 `IsCardinalSuccessor J η κ` 下的 ZFC 模型中，`¬ (η ≤ D) → D ≤ κ`。 -/
theorem card_le_pred_of_lt_succ_l {E : Structure.{u}} (hEZFC : E.Models ZFC)
    {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation E) {η κ D : E.Domain}
    (hη : E.IsCardinalSuccessor J η κ) (hκ : E.IsCardinal J κ)
    (hSm : ¬ E.CardinalLessOrEqual J η D) : E.CardinalLessOrEqual J D κ := by
  let hEZF := ZFC.models_zf_l hEZFC
  let hEKP := ZF.modelsKP hEZF
  obtain_dep ⟨α, F, hα, hF, honto⟩ := ZFC.ordinal_enum_l hEZFC J D
  have hDα := ZFC.surjection_bound_l J hEZFC hF honto
  obtain_dep ⟨μ, B, hμ, hBij⟩ := ZF.bounded_cardinal_l J hEZF hα hDα
  obtain_dep ⟨Binv, hBinv⟩ := ZF.exists_inverseBijection hEZF J hBij
  rcases hμ.1.trichotomy hEZF.1 hη.1.1 (KP.difference_exists_d hEKP)
      (KP.intersection_exists_d hEKP μ η) with he | hμη | hημ
  · have he' := hEZF.1.eq_of_same_members μ η he
    exact False.elim (hSm ⟨B, he' ▸ hBij.1⟩)
  · rcases hμ.1.trichotomy hEZF.1 hκ.1 (KP.difference_exists_d hEKP)
        (KP.intersection_exists_d hEKP μ κ) with he₂ | hμκ | hκμ
    · have he₂' := hEZF.1.eq_of_same_members μ κ he₂
      exact ⟨Binv, he₂' ▸ hBinv.1⟩
    · obtain_dep ⟨inc, hinc⟩ := ZF.exists_inclusionInjection hEZF J (hκ.1.transitive μ hμκ)
      exact ZF.exists_compositionInjection hEZF J hBinv.1 hinc
    · rcases hη.2.2 μ hμ hκμ with he₃ | hημ
      · exact False.elim (hη.1.1.wellOrder.linear.irrefl μ hμη (he₃ ▸ hμη))
      · exact False.elim (hμ.1.wellOrder.linear.irrefl μ (hμ.1.transitive η hημ μ hμη)
          (hμ.1.transitive η hημ μ hμη))
  · obtain_dep ⟨inc, hinc⟩ := ZF.exists_inclusionInjection hEZF J (hμ.1.transitive η hημ)
    exact False.elim (hSm (ZF.exists_compositionInjection hEZF J hinc hBij.1))

/-- 任意 ω-c.c. 力迫扩张保持 `ω`、`κ = ω₁` 及 `η = ω₂`（后继基数性质）。 -/
theorem ccc_preserves_omega12_l {M : Structure.{u}} {B R : M.Domain}
    (O : Cond_order_d M B R B) (hZFC : M.Models ZFC)
    {U : M.Domain → Prop} (hU : Generic_d M B R B U) {ω κ η b : M.Domain}
    (hω : M.IsOmega ω)
    (hκ : M.IsHartogsNumber (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ ω)
    (hη : M.IsCardinalSuccessor (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η κ)
    (hb : U b)
    (hc : Ccc_d M (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω B R B)
    (e : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B R B U).Domain)
    (hi : Function.Injective e)
    (he : ∀ a y, (extension_l M (ZFC.models_zf_l hZFC) B R B U).mem y (e a) ↔ ∃ c, M.mem c a ∧ e c = y)
    (hv : ∀ a s, Check_d M b a s → Qval_d M B R B U s (e a)) :
    let hZF := ZFC.models_zf_l hZFC
    let E := extension_l M hZF B R B U
    let hEZF := ZFC.models_zf_l (preserves_zfc_l O hZFC hU)
    let J := kpair_interpretation_l E hEZF.1 (KP.exists_pair (ZF.modelsKP hEZF))
    E.Models ZFC ∧ E.IsOmega (e ω) ∧ E.IsHartogsNumber J (e κ) (e ω) ∧
    E.IsInfiniteCardinal J (e ω) (e κ) ∧ E.IsCardinalSuccessor J (e η) (e κ) ∧
    E.IsInfiniteCardinal J (e ω) (e η) := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  let E := extension_l M hZF B R B U
  have hE : E.Models ZFC := preserves_zfc_l O hZFC hU
  let hEZF := ZFC.models_zf_l hE
  let hEKP := ZF.modelsKP hEZF
  let J := kpair_interpretation_l E hE.1 (KP.exists_pair hEKP)
  have hωE : E.IsOmega (e ω) := image_omega_l (hEN := hE.1) e hi he hZF
    (internal_foundation_l O hZF hU) hω (fun T => KP.difference_exists_d hEKP T (e ω))
  obtain_dep ⟨hκInf, hηInf, _, _⟩ := succ_cardinal_inf_l hZF I hω hκ hη
  have hκE : E.IsInfiniteCardinal J (e ω) (e κ) :=
    ccc_infinite_cardinal_l O hZFC hU hω hc hκInf hb e hi he hv
  have hηE : E.IsInfiniteCardinal J (e ω) (e η) :=
    ccc_infinite_cardinal_l O hZFC hU hω hc hηInf hb e hi he hv
  have hκHart : E.IsHartogsNumber J (e κ) (e ω) := by
    have hsmall α (hα : E.mem α (e κ)) : E.CardinalLessOrEqual J α (e ω) := by
      obtain ⟨a, ha, rfl⟩ := (he κ α).mp hα
      obtain_dep ⟨f, hf⟩ := (hκ.2 a (hκ.1.mem ha)).mp ha
      exact ⟨e f, image_injection_l (hEN := hE.1) (hPN := KP.exists_pair hEKP) e hi he hf⟩
    have hωκ : M.mem ω κ := by
      obtain ⟨id_ω, hid_ω⟩ := ZF.exists_identityBijection hZF I ω
      exact (hκ.2 ω (hω.isOrdinal hKP)).mpr ⟨id_ω, hid_ω.1⟩
    have hκω : ¬ E.CardinalLessOrEqual J (e κ) (e ω) := fun h =>
      hκE.1.2 (e ω) ((image_member_l e hi he).mpr hωκ)
        (ZF.equinumerous_of_cardinalLessOrEqual hEZF J hκE.2 h)
    exact ZF.hartogs_bound_l J hEZF hκE.1.1 hsmall hκω
  have hηSucc : E.IsCardinalSuccessor J (e η) (e κ) := by
    refine ⟨hηE.1, (image_member_l e hi he).mpr hη.2.1, fun cand hCan hκCan => ?_⟩
    rcases hCan.1.trichotomy hE.1 hηE.1.1 (KP.difference_exists_d hEKP)
        (KP.intersection_exists_d hEKP cand (e η)) with hEq | hCanη | hηCan
    · exact Or.inl (hE.1.eq_of_same_members _ _ hEq).symm
    · obtain ⟨α, hαη, rfl⟩ := (he η cand).mp hCanη
      have hκα : M.mem κ α := (image_member_l e hi he).mp hκCan
      obtain_dep ⟨μ, hμ, _⟩ := ZF.ordinalCardinal_existsUnique hZF I (hη.1.1.mem hαη)
      obtain_dep ⟨F, hF⟩ := hμ.2
      have hF_E := image_bijection_l (hEM := hZF.1) (hPM := KP.exists_pair hKP)
        (hEN := hE.1) (hPN := KP.exists_pair hEKP) e hi he hF
      rcases hμ.1.1.trichotomy hZF.1 hκ.1 (KP.difference_exists_d hKP)
          (KP.intersection_exists_d hKP μ κ) with hEq | hμκ | hκμ
      · have hEq' := hZF.1.eq_of_same_members μ κ hEq
        exact False.elim (hCan.2 (e κ) hκCan ⟨e F, hEq' ▸ hF_E⟩)
      · obtain_dep ⟨inc, hinc⟩ := ZF.exists_inclusionInjection hZF I (hαη |> fun h => hη.1.1.mem h |>.transitive κ hκα)
        obtain_dep ⟨Finv, hFinv⟩ := ZF.exists_inverseBijection hZF I hF
        exact False.elim (ZF.cardinal_not_le_member_l I hZF hκInf.1 hμκ
          (ZF.exists_compositionInjection hZF I hinc hFinv.1))
      · rcases hη.2.2 μ hμ.1 hκμ with rfl | hημ
        · exact False.elim (ZF.cardinal_not_le_member_l I hZF hη.1 hαη ⟨F, hF.1⟩)
        · obtain_dep ⟨inc, hinc⟩ := ZF.exists_inclusionInjection hZF I (hμ.1.1.transitive η hημ)
          exact False.elim (ZF.cardinal_not_le_member_l I hZF hη.1 hαη
            (ZF.exists_compositionInjection hZF I hinc hF.1))
    · exact Or.inr hηCan
  exact_pack ⟨hE, hωE, hκHart, hκE, hηSucc, hηE⟩

end Cardinals

section TwoAtomPoset

/-- 在基数 `κ` 上构造仅含两个非顶等价类 `[one]` 与 `[two]` 的预序 `R_two`。 -/
theorem ma_two_atom_rel_l {M : Structure.{u}} (hZF : M.Models ZF) {ω κ e₀ : M.Domain}
    (hω : M.IsOmega ω)
    (hκ : M.IsInfiniteCardinal (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ω κ)
    (he₀ : ∀ x, ¬ M.mem x e₀) :
    ∃ one two R_two, M.SuccessorOf one e₀ ∧ M.SuccessorOf two one ∧
      M.mem one ω ∧ M.mem two ω ∧ M.mem one κ ∧ M.mem two κ ∧
      one ≠ e₀ ∧ two ≠ e₀ ∧ one ≠ two ∧
      (∀ v, M.mem v R_two → ∃ x y, KPair_d M v x y) ∧
      (∀ x y, Entry_d M x y R_two ↔ M.mem x κ ∧ M.mem y κ ∧
        (y = e₀ ∨ x = y ∨ (x ≠ e₀ ∧ x ≠ two ∧ y ≠ e₀ ∧ y ≠ two))) := by
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  have hωLim := ZF.infiniteCardinal_isLimitOrdinal hZF I hω (ZF.omega_cardinal_l I hZF hω) hκ
  have hωκ := hω.subset_limitOrdinal hKP hωLim
  obtain_dep ⟨e', he', he'ω⟩ := hω.1.1
  have heq₀ : e₀ = e' := hZF.1.eq_of_same_members e₀ e' (fun x => iff_of_false (he₀ x) (he' x))
  have he₀ω : M.mem e₀ ω := heq₀ ▸ he'ω
  obtain_dep ⟨one, hone, honeω⟩ := hω.1.2 e₀ he₀ω
  obtain_dep ⟨two, htwo, htwoω⟩ := hω.1.2 one honeω
  have honeκ : M.mem one κ := hωκ one honeω
  have htwoκ : M.mem two κ := hωκ two htwoω
  have h10 : one ≠ e₀ := fun he => he₀ e₀ (he ▸ hone.predecessor_mem)
  have h20 : two ≠ e₀ := fun he => he₀ one (he ▸ htwo.predecessor_mem)
  have h12 : one ≠ two := fun he =>
    (hω.isOrdinal hKP).wellOrder.linear.irrefl one honeω (he ▸ htwo.predecessor_mem)
  let ρ : Env M 2 := (⟨fun _ => e₀, fun _ => e₀⟩ : Env M 1).push two
  let φ : BinarySchema 2 := {
    code := closedₛ .disj (Formula.extensionalEq .newest (.bound 3))
      (.disj (Formula.extensionalEq (.bound 1) .newest)
        (.conj (.neg (Formula.extensionalEq (.bound 1) (.bound 3)))
          (.conj (.neg (Formula.extensionalEq (.bound 1) (.bound 2)))
            (.conj (.neg (Formula.extensionalEq .newest (.bound 3)))
              (.neg (Formula.extensionalEq .newest (.bound 2))))))) }
  have hφ x y : φ.denote ρ x y ↔
      y = e₀ ∨ x = y ∨ (x ≠ e₀ ∧ x ≠ two ∧ y ≠ e₀ ∧ y ≠ two) := by
    simp only [schema_eval, φ, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
      Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
      Term.eval_bound_two_push, Term.eval_bound_three_push]
    simp only [Term.eval_bound]
    rfl
  obtain_dep ⟨R_two, hGraph, hR_two⟩ := ZF.exists_setRelationOn_of_denote hZF I φ ρ κ
  refine_pack ⟨one, two, R_two, hone, htwo, honeω, htwoω, honeκ, htwoκ, h10, h20, h12, hGraph.1,
    fun x y => (hR_two x y).trans (and_congr_right fun _ => and_congr_right fun _ => hφ x y)⟩

/-- 在任意保持 `∈`-结构的目标模型中，双原子序 `e(R_two)` 在 `e(κ)` 上无条件满足 `ma_good_m`（ω-c.c. 且以 `e(e₀)` 为顶的预序）。 -/
theorem ma_two_atom_good_l {M E : Structure.{u}} (hZF : M.Models ZF) (hE : E.Models ZFC)
    {ω κ e₀ one two R_two : M.Domain}
    (hω : M.IsOmega ω) (he₀κ : M.mem e₀ κ)
    (hone : M.SuccessorOf one e₀) (htwo : M.SuccessorOf two one)
    (htwoω : M.mem two ω) (h10 : one ≠ e₀) (h20 : two ≠ e₀) (h12 : one ≠ two)
    (hR_graph : ∀ v, M.mem v R_two → ∃ x y, KPair_d M v x y)
    (hR : ∀ x y, Entry_d M x y R_two ↔ M.mem x κ ∧ M.mem y κ ∧
      (y = e₀ ∨ x = y ∨ (x ≠ e₀ ∧ x ≠ two ∧ y ≠ e₀ ∧ y ≠ two)))
    (e : M.Domain → E.Domain) (hi : Function.Injective e)
    (he : ∀ a y, E.mem y (e a) ↔ ∃ c, M.mem c a ∧ e c = y) :
    let hEKP := ZF.modelsKP (ZFC.models_zf_l hE)
    let J := kpair_interpretation_l E hE.1 (KP.exists_pair hEKP)
    Preord_d E (e κ) (e R_two) ∧
    (E.mem (e e₀) (e κ) ∧ ∀ y, E.mem y (e κ) → Entry_d E y (e e₀) (e R_two)) ∧
    Ccc_d E J (e ω) (e κ) (e R_two) (e κ) ∧
    ∀ z₁ : E.Domain, Entry_d E z₁ (e one) (e R_two) →
      Entry_d E z₁ (e two) (e R_two) → False := by
  let hEZF := ZFC.models_zf_l hE
  let hEKP := ZF.modelsKP hEZF
  let J := kpair_interpretation_l E hE.1 (KP.exists_pair hEKP)
  have hRE x y : Entry_d E x y (e R_two) ↔ E.mem x (e κ) ∧ E.mem y (e κ) ∧
      (y = e e₀ ∨ x = y ∨ (x ≠ e e₀ ∧ x ≠ e two ∧ y ≠ e e₀ ∧ y ≠ e two)) := by
    constructor
    · intro hxy
      obtain_dep ⟨a, b, hab, rfl, rfl⟩ := (image_entries_l e he hR_graph x y).mp hxy
      obtain_dep ⟨ha, hb, hc⟩ := (hR a b).mp hab
      refine ⟨(image_member_l e hi he).mpr ha, (image_member_l e hi he).mpr hb, ?_⟩
      rcases hc with rfl | rfl | ⟨h1, h2, h3, h4⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨fun h => h1 (hi h), fun h => h2 (hi h),
          fun h => h3 (hi h), fun h => h4 (hi h)⟩)
    · rintro ⟨hx, hy, hc⟩
      obtain ⟨a, ha, rfl⟩ := (he κ x).mp hx
      obtain ⟨b, hb, rfl⟩ := (he κ y).mp hy
      apply (image_entries_l e he hR_graph (e a) (e b)).mpr
      refine ⟨a, b, (hR a b).mpr ⟨ha, hb, ?_⟩, rfl, rfl⟩
      rcases hc with h | h | ⟨h1, h2, h3, h4⟩
      · exact Or.inl (hi h)
      · exact Or.inr (Or.inl (hi h))
      · exact Or.inr (Or.inr ⟨fun h => h1 (congrArg e h), fun h => h2 (congrArg e h),
          fun h => h3 (congrArg e h), fun h => h4 (congrArg e h)⟩)
  refine ⟨⟨fun x hx => (hRE x x).mpr ⟨hx, hx, Or.inr (Or.inl rfl)⟩, ?_⟩,
    ⟨(image_member_l e hi he).mpr he₀κ, fun y hy => (hRE y (e e₀)).mpr
      ⟨hy, (image_member_l e hi he).mpr he₀κ, Or.inl rfl⟩⟩, ?_, ?_⟩
  · intro x y z hx hy hz hxy hyz
    refine (hRE x z).mpr ⟨hx, hz, ?_⟩
    rcases ((hRE y z).mp hyz).2.2 with rfl | rfl | ⟨hyn0, hyn2, hzn0, hzn2⟩
    · exact Or.inl rfl
    · exact ((hRE x y).mp hxy).2.2
    · rcases ((hRE x y).mp hxy).2.2 with hye | rfl | ⟨hxn0, hxn2, _, _⟩
      · exact False.elim (hyn0 hye)
      · exact Or.inr (Or.inr ⟨hyn0, hyn2, hzn0, hzn2⟩)
      · exact Or.inr (Or.inr ⟨hxn0, hxn2, hzn0, hzn2⟩)
  · intro A hAnti
    let ρ : Env E 3 := ((⟨fun _ => e two, fun _ => e e₀⟩ : Env E 1).push (e e₀)).push (e one)
    let φ : BinarySchema 3 := {
      code := closedₛ .disj
        (.conj (Formula.extensionalEq (.bound 1) (.bound 4)) (Formula.extensionalEq .newest (.bound 3)))
        (.conj (.neg (Formula.extensionalEq (.bound 1) (.bound 4))) (Formula.extensionalEq .newest (.bound 2))) }
    have hφ x y : φ.denote ρ x y ↔ (x = e two ∧ y = e e₀) ∨ (x ≠ e two ∧ y = e one) := by
      simp only [schema_eval, φ, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hE.1,
        Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
        Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push]
      simp only [Term.eval_bound]
      rfl
    have he₀_2E : E.mem (e e₀) (e two) :=
      (image_member_l e hi he).mpr ((htwo e₀).mpr (Or.inl hone.predecessor_mem))
    have he₁_2E : E.mem (e one) (e two) :=
      (image_member_l e hi he).mpr htwo.predecessor_mem
    have hSub2ω : E.MemberSubset (e two) (e ω) := fun y hy => by
      obtain ⟨c, hc, rfl⟩ := (he two y).mp hy
      exact (image_member_l e hi he).mpr ((hω.isOrdinal (ZF.modelsKP hZF)).transitive two htwoω c hc)
    obtain_dep ⟨F_A, hF_A⟩ := ZF.exists_setInjectionFromTo_of_denote hEZF J φ ρ (source := A) (target := e two)
      (fun x _ => by
        classical
        by_cases hx : x = e two
        · exact ⟨e e₀, (hφ x (e e₀)).mpr (Or.inl ⟨hx, rfl⟩)⟩
        · exact ⟨e one, (hφ x (e one)).mpr (Or.inr ⟨hx, rfl⟩)⟩)
      (fun _ _ y₁ y₂ h1 h2 => by
        rcases (hφ _ y₁).mp h1 with ⟨hx₁, rfl⟩ | ⟨hx₁, rfl⟩ <;>
          rcases (hφ _ y₂).mp h2 with ⟨hx₂, rfl⟩ | ⟨hx₂, rfl⟩
        · rfl
        · exact False.elim (hx₂ hx₁)
        · exact False.elim (hx₁ hx₂)
        · rfl)
      (fun _ y _ h => by
        rcases (hφ _ y).mp h with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact he₀_2E
        · exact he₁_2E)
      (fun x₁ x₂ y hx₁ hx₂ h1 h2 => by
        rcases (hφ x₁ y).mp h1 with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ <;>
          rcases (hφ x₂ y).mp h2 with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩
        · exact hx1.trans hx2.symm
        · exact False.elim (h10 (hi (hy1.symm.trans hy2).symm))
        · exact False.elim (h10 (hi (hy1.symm.trans hy2)))
        · have hκ1 := (hAnti.1 x₁ hx₁).1
          have hκ2 := (hAnti.1 x₂ hx₂).1
          have hκn1 := (hAnti.1 x₁ hx₁).2
          have hκn2 := (hAnti.1 x₂ hx₂).2
          have hcmp : Cmp_d E (e κ) (e R_two) (e κ) x₁ x₂ := by
            classical
            by_cases hx10 : x₁ = e e₀
            · subst x₁
              exact ⟨x₂, ⟨hκ2, hκn2, (hRE x₂ (e e₀)).mpr ⟨hκ2, (image_member_l e hi he).mpr he₀κ, Or.inl rfl⟩⟩,
                (hRE x₂ x₂).mpr ⟨hκ2, hκ2, Or.inr (Or.inl rfl)⟩⟩
            · by_cases hx20 : x₂ = e e₀
              · subst x₂
                exact ⟨x₁, ⟨hκ1, hκn1, (hRE x₁ x₁).mpr ⟨hκ1, hκ1, Or.inr (Or.inl rfl)⟩⟩,
                  (hRE x₁ (e e₀)).mpr ⟨hκ1, (image_member_l e hi he).mpr he₀κ, Or.inl rfl⟩⟩
              · exact ⟨x₁, ⟨hκ1, hκn1, (hRE x₁ x₁).mpr ⟨hκ1, hκ1, Or.inr (Or.inl rfl)⟩⟩,
                  (hRE x₁ x₂).mpr ⟨hκ1, hκ2, Or.inr (Or.inr ⟨hx10, hx1, hx20, hx2⟩)⟩⟩
          exact hAnti.2 x₁ x₂ hx₁ hx₂ hcmp)
    obtain_dep ⟨inc, hinc⟩ := ZF.exists_inclusionInjection hEZF J hSub2ω
    exact ZF.exists_compositionInjection hEZF J hF_A hinc
  · intro z₁ h1 h2
    have h1' := ((hRE z₁ (e one)).mp h1).2.2
    have h2' := ((hRE z₁ (e two)).mp h2).2.2
    have he10 : e one ≠ e e₀ := fun h => h10 (hi h)
    have he20 : e two ≠ e e₀ := fun h => h20 (hi h)
    have he12 : e one ≠ e two := fun h => h12 (hi h)
    rcases h1' with h0 | rfl | ⟨_, hz12, _, _⟩
    · exact he10 h0
    · rcases h2' with h20' | h12' | ⟨_, _, _, hn22⟩
      · exact he20 h20'
      · exact he12 h12'
      · exact hn22 rfl
    · rcases h2' with h20' | hz12' | ⟨_, _, _, hn22⟩
      · exact he20 h20'
      · exact hz12 hz12'
      · exact hn22 rfl

/-- 由 `R_two` 构造任务空间中的 ground 任务 `τ_two`，并用恒等顶条件 `{e₀}` 对每对 `u ∈ R_two` 决定隶属。 -/
theorem ma_two_atom_task_l {M : Structure.{u}} (hZF : M.Models ZF) {ω κ e₀ B_dec T_sp K_sq R_two : M.Domain}
    (hω : M.IsOmega ω) (he₀ : ∀ x, ¬ M.mem x e₀)
    (he₀B : M.mem e₀ B_dec)
    (hTsp : ∀ τ, M.mem τ T_sp ↔ Ma_task_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF)))
      ω K_sq B_dec τ) :
    ∃ τ_two, M.mem τ_two T_sp ∧
      (∀ u D, Entry_d M u D τ_two ↔ M.mem u K_sq ∧
        (((∃ x y, M.mem x κ ∧ M.mem y κ ∧ KPair_d M u x y ∧ Entry_d M x y R_two) ∧ ∀ z, M.mem z D ↔ z = e₀) ∨
         ((¬ ∃ x y, M.mem x κ ∧ M.mem y κ ∧ KPair_d M u x y ∧ Entry_d M x y R_two) ∧ ∀ z, ¬ M.mem z D))) := by
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  obtain_dep ⟨S_one, hS_one⟩ := KP.exists_singleton hKP e₀
  obtain_dep ⟨PowB, hPowB⟩ := ZF.exists_powerSet hZF B_dec
  let ρ : Env M 3 := ((⟨fun _ => κ, fun _ => κ⟩ : Env M 1).push R_two).push e₀
  let φ : BinarySchema 3 := {
    code := closedₛ .disj
      (.conj (.existsE (.existsE (.conj (.mem (.bound 1) (.bound 6))
        (.conj (.mem .newest (.bound 6))
          (.conj (kpair_m (.bound 3) (.bound 1) .newest) (entry_m (.bound 1) .newest (.bound 5)))))))
        (.forallE (.iff (.mem .newest (.bound 1)) (Formula.extensionalEq .newest (.bound 3)))))
      (.conj (.neg (.existsE (.existsE (.conj (.mem (.bound 1) (.bound 6))
        (.conj (.mem .newest (.bound 6))
          (.conj (kpair_m (.bound 3) (.bound 1) .newest) (entry_m (.bound 1) .newest (.bound 5))))))))
        (.forallE (.neg (.mem .newest (.bound 1))))) }
  have hφ u D : φ.denote ρ u D ↔
      ((∃ x y, M.mem x κ ∧ M.mem y κ ∧ KPair_d M u x y ∧ Entry_d M x y R_two) ∧
        ∀ z, M.mem z D ↔ z = e₀) ∨
      ((¬ ∃ x y, M.mem x κ ∧ M.mem y κ ∧ KPair_d M u x y ∧ Entry_d M x y R_two) ∧
        ∀ z, ¬ M.mem z D) := by
    simp only [schema_eval, φ, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_exists_iff, Formula.satisfies_forall_iff,
      Formula.satisfies_iff_iff, Formula.satisfies_mem_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
      entry_sat_l M hZF.1, kpair_sat_l M hZF.1,
      Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
      Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push,
      Term.eval_bound_five_push, Term.eval_bound_six_push]
    simp only [Term.eval_bound]
    rfl
  obtain_dep ⟨τ_two, hFn, hτ⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := K_sq) (target := PowB)
    (fun u _ => by
      classical
      by_cases hex : ∃ x y, M.mem x κ ∧ M.mem y κ ∧ KPair_d M u x y ∧ Entry_d M x y R_two
      · exact ⟨S_one, (hφ u S_one).mpr (Or.inl ⟨hex, hS_one⟩)⟩
      · exact ⟨e₀, (hφ u e₀).mpr (Or.inr ⟨hex, he₀⟩)⟩)
    (fun u _ D₁ D₂ h1 h2 => by
      rcases (hφ u D₁).mp h1 with ⟨hx₁, hs₁⟩ | ⟨hx₁, hs₁⟩ <;>
        rcases (hφ u D₂).mp h2 with ⟨hx₂, hs₂⟩ | ⟨hx₂, hs₂⟩
      · exact hZF.1.eq_of_same_members D₁ D₂ (fun z => (hs₁ z).trans (hs₂ z).symm)
      · exact False.elim (hx₂ hx₁)
      · exact False.elim (hx₁ hx₂)
      · exact hZF.1.eq_of_same_members D₁ D₂ (fun z => iff_of_false (hs₁ z) (hs₂ z)))
    (fun _ D _ h => by
      apply (hPowB D).mpr
      rcases (hφ _ D).mp h with ⟨_, hs⟩ | ⟨_, hs⟩
      · intro z hz
        exact ((hs z).mp hz).symm ▸ he₀B
      · intro z hz
        exact False.elim (hs z hz))
  have hTmem : M.mem τ_two T_sp := by
    refine (hTsp τ_two).mpr ⟨hFn.1, hFn.2.1, fun u D huD => ?_⟩
    obtain_dep ⟨_, hs⟩ := (hτ u D).mp huD
    rcases (hφ u D).mp hs with ⟨_, hs'⟩ | ⟨_, hs'⟩
    · refine ⟨fun z hz => ((hs' z).mp hz).symm ▸ he₀B, ?_⟩
      obtain_dep ⟨e', _, he'ω⟩ := hω.1.1
      obtain_dep ⟨cp, hcp⟩ := I.total e₀ e'
      obtain_dep ⟨g, hg⟩ := KP.exists_singleton hKP cp
      refine ⟨g, ⟨⟨fun v hv => ⟨e₀, e', ((hg v).mp hv) ▸ hcp⟩,
        fun x y₁ y₂ ⟨v₁, hc1, hv1⟩ ⟨v₂, hc2, hv2⟩ => by
          have e1 := (hg v₁).mp hv1; have e2 := (hg v₂).mp hv2
          subst v₁; subst v₂
          exact (I.injective hc1 hc2).2⟩, fun x => ⟨fun hx => by
            have heq := (hs' x).mp hx
            exact heq ▸ ⟨e', cp, hcp, (hg cp).mpr rfl⟩,
        fun ⟨_, v, hcv, hvg⟩ => by
          have ev := (hg v).mp hvg; subst v
          exact (hs' x).mpr (I.injective hcv hcp).1⟩, fun x hx => by
            have heq := (hs' x).mp hx
            exact heq ▸ ⟨e', he'ω, cp, hcp, (hg cp).mpr rfl⟩⟩,
        fun x₁ x₂ y ⟨v₁, hc1, hv1⟩ ⟨v₂, hc2, hv2⟩ => by
        have e1 := (hg v₁).mp hv1; have e2 := (hg v₂).mp hv2
        subst v₁; subst v₂
        exact (I.injective hc1 hcp).1.trans (I.injective hc2 hcp).1.symm⟩
    · exact ⟨fun z hz => False.elim (hs' z hz),
        ZF.finite_countable_l I hZF hω (ZF.finite_empty_l I hZF hω hs')⟩
  refine ⟨τ_two, hTmem, fun u D => (hτ u D).trans (and_congr_right fun _ => hφ u D)⟩

/-- 解码名称 `T_dec` 在任意阶段泛型 `U` 下的精确求值刻画。 -/
theorem ma_dec_rel_val_l {M : Structure.{u}} (hZF : M.Models ZF) {B R e₀ κ K_sq P_chk G_pair τ T_dec : M.Domain}
    (O : Cond_order_d M B R B)
    (hPair : Check_pair_d M (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) e₀ κ K_sq P_chk G_pair)
    (hDec : Ma_dec_rel_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) B G_pair τ T_dec)
    {U : M.Domain → Prop} (hU : Generic_d M B R B U)
    (e : M.Domain → (extension_l M hZF B R B U).Domain)
    (he : ∀ a y, (extension_l M hZF B R B U).mem y (e a) ↔ ∃ c, M.mem c a ∧ e c = y)
    (hv : ∀ a s, Check_d M e₀ a s → Qval_d M B R B U s (e a))
    {V_dec : (extension_l M hZF B R B U).Domain} (hVd : Qval_d M B R B U T_dec V_dec) :
    let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
    (∀ w, (extension_l M hZF B R B U).mem w V_dec ↔
      ∃ u S p, M.mem u K_sq ∧ M.PairMember I u S τ ∧ M.mem p S ∧ U p ∧ e u = w) ∧
    (∀ z₁ z₂, Entry_d (extension_l M hZF B R B U) z₁ z₂ V_dec ↔
      ∃ x y u S p, M.mem x κ ∧ M.mem y κ ∧ KPair_d M u x y ∧ e x = z₁ ∧ e y = z₂ ∧
        M.PairMember I u S τ ∧ M.mem p S ∧ U p) := by
  let hKP := ZF.modelsKP hZF
  let E := extension_l M hZF B R B U
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  have hm w : E.mem w V_dec ↔
      ∃ u S p, M.mem u K_sq ∧ M.PairMember I u S τ ∧ M.mem p S ∧ U p ∧ e u = w := by
    constructor
    · intro hw
      obtain_dep ⟨π, p, hpT, hpU, hπw⟩ := (qval_mem_l O hZF hU hVd).mp hw
      obtain_dep ⟨v, hvp, hvT⟩ := hpT
      obtain_dep ⟨u, π', S, p', hv', huπ, huS, hpS, _⟩ := (hDec v).mp hvT
      obtain ⟨hπeq, hpeq⟩ := kpair_injective_l M hvp hv'
      obtain_dep ⟨huK, huchk⟩ := (hPair.2.2.2 u π').mp huπ
      exact_pack ⟨u, S, p, huK, huS, hpeq ▸ hpS, hpU, qval_unique_l (hv u π' huchk) (hπeq ▸ hπw)⟩
    · rintro ⟨u, S, p, huK, huS, hpS, hpU, rfl⟩
      obtain_dep ⟨π, _, huπ⟩ := hPair.2.2.1.1.1.2.2 u huK
      obtain_dep ⟨v, hvp⟩ := I.total π p
      have hvT : M.mem v T_dec := (hDec v).mpr ⟨u, π, S, p, hvp, huπ, huS, hpS, (hU.proper p hpU).1⟩
      exact (qval_mem_l O hZF hU hVd).mpr ⟨π, p, ⟨v, hvp, hvT⟩, hpU, hv u π ((hPair.2.2.2 u π).mp huπ).2⟩
  refine ⟨hm, fun z₁ z₂ => ⟨?_, ?_⟩⟩
  · rintro ⟨w, hwkp, hwV⟩
    obtain_dep ⟨u, S, p, huK, huS, hpS, hpU, rfl⟩ := (hm w).mp hwV
    obtain_dep ⟨x, hxκ, y, hyκ, hukp⟩ := (hPair.1 u).mp huK
    obtain ⟨rfl, rfl⟩ := kpair_injective_l E (image_kpair_l e he hukp) hwkp
    exact_pack ⟨x, y, u, S, p, hxκ, hyκ, hukp, rfl, rfl, huS, hpS, hpU⟩
  · rintro ⟨x, y, u, S, p, hxκ, hyκ, hukp, rfl, rfl, huS, hpS, hpU⟩
    exact ⟨e u, image_kpair_l e he hukp,
      (hm (e u)).mpr ⟨u, S, p, (hPair.1 u).mpr ⟨x, hxκ, y, hyκ, hukp⟩, huS, hpS, hpU, rfl⟩⟩

/-- 沿保序集合双射 `F : C ≃ D` 回拉泛型滤子 `G` 至 `(C, S)`。 -/
theorem bijection_pull_generic_l {M : Structure.{u}} (hZF : M.Models ZF) {C S D V F : M.Domain}
    (L : Cond_order_d M C S C) (_O : Cond_order_d M D V D)
    (hBij : M.IsSetBijectionFromTo (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) F C D)
    (hOrd : ∀ c d p q, Entry_d M c p F → Entry_d M d q F → (Entry_d M p q V ↔ Entry_d M c d S))
    {G : M.Domain → Prop} (hG : Generic_d M D V D G) :
    Generic_d M C S C (fun c => M.mem c C ∧ ∃ q, Entry_d M c q F ∧ G q) := by
  let hKP := ZF.modelsKP hZF
  refine ⟨fun c hc => ⟨hc.1, fun he => KP.mem_irrefl_d hKP C (he ▸ hc.1)⟩, ?_, ?_, ?_, ?_⟩
  · obtain_dep ⟨q, hq⟩ := hG.inhabited
    obtain_dep ⟨c, hcC, hcq⟩ := hBij.2 q (hG.proper q hq).1
    exact ⟨c, hcC, q, hcq, hq⟩
  · rintro c d ⟨_, q, hcq, hq⟩ hd hcd
    obtain_dep ⟨p, hpD, hdp⟩ := hBij.1.1.2.2 d hd
    exact ⟨hd, p, hdp, hG.upward q p hq hpD ((hOrd c d q p hcq hdp).mpr hcd)⟩
  · rintro c₁ c₂ ⟨_, q₁, hcq₁, hq₁⟩ ⟨_, q₂, hcq₂, hq₂⟩
    obtain_dep ⟨r, hr, hr₁, hr₂⟩ := hG.directed q₁ q₂ hq₁ hq₂
    obtain_dep ⟨c, hcC, hcr⟩ := hBij.2 r (hG.proper r hr).1
    exact ⟨c, ⟨hcC, r, hcr, hr⟩, (hOrd c c₁ r q₁ hcr hcq₁).mp hr₁, (hOrd c c₂ r q₂ hcr hcq₂).mp hr₂⟩
  · intro c ⟨hcC, q, hcq, hq⟩ E hE
    let ρ : Env M 2 := (⟨fun _ => F, fun _ => F⟩ : Env M 1).push E
    let φ : UnarySchema 2 := {
      code := closedₛ .existsE (.conj (.mem .newest (.bound 2)) (entry_m .newest (.bound 1) (.bound 3))) }
    obtain_dep ⟨E', hE'⟩ := ZF.separation_exists_d hZF φ ρ D
    have specE' y : M.mem y E' ↔ M.mem y D ∧ ∃ a, M.mem a E ∧ Entry_d M a y F := by
      refine (hE' y).trans (and_congr_right fun _ => ?_)
      simp only [schema_read, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_mem_iff, entry_sat_l M hZF.1,
        Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
        Term.eval_bound_two_push, Term.eval_bound_three_push]
      simp only [Term.eval_bound]
      rfl
    have hDenE' : Dense_d M D V D (fun y => M.mem y E') q := by
      intro y hyq
      obtain_dep ⟨a, haC, hay⟩ := hBij.2 y hyq.1
      have hba : Below_d M C S C a c :=
        ⟨haC, fun he => KP.mem_irrefl_d hKP C (he ▸ haC), (hOrd a c y q hay hcq).mp hyq.2.2⟩
      obtain_dep ⟨b, hbB, hbE⟩ := hE a (below_trans_l L hcC hba (below_refl_l L hcC (fun he => KP.mem_irrefl_d hKP C (he ▸ hcC))))
      obtain_dep ⟨w, hwD, hbw⟩ := hBij.1.1.2.2 b hbB.1
      exact ⟨w, ⟨hwD, fun he => KP.mem_irrefl_d hKP D (he ▸ hwD), (hOrd b a w y hbw hay).mpr hbB.2.2⟩,
        (specE' w).mpr ⟨hwD, b, hbE, hbw⟩⟩
    obtain_dep ⟨r, hr, hrE'⟩ := hG.meets q hq E' (fun y hy => hDenE' y hy)
    obtain_dep ⟨_, d, hdE, hdr⟩ := (specE' r).mp hrE'
    exact ⟨d, ⟨hBij.1.1.input_mem_of_pairMember hdr, r, hdr, hr⟩, hdE⟩

/-- 在单步 `α ∈ η` 处把 `{⟨α, c⟩}`（`Check_d M e₀ v₀ c`）拼接到 `p ∈ D_η`（`α ∉ Coord_d p`）下。 -/
theorem ma_stage_splice_two_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ η e₀ A_κ K_sq P_chk G_pair T_triv Φ F H sη D_η V_η p α v₀ c : M.Domain}
    (hω : M.IsOmega ω)
    (hκ : M.IsInfiniteCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ)
    (hη : M.IsInfiniteCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω η)
    (hΦ : M.IsSetFunction (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) Φ)
    (he₀ : ∀ x, ¬ M.mem x e₀) (hA : Check_d M e₀ κ A_κ)
    (hPair : Check_pair_d M (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      e₀ κ K_sq P_chk G_pair)
    (hTriv : Check_d M e₀ K_sq T_triv)
    (hsη : M.SuccessorOf sη η)
    (hIter : Row_iteration_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      false ω e₀ ma_iter_rule_s (ma_iter_rule_env_l Φ A_κ G_pair T_triv) sη F H)
    (hDη : Entry_d M η D_η F) (hVη : Entry_d M η V_η H)
    (hpD : M.mem p D_η) (hαη : M.mem α η)
    (hpNoα : ∀ s, ¬ Entry_d M α s p)
    (hv₀κ : M.mem v₀ κ) (hc_chk : Check_d M e₀ v₀ c) :
    ∃ s_α D_sα V_sα q r, M.SuccessorOf s_α α ∧
      Entry_d M s_α D_sα F ∧ Entry_d M s_α V_sα H ∧
      M.mem q D_sα ∧ Row_append_d M α e₀ e₀ c q ∧
      M.mem r D_η ∧ Entry_d M r p V_η ∧ Entry_d M r q V_η ∧
      ∀ β s, Entry_d M β s r → β = α ∨ Entry_d M β s p := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  have hRule := ma_iter_rule_l hZF hω hκ hΦ he₀ hA hPair hTriv
  have hωκ := hω.subset_limitOrdinal hKP (ZF.infiniteCardinal_isLimitOrdinal hZF I hω (ZF.omega_cardinal_l I hZF hω) hκ)
  obtain_dep ⟨e', he', he'ω⟩ := hω.1.1
  have heq₀ : e₀ = e' := hZF.1.eq_of_same_members e₀ e' (fun x => iff_of_false (he₀ x) (he' x))
  have he₀κ : M.mem e₀ κ := heq₀ ▸ hωκ e' he'ω
  obtain ⟨s_α, hs_α⟩ := KP.exists_successor hKP α
  have hsα_η : M.mem s_α η := infinite_cardinal_succ_mem_l hZF I hω hη hαη hs_α
  have hsα_sη : M.mem s_α sη := (hsη s_α).mpr (Or.inl hsα_η)
  obtain ⟨D_sα, hD_sα⟩ := (hIter.1.conditions.2.2 s_α).mp hsα_sη
  obtain ⟨V_sα, hV_sα⟩ := (hIter.1.relations.2.2 s_α).mp hsα_sη
  obtain_dep ⟨A_st, C_st, hAF, hCH, hIter', hAct⟩ := row_iteration_step_l hZF hω hRule hIter hD_sα hV_sα
  obtain_dep ⟨D₁, V₁, hDen₁, _, _⟩ := hRule s_α A_st C_st e₀ hIter'.1 hIter'.2.1 ⟨α, hs_α⟩
  obtain_dep ⟨_, _, _, _, hActUniq⟩ := row_action_l hZF hω hRule hIter'.1 hIter'.2.1
  obtain_dep ⟨hDeq, hVeq⟩ := hActUniq D_sα V_sα hAct
  obtain ⟨hD1eq, hV1eq⟩ := hActUniq D₁ V₁ (Or.inl ⟨⟨α, hs_α⟩, by
    rw [row_rule_env_cons_l (ma_iter_rule_env_l Φ A_κ G_pair T_triv) s_α A_st C_st e₀]
    exact hDen₁⟩)
  have hDen_s : ma_iter_rule_s.denote (row_rule_env_l (ma_iter_rule_env_l Φ A_κ G_pair T_triv) s_α A_st C_st e₀) D_sα V_sα :=
    (hDeq.trans hD1eq.symm) ▸ (hVeq.trans hV1eq.symm) ▸ hDen₁
  obtain_dep ⟨α', B_α, R_α, _, T_step, hsα', hBα_A, hRα_C, _, hStep, W, C_two, S_two, hW, hTwo, hRepr⟩ :=
    (ma_iter_rule_denote_l I hZF.1 Φ A_κ G_pair T_triv s_α A_st C_st e₀ D_sα V_sα).mp hDen_s
  have hαeq : α' = α := successor_predecessor_unique_l (hE := hZF.1)
    (KP.successor_isOrdinal hKP (hη.1.1.mem hαη) hs_α) hsα' hs_α
  subst α'
  have hBα_F : Entry_d M α B_α F := ((hAF.2 α B_α).mp hBα_A).2
  have hRα_H : Entry_d M α R_α H := ((hCH.2 α R_α).mp hRα_C).2
  have hStage_α := hIter.1.stages α B_α R_α hBα_F hRα_H
  have hSub_αη : M.MemberSubset α η := hη.1.1.transitive α hαη
  have hSub_sαη : M.MemberSubset s_α η := fun z hz => by
    rcases (hs_α z).mp hz with hzα | hSame
    · exact hSub_αη z hzα
    · exact (hZF.1.eq_of_same_members z α hSame) ▸ hαη
  have hLink_α := hIter.1.links α η B_α R_α D_η V_η hBα_F hRα_H hDη hVη hSub_αη
  have hLink_sα := hIter.1.links s_α η D_sα V_sα D_η V_η hD_sα hV_sα hDη hVη hSub_sαη
  obtain_dep ⟨a, _, has⟩ := hLink_sα.restrict p hpD
  obtain_dep ⟨a₀, ha₀_Bα, ha₀s⟩ := hLink_α.restrict p hpD
  have ha_α_res : M.IsRestrictionOf I a p α := ⟨has.1, fun i s => by
    refine ⟨fun his => ?_, fun ⟨hiα, his⟩ => (has.2 i s).mpr ⟨(hs_α i).mpr (Or.inl hiα), his⟩⟩
    obtain ⟨hisα, hisp⟩ := (has.2 i s).mp his
    rcases (hs_α i).mp hisα with hiα | hsame
    · exact ⟨hiα, hisp⟩
    · exact False.elim (hpNoα s ((hZF.1.eq_of_same_members i α hsame) ▸ hisp))⟩
  have haeq : a = a₀ := ha_α_res.eq hZF.1 ha₀s
  subst a₀
  have hc_W : M.mem c W := (supp_entry_l M hW.closed hW.left
    ((check_entry_l M hZF.1 (check_ind_l M hZF) (KP.exists_pair hKP) hA c e₀).mpr
      ⟨rfl, v₀, hv₀κ, hc_chk⟩)).1
  have hForces := ma_step_rel_forces_l hStage_α.order hZF he₀ hStage_α.base he₀κ hA hPair hTriv hStep
  have heName : Name_d M B_α e₀ := check_name_l M (check_range_l M hZF) hStage_α.base (check_empty_l hZF he₀)
  have hAName : Name_d M B_α A_κ := check_name_l M (check_range_l M hZF) hStage_α.base hA
  have hTName : Name_d M B_α T_step := ma_step_rel_name_l hZF I hStage_α.base hPair hTriv hStep
  have hcName : Name_d M B_α c := ⟨W, hc_W, hTwo.closed⟩
  have ha_nz : a ≠ B_α := fun he => KP.mem_irrefl_d hKP B_α (he ▸ ha₀_Bα)
  have he₀_nz : e₀ ≠ B_α := fun he => KP.mem_irrefl_d hKP B_α (he ▸ hStage_α.base)
  have hMem_a : Mem_force_d M B_α R_α B_α a c A_κ :=
    check_mem_force_l hStage_α.order hZF hStage_α.base hc_chk hA ha₀_Bα (hStage_α.top a ha₀_Bα) hv₀κ
  have hMem_e₀ : Mem_force_d M B_α R_α B_α e₀ c A_κ :=
    check_mem_force_l hStage_α.order hZF hStage_α.base hc_chk hA hStage_α.base (hStage_α.top e₀ hStage_α.base) hv₀κ
  have hNames_ord : ∀ v : Term 2, Name_d M B_α (v.eval (ord_env_l M A_κ T_step)) := fun v => by
    cases v with
    | free _ => exact hTName
    | bound i => exact Fin.cases hAName (fun _ => hTName) i
  have hNames_top : ∀ v : Term 3, Name_d M B_α (v.eval (top_env_l A_κ T_step e₀)) := fun v => by
    cases v with
    | free _ => exact hTName
    | bound i => exact Fin.cases heName (Fin.cases hAName (fun _ => hTName)) i
  have hPre_a := (forces_regular_l hStage_α.order hZF _ _ hNames_ord).1 e₀ a hStage_α.base
    ⟨ha₀_Bα, ha_nz, hStage_α.top a ha₀_Bα⟩ hForces.2.1
  have hTop_a := (forces_regular_l hStage_α.order hZF _ _ hNames_top).1 e₀ a hStage_α.base
    ⟨ha₀_Bα, ha_nz, hStage_α.top a ha₀_Bα⟩ hForces.2.2.1
  have hcc_a : Rel_force_d M B_α R_α B_α T_step a c c :=
    (forced_preord_l hStage_α.order hZF hAName hTName ha₀_Bα ha_nz hPre_a).1 c hcName hMem_a
  have hce₀_a : Rel_force_d M B_α R_α B_α T_step a c e₀ :=
    (forced_top_l hStage_α.order hZF hAName hTName heName ha₀_Bα ha_nz hTop_a).2 c hcName hMem_a
  obtain_dep ⟨c_q, hc_q⟩ := I.total e₀ c
  have hcq_C : M.mem c_q C_two := (two_step_mem_l hTwo hc_q).mpr ⟨hc_W, ⟨hStage_α.base, he₀_nz, hStage_α.top e₀ hStage_α.base⟩, hMem_e₀⟩
  obtain_dep ⟨c_q', hc_q'⟩ := I.total a c
  have hcq'_C : M.mem c_q' C_two := (two_step_mem_l hTwo hc_q').mpr ⟨hc_W, ⟨ha₀_Bα, ha_nz, hStage_α.top a ha₀_Bα⟩, hMem_a⟩
  obtain_dep ⟨c_a, hc_a⟩ := I.total a e₀
  obtain_dep ⟨_, _, hW_eq⟩ := hW
  have he₀_W : M.mem e₀ W := (hW_eq e₀).mpr fun v hv => False.elim (he₀ v hv)
  have hca_C : M.mem c_a C_two := (two_step_mem_l hTwo hc_a).mpr
    ⟨he₀_W, ⟨ha₀_Bα, ha_nz, hStage_α.top a ha₀_Bα⟩,
      (forced_top_l hStage_α.order hZF hAName hTName heName ha₀_Bα ha_nz hTop_a).1⟩
  obtain_dep ⟨q, hq_app⟩ := row_append_exists_l M hKP α e₀ e₀ c
  obtain_dep ⟨q', hq'_app⟩ := row_append_exists_l M hKP α e₀ a c
  have hq_D : M.mem q D_sα := (hRepr.conditions q).mpr ⟨c_q, hcq_C, e₀, c, hc_q, hq_app⟩
  have hq'_D : M.mem q' D_sα := (hRepr.conditions q').mpr ⟨c_q', hcq'_C, a, c, hc_q', hq'_app⟩
  have hLe_q'q : Entry_d M q' q V_sα := (hRepr.relation q' q).mpr
    ⟨c_q', c_q, hcq'_C, hcq_C, ⟨a, c, hc_q', hq'_app⟩, ⟨e₀, c, hc_q, hq_app⟩,
      (two_step_le_l hTwo hcq'_C hcq_C hc_q' hc_q).mpr ⟨⟨ha₀_Bα, ha_nz, hStage_α.top a ha₀_Bα⟩, hcc_a⟩⟩
  have hLe_q'a : Entry_d M q' a V_sα := (hRepr.relation q' a).mpr
    ⟨c_q', c_a, hcq'_C, hca_C, ⟨a, c, hc_q', hq'_app⟩, ⟨a, e₀, hc_a, Or.inl ⟨rfl, rfl⟩⟩,
      (two_step_le_l hTwo hcq'_C hca_C hc_q' hc_a).mpr ⟨below_refl_l hStage_α.order ha₀_Bα ha_nz, hce₀_a⟩⟩
  obtain_dep ⟨r, hr_spl⟩ := row_splice_exists_l M hZF s_α q' p
  obtain_dep ⟨hr_Dη, hrp, hrq'⟩ := hLink_sα.splice p a q' r hpD has hq'_D hLe_q'a hr_spl
  have hStage_η := hIter.1.stages η D_η V_η hDη hVη
  have hq_Dη := hLink_sα.mem q hq_D
  have hq'_Dη := hLink_sα.mem q' hq'_D
  have hqq'_η := (hLink_sα.order q' q hq'_D hq_D).mpr hLe_q'q
  refine_pack ⟨s_α, D_sα, V_sα, q, r, hs_α, hD_sα, hV_sα, hq_D, hq_app, hr_Dη, hrp,
    hStage_η.order.trans r q' q hr_Dη hq'_Dη hq_Dη hrq' hqq'_η, fun β s hβsr => ?_⟩
  rcases (row_splice_entry_l M hr_spl β s).mp hβsr with hq'ent | ⟨hpent, _⟩
  · rcases (row_append_entry_l M hq'_app β s).mp hq'ent with haent | ⟨_, rfl, _⟩
    · exact Or.inr ((has.2 β s).mp haent).2
    · exact Or.inl rfl
  · exact Or.inr hpent

end TwoAtomPoset

section ContinuumBounds

/-- 若在 `α ∈ Φ⁻¹(τ_two)` 处同时接纳 `{⟨α, c_one⟩}` 与 `{⟨α, c_two⟩}`，第二阶段泛型的有向性与 `ma_two_atom_good_l` 矛盾。 -/
private theorem ma_two_atom_contradiction_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ η e₀ A_κ K_sq P_chk G_pair T_triv Φ F H sη D_η V_η τ_two R_two one two c_one c_two α q₁ q₂ : M.Domain}
    {G_η : M.Domain → Prop}
    (hω : M.IsOmega ω)
    (hκ : M.IsInfiniteCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ)
    (hη : M.IsInfiniteCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω η)
    (hΦ : M.IsSetFunction (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) Φ)
    (he₀ : ∀ x, ¬ M.mem x e₀) (he₀κ : M.mem e₀ κ) (hA : Check_d M e₀ κ A_κ)
    (hPair : Check_pair_d M (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      e₀ κ K_sq P_chk G_pair)
    (hTriv : Check_d M e₀ K_sq T_triv)
    (hOne : M.SuccessorOf one e₀) (hTwo_ord : M.SuccessorOf two one) (htwoω : M.mem two ω)
    (h10 : one ≠ e₀) (h20 : two ≠ e₀) (h12 : one ≠ two)
    (honeκ : M.mem one κ) (htwoκ : M.mem two κ)
    (hc₁ : Check_d M e₀ one c_one) (hc₂ : Check_d M e₀ two c_two)
    (hR_graph : ∀ v, M.mem v R_two → ∃ x y, KPair_d M v x y)
    (hR_two : ∀ x y, Entry_d M x y R_two ↔ M.mem x κ ∧ M.mem y κ ∧
      (y = e₀ ∨ x = y ∨ (x ≠ e₀ ∧ x ≠ two ∧ y ≠ e₀ ∧ y ≠ two)))
    (hτ_two : ∀ u D, Entry_d M u D τ_two ↔ M.mem u K_sq ∧
      (((∃ x y, M.mem x κ ∧ M.mem y κ ∧ KPair_d M u x y ∧ Entry_d M x y R_two) ∧ ∀ z, M.mem z D ↔ z = e₀) ∨
       ((¬ ∃ x y, M.mem x κ ∧ M.mem y κ ∧ KPair_d M u x y ∧ Entry_d M x y R_two) ∧ ∀ z, ¬ M.mem z D)))
    (hsη : M.SuccessorOf sη η)
    (hIter : Row_iteration_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      false ω e₀ ma_iter_rule_s (ma_iter_rule_env_l Φ A_κ G_pair T_triv) sη F H)
    (hDη : Entry_d M η D_η F) (hVη : Entry_d M η V_η H) (hGη : Generic_d M D_η V_η D_η G_η)
    (hαη : M.mem α η) (hαΦ : Entry_d M α τ_two Φ)
    (hq₁_app : Row_append_d M α e₀ e₀ c_one q₁) (hq₂_app : Row_append_d M α e₀ e₀ c_two q₂)
    (hq₁_G : G_η q₁) (hq₂_G : G_η q₂) : False := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  have hRule := ma_iter_rule_l hZF hω hκ hΦ he₀ hA hPair hTriv
  obtain ⟨s_α, hs_α⟩ := KP.exists_successor hKP α
  have hsα_η : M.mem s_α η := infinite_cardinal_succ_mem_l hZF I hω hη hαη hs_α
  have hsα_sη : M.mem s_α sη := (hsη s_α).mpr (Or.inl hsα_η)
  obtain ⟨D_sα, hD_sα⟩ := (hIter.1.conditions.2.2 s_α).mp hsα_sη
  obtain ⟨V_sα, hV_sα⟩ := (hIter.1.relations.2.2 s_α).mp hsα_sη
  obtain_dep ⟨A_st, C_st, hAF, hCH, hIter', hAct⟩ := row_iteration_step_l hZF hω hRule hIter hD_sα hV_sα
  obtain_dep ⟨D₁, V₁, hDen₁, _, _⟩ := hRule s_α A_st C_st e₀ hIter'.1 hIter'.2.1 ⟨α, hs_α⟩
  obtain_dep ⟨_, _, _, _, hActUniq⟩ := row_action_l hZF hω hRule hIter'.1 hIter'.2.1
  obtain_dep ⟨hDeq, hVeq⟩ := hActUniq D_sα V_sα hAct
  obtain ⟨hD1eq, hV1eq⟩ := hActUniq D₁ V₁ (Or.inl ⟨⟨α, hs_α⟩, by
    rw [row_rule_env_cons_l (ma_iter_rule_env_l Φ A_κ G_pair T_triv) s_α A_st C_st e₀]
    exact hDen₁⟩)
  have hDen_s : ma_iter_rule_s.denote (row_rule_env_l (ma_iter_rule_env_l Φ A_κ G_pair T_triv) s_α A_st C_st e₀) D_sα V_sα :=
    (hDeq.trans hD1eq.symm) ▸ (hVeq.trans hV1eq.symm) ▸ hDen₁
  obtain_dep ⟨α', B_α, R_α, τ_α, T_step, hsα', hBα_A, hRα_C, hτα_Φ, hStep, W, C_two, S_two, hW, hTwo, hRepr⟩ :=
    (ma_iter_rule_denote_l I hZF.1 Φ A_κ G_pair T_triv s_α A_st C_st e₀ D_sα V_sα).mp hDen_s
  have hαeq : α' = α := successor_predecessor_unique_l (hE := hZF.1)
    (KP.successor_isOrdinal hKP (hη.1.1.mem hαη) hs_α) hsα' hs_α
  subst α'
  have hτα_eq : τ_α = τ_two := by
    rcases hτα_Φ with h | ⟨hno, _⟩
    · exact hΦ.2 α τ_α τ_two h hαΦ
    · exact False.elim (hno ⟨τ_two, hαΦ⟩)
  subst τ_α
  have hBα_F : Entry_d M α B_α F := ((hAF.2 α B_α).mp hBα_A).2
  have hRα_H : Entry_d M α R_α H := ((hCH.2 α R_α).mp hRα_C).2
  have hStage_α := hIter.1.stages α B_α R_α hBα_F hRα_H
  have hStage_sα := hIter.1.stages s_α D_sα V_sα hD_sα hV_sα
  have hSub_sαη : M.MemberSubset s_α η := fun z hz => by
    rcases (hs_α z).mp hz with hzα | hSame
    · exact hη.1.1.transitive α hαη z hzα
    · exact (hZF.1.eq_of_same_members z α hSame) ▸ hαη
  have hLink_sα := hIter.1.links s_α η D_sα V_sα D_η V_η hD_sα hV_sα hDη hVη hSub_sαη
  obtain_dep ⟨G_emb, hG_emb, hReg_emb⟩ := row_link_embed_l hZF hLink_sα
  have hPull_inh := hReg_emb.pull_inhabited_l hStage_sα.order hZF hGη
  have hG_sα := reg_generic_l hStage_sα.order (hIter.1.stages η D_η V_η hDη hVη).order hZF hReg_emb hGη hPull_inh
  obtain_dep ⟨F_two, hF_two_bij, hF_two_ed, hF_two_ord⟩ := row_repr_map_l hZF hTwo hStage_α.rows hRepr
  have hL_two : Cond_order_d M C_two S_two C_two := row_repr_order_l hZF hTwo hStage_α.rows hRepr hStage_sα.order
  let V_two := fun c => M.mem c C_two ∧ ∃ q, Entry_d M c q F_two ∧ Pull_generic_d M G_emb G_η q
  have hV_two : Generic_d M C_two S_two C_two V_two :=
    bijection_pull_generic_l hZF hL_two hStage_sα.order hF_two_bij hF_two_ord hG_sα
  have hT_name : Name_d M B_α T_step := ma_step_rel_name_l hZF I hStage_α.base hPair hTriv hStep
  have hForces := ma_step_rel_forces_l hStage_α.order hZF he₀ hStage_α.base he₀κ hA hPair hTriv hStep
  obtain_dep ⟨hG_α, Q, D_step, J_α, hQ, hD_step, hJ_α, _, hSec_gen, _⟩ :=
    two_step_factors_l hStage_α.order hZF hTwo hL_two hT_name hForces.2.1 hV_two
  let E_α := extension_l M hZF B_α R_α B_α (First_generic_d M B_α R_α V_two)
  have hE_α : E_α.Models ZFC := preserves_zfc_l hStage_α.order hZFC hG_α
  have he₀Gα : First_generic_d M B_α R_α V_two e₀ := by
    obtain_dep ⟨b, hb⟩ := hG_α.inhabited
    exact hG_α.upward b e₀ hb hStage_α.base (hStage_α.top b (hG_α.proper b hb).1)
  obtain_dep ⟨e_α, hv_α, he_α, hi_α⟩ := check_map_l hStage_α.order hZF hG_α he₀Gα
  obtain_dep ⟨T_dec, hDec, hvStep⟩ := hStep
  have hAName : Name_d M B_α A_κ := check_name_l M (check_range_l M hZF) hStage_α.base hA
  have hDecName : Name_d M B_α T_dec := ma_dec_rel_name_l hZF I hStage_α.base hPair hDec
  have heName : Name_d M B_α e₀ := check_name_l M (check_range_l M hZF) hStage_α.base (check_empty_l hZF he₀)
  obtain_dep ⟨V_dec, hVd⟩ := name_value_l (R := R_α) (z := B_α) (U := First_generic_d M B_α R_α V_two) hDecName
  have hDec_val := ma_dec_rel_val_l hZF hStage_α.order hPair hDec hG_α e_α he_α hv_α hVd
  have hQ_eq : Q = e_α κ := qval_unique_l hQ (hv_α κ A_κ hA)
  have hVd_eq : V_dec = e_α R_two := by
    apply hE_α.1.eq_of_same_members
    intro w
    constructor
    · intro hw
      obtain_dep ⟨u, S, p, huK, huS, hpS, _, rfl⟩ := (hDec_val.1 w).mp hw
      rcases ((hτ_two u S).mp huS).2 with ⟨⟨x, y, _, _, hukp, hv, hvkp, hvR⟩, _⟩ | ⟨_, hs⟩
      · have hequ := kpair_unique_l M hZF.1 hukp hvkp
        exact (he_α R_two (e_α u)).mpr ⟨u, hequ ▸ hvR, rfl⟩
      · exact False.elim (hs p hpS)
    · intro hw
      obtain ⟨v, hvR, rfl⟩ := (he_α R_two w).mp hw
      obtain_dep ⟨x, y, hvkp⟩ := hR_graph v hvR
      obtain_dep ⟨hxκ, hyκ, _⟩ := (hR_two x y).mp ⟨v, hvkp, hvR⟩
      have hvK : M.mem v K_sq := (hPair.1 v).mpr ⟨x, hxκ, y, hyκ, hvkp⟩
      obtain_dep ⟨S_one, hS_one⟩ := KP.exists_singleton hKP e₀
      have hS_τ : M.PairMember I v S_one τ_two :=
        (hτ_two v S_one).mpr ⟨hvK, Or.inl ⟨⟨x, y, hxκ, hyκ, hvkp, ⟨v, hvkp, hvR⟩⟩, hS_one⟩⟩
      exact (hDec_val.1 (e_α v)).mpr ⟨v, S_one, e₀, hvK, hS_τ, (hS_one e₀).mpr rfl, he₀Gα, rfl⟩
  have hTwoGood := ma_two_atom_good_l hZF hE_α hω he₀κ hOne hTwo_ord htwoω h10 h20 h12
    hR_graph hR_two e_α hi_α he_α
  have hEKP := ZF.modelsKP (ZFC.models_zf_l hE_α)
  let J_Eα := kpair_interpretation_l E_α hE_α.1 (KP.exists_pair hEKP)
  have hωEα : E_α.IsOmega (e_α ω) := image_omega_l (hEN := hE_α.1) e_α hi_α he_α hZF
    (internal_foundation_l hStage_α.order hZF hG_α) hω (fun T => KP.difference_exists_d hEKP T (e_α ω))
  have heNameVal : Qval_d M B_α R_α B_α (First_generic_d M B_α R_α V_two) e₀ (e_α e₀) :=
    hv_α e₀ e₀ (check_empty_l hZF he₀)
  have hTopN : ∀ t : Term 3, Name_d M B_α (t.eval (top_env_l A_κ T_dec e₀)) := fun t => by
    cases t with
    | free _ => exact hDecName
    | bound i => exact Fin.cases heName (Fin.cases hAName (fun _ => hDecName)) i
  let ξ_dec : Env E_α 3 := qenv_l hZF (top_env_l A_κ T_dec e₀) hTopN
  have hξ_dec : Env_val_d hZF (top_env_l A_κ T_dec e₀) ξ_dec :=
    qenv_val_l hZF (top_env_l A_κ T_dec e₀) hTopN
  have hG_sat : Formula.satisfies ξ_dec (ma_good_m (.bound 1) (.bound 2) .newest) := by
    apply (ma_good_sat_l J_Eα hE_α.1 ξ_dec (.bound 1) (.bound 2) .newest).mpr
    have hev0 : Definitional.Term.eval ξ_dec Term.newest = e_α e₀ :=
      qval_unique_l (hξ_dec (.bound 0)) heNameVal
    have hev1 : Definitional.Term.eval ξ_dec (.bound 1) = e_α κ :=
      qval_unique_l (hξ_dec (.bound 1)) (hv_α κ A_κ hA)
    have hev2 : Definitional.Term.eval ξ_dec (.bound 2) = e_α R_two :=
      hVd_eq ▸ qval_unique_l (hξ_dec (.bound 2)) hVd
    change Preord_d E_α _ _ ∧ (E_α.mem _ _ ∧ ∀ y, E_α.mem y _ → Entry_d E_α y _ _) ∧
      ∃ ω_E, E_α.IsOmega ω_E ∧ Ccc_d E_α J_Eα ω_E _ _ _
    rw [hev0, hev1, hev2]
    exact ⟨hTwoGood.1, hTwoGood.2.1, e_α ω, hωEα, hTwoGood.2.2.1⟩
  have hGoodForce := (forcing_truth_l hStage_α.order hZF hG_α (ma_good_m (.bound 1) (.bound 2) .newest)
    (ma_good_m_freeClosed _ _ _ rfl rfl rfl) (top_env_l A_κ T_dec e₀) ξ_dec hξ_dec).mpr hG_sat
  obtain_dep ⟨p₀, hp₀G, hFp₀⟩ := hGoodForce
  have hStep_eq_dec : D_step = V_dec :=
    ma_step_rel_val_eq_l hStage_α.order hZF I hAName hDecName heName hDec hvStep hG_α hVd hD_step hp₀G hFp₀
  have hD_step_eq : D_step = e_α R_two := hStep_eq_dec.trans hVd_eq
  have mk_mem {v₀ c q} (hv₀κ : M.mem v₀ κ) (hc : Check_d M e₀ v₀ c) (hq_app : Row_append_d M α e₀ e₀ c q)
      (hqG : G_η q) : Second_generic_d M hZF B_α R_α B_α (First_generic_d M B_α R_α V_two) V_two Q D_step (e_α v₀) := by
    have hc_W : M.mem c W := (supp_entry_l M hW.closed hW.left
      ((check_entry_l M hZF.1 (check_ind_l M hZF) (KP.exists_pair hKP) hA c e₀).mpr ⟨rfl, v₀, hv₀κ, hc⟩)).1
    have he₀_nz : e₀ ≠ B_α := fun he => KP.mem_irrefl_d hKP B_α (he ▸ hStage_α.base)
    have hMem_e₀ : Mem_force_d M B_α R_α B_α e₀ c A_κ :=
      check_mem_force_l hStage_α.order hZF hStage_α.base hc hA hStage_α.base (hStage_α.top e₀ hStage_α.base) hv₀κ
    obtain_dep ⟨c_c, hc_c⟩ := I.total e₀ c
    have hcc_C : M.mem c_c C_two := (two_step_mem_l hTwo hc_c).mpr
      ⟨hc_W, ⟨hStage_α.base, he₀_nz, hStage_α.top e₀ hStage_α.base⟩, hMem_e₀⟩
    have hc_q_F : Entry_d M c_c q F_two := (hF_two_ed c_c q).mpr ⟨hcc_C, e₀, c, hc_c, hq_app⟩
    have hq_Pull : Pull_generic_d M G_emb G_η q := ⟨q, (hG_emb q q).mpr ⟨(hRepr.conditions q).mpr ⟨c_c, hcc_C, e₀, c, hc_c, hq_app⟩, rfl⟩, hqG⟩
    have hcc_V₂ : V_two c_c := ⟨hcc_C, q, hc_q_F, hq_Pull⟩
    have hc_val : Qval_d M B_α R_α B_α (First_generic_d M B_α R_α V_two) c (e_α v₀) := hv_α v₀ c hc
    have hPreord : E_α.mem (e_α v₀) (e_α κ) := (image_member_l e_α hi_α he_α).mpr hv₀κ
    exact_pack ⟨hQ_eq ▸ hPreord, c_c, e₀, c, e_α v₀, hcc_V₂, hc_c, hc_val,
      hD_step_eq ▸ (hTwoGood.1.1 (e_α v₀) hPreord)⟩
  obtain_dep ⟨z₁, _, hz11, hz12⟩ := hSec_gen.directed (e_α one) (e_α two)
    (mk_mem honeκ hc₁ hq₁_app hq₁_G) (mk_mem htwoκ hc₂ hq₂_app hq₂_G)
  exact hTwoGood.2.2.2 z₁ (hD_step_eq ▸ ((hJ_α z₁ (e_α one)).mp hz11).2.2)
    (hD_step_eq ▸ ((hJ_α z₁ (e_α two)).mp hz12).2.2)

/-- 参数化辅助函数：把 `(δ, n) ∈ η × ω` 映射到原子条件 `{⟨α(δ, n), c⟩} ∈ D_η`。 -/
private theorem ma_qfun_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ η e₀ A_κ K_sq P_chk G_pair T_triv Φ F H sη D_η V_η Prod_ηω A_idx v₀ c : M.Domain}
    (hω : M.IsOmega ω)
    (hκ : M.IsInfiniteCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ)
    (hη : M.IsInfiniteCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω η)
    (hΦ : M.IsSetFunction (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) Φ)
    (he₀ : ∀ x, ¬ M.mem x e₀) (hA : Check_d M e₀ κ A_κ)
    (hPair : Check_pair_d M (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      e₀ κ K_sq P_chk G_pair)
    (hTriv : Check_d M e₀ K_sq T_triv)
    (hsη : M.SuccessorOf sη η)
    (hIter : Row_iteration_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      false ω e₀ ma_iter_rule_s (ma_iter_rule_env_l Φ A_κ G_pair T_triv) sη F H)
    (hDη : Entry_d M η D_η F) (hVη : Entry_d M η V_η H)
    (hA_idx : M.IsSetInjectionFromTo (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      A_idx Prod_ηω η)
    (hv₀κ : M.mem v₀ κ) (hc_chk : Check_d M e₀ v₀ c) (hc_ne : c ≠ e₀) :
    let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))
    ∃ Q_fun, M.IsSetFunctionFromTo I Q_fun Prod_ηω D_η ∧
      ∀ w q, M.PairMember I w q Q_fun ↔ M.mem w Prod_ηω ∧
        ∃ α v, M.PairMember I w α A_idx ∧ KPair_d M v α c ∧ ∀ z, M.mem z q ↔ z = v := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  have hRule := ma_iter_rule_l hZF hω hκ hΦ he₀ hA hPair hTriv
  let ρQ : Env M 2 := (⟨fun _ => A_idx, fun _ => A_idx⟩ : Env M 1).push c
  let φQ : BinarySchema 2 := {
    code := closedₛ .existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 2) .newest (.bound 4))
      (.existsE (.conj (kpair_m .newest (.bound 1) (.bound 4))
        (.forallE (.iff (.mem .newest (.bound 3)) (Formula.extensionalEq .newest (.bound 1))))))) }
  have hφQ w q : φQ.denote ρQ w q ↔
      ∃ α v, M.PairMember I w α A_idx ∧ KPair_d M v α c ∧ ∀ z, M.mem z q ↔ z = v := by
    simp only [schema_eval, φQ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_orderedPairMem_iff I, kpair_sat_l M hZF.1, Formula.satisfies_forall_iff,
      Formula.satisfies_iff_iff, Formula.satisfies_mem_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
      Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
      Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push]
    simp only [Term.eval_bound]
    dsimp [ρQ, Env.push]
    exact ⟨fun ⟨α, h1, v, h2, h3⟩ => ⟨α, v, h1, h2, h3⟩, fun ⟨α, v, h1, h2, h3⟩ => ⟨α, h1, v, h2, h3⟩⟩
  obtain_dep ⟨Q_fun, hQ_fn, hQ_fun⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φQ ρQ
    (source := Prod_ηω) (target := D_η)
    (fun w hw => by
      obtain_dep ⟨α, _, hwα⟩ := hA_idx.1.2.2 w hw
      obtain_dep ⟨v, hv⟩ := I.total α c
      obtain_dep ⟨q, hq⟩ := KP.exists_singleton hKP v
      exact ⟨q, (hφQ w q).mpr ⟨α, v, hwα, hv, hq⟩⟩)
    (fun _ _ q₁ q₂ h1 h2 => by
      obtain_dep ⟨α₁, v₁, hw1, hv1, hq1⟩ := (hφQ _ q₁).mp h1
      obtain_dep ⟨α₂, v₂, hw2, hv2, hq2⟩ := (hφQ _ q₂).mp h2
      have hα := hA_idx.1.1.2 _ α₁ α₂ hw1 hw2
      subst α₂
      have hv := kpair_unique_l M hZF.1 hv1 hv2
      subst v₂
      exact hZF.1.eq_of_same_members q₁ q₂ (fun z => (hq1 z).trans (hq2 z).symm))
    (fun w q _ h => by
      obtain_dep ⟨α, v, hwα, hv, hq⟩ := (hφQ w q).mp h
      obtain ⟨s_α, hs_α⟩ := KP.exists_successor hKP α
      have hαη := hA_idx.1.output_mem_of_pairMember hwα
      have hsα_η := infinite_cardinal_succ_mem_l hZF I hω hη hαη hs_α
      have hSub_sαη : M.MemberSubset s_α η := fun z hz => by
        rcases (hs_α z).mp hz with hzα | hs
        · exact hη.1.1.transitive α hαη z hzα
        · exact (hZF.1.eq_of_same_members z α hs) ▸ hαη
      obtain ⟨D_sα, hD_sα⟩ := (hIter.1.conditions.2.2 s_α).mp ((hsη s_α).mpr (Or.inl hsα_η))
      obtain ⟨V_sα, hV_sα⟩ := (hIter.1.relations.2.2 s_α).mp ((hsη s_α).mpr (Or.inl hsα_η))
      obtain_dep ⟨A_st, C_st, hAF, hCH, hIter', hAct⟩ := row_iteration_step_l hZF hω hRule hIter hD_sα hV_sα
      obtain_dep ⟨D₁, V₁, hDen₁, _, _⟩ := hRule s_α A_st C_st e₀ hIter'.1 hIter'.2.1 ⟨α, hs_α⟩
      obtain_dep ⟨_, _, _, _, hActUniq⟩ := row_action_l hZF hω hRule hIter'.1 hIter'.2.1
      obtain_dep ⟨hDeq, hVeq⟩ := hActUniq D_sα V_sα hAct
      obtain ⟨hD1eq, hV1eq⟩ := hActUniq D₁ V₁ (Or.inl ⟨⟨α, hs_α⟩, by
        rw [row_rule_env_cons_l (ma_iter_rule_env_l Φ A_κ G_pair T_triv) s_α A_st C_st e₀]
        exact hDen₁⟩)
      have hDen_s := (hDeq.trans hD1eq.symm) ▸ (hVeq.trans hV1eq.symm) ▸ hDen₁
      obtain_dep ⟨α', B_α, R_α, _, _, hsα', hBα_A, hRα_C, _, _, W, C_two, _, hW, hTwo, hRepr⟩ :=
        (ma_iter_rule_denote_l I hZF.1 Φ A_κ G_pair T_triv s_α A_st C_st e₀ D_sα V_sα).mp hDen_s
      have hαeq := successor_predecessor_unique_l (hE := hZF.1) (KP.successor_isOrdinal hKP (hη.1.1.mem hαη) hs_α) hsα' hs_α
      subst α'
      have hStage_α := hIter.1.stages α B_α R_α ((hAF.2 α B_α).mp hBα_A).2 ((hCH.2 α R_α).mp hRα_C).2
      have hEnt := (check_entry_l M hZF.1 (check_ind_l M hZF) (KP.exists_pair hKP) hA c e₀).mpr ⟨rfl, v₀, hv₀κ, hc_chk⟩
      have hc_W := (supp_entry_l M hW.closed hW.left hEnt).1
      have he₀_nz : e₀ ≠ B_α := fun he => KP.mem_irrefl_d hKP B_α (he ▸ hStage_α.base)
      have hMem := check_mem_force_l hStage_α.order hZF hStage_α.base hc_chk hA hStage_α.base (hStage_α.top e₀ hStage_α.base) hv₀κ
      obtain_dep ⟨c_c, hc_kp⟩ := I.total e₀ c
      have hc_C := (two_step_mem_l hTwo hc_kp).mpr ⟨hc_W, ⟨hStage_α.base, he₀_nz, hStage_α.top e₀ hStage_α.base⟩, hMem⟩
      have hApp : Row_append_d M α e₀ e₀ c q :=
        Or.inr ⟨hc_ne, v, hv, fun w => (hq w).trans ⟨Or.inr, fun hw => hw.elim (fun h => False.elim (he₀ w h)) id⟩⟩
      exact (hIter.1.links s_α η D_sα V_sα D_η V_η hD_sα hV_sα hDη hVη hSub_sαη).mem q
        ((hRepr.conditions q).mpr ⟨c_c, hc_C, e₀, c, hc_kp, hApp⟩))
  exact ⟨Q_fun, hQ_fn, fun w q => (hQ_fun w q).trans (and_congr_right fun _ => hφQ w q)⟩

/-- `MA` 迭代扩张中 `e(η) ≤ 𝒫(e(ω))`（连续统下界）。 -/
theorem ma_decided_continuum_lower_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ η e₀ A_κ K_sq P_chk G_pair T_triv D_pool T_sp Φ F H sη D_η V_η : M.Domain}
    {G_η : M.Domain → Prop}
    (hω : M.IsOmega ω)
    (hκ : M.IsInfiniteCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ)
    (hη : M.IsInfiniteCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω η)
    (hΦ : M.IsSetFunction (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) Φ)
    (hFib : ∀ τ, M.mem τ T_sp → ∃ F_τ,
      M.IsSetInjectionFromTo (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
        F_τ η η ∧
      ∀ δ α, M.PairMember (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
        δ α F_τ → M.PairMember (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) α τ Φ)
    (he₀ : ∀ x, ¬ M.mem x e₀) (hA : Check_d M e₀ κ A_κ)
    (hPair : Check_pair_d M (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      e₀ κ K_sq P_chk G_pair)
    (hTriv : Check_d M e₀ K_sq T_triv)
    (he₀B : M.mem e₀ D_pool)
    (hTsp : ∀ τ, M.mem τ T_sp ↔ Ma_task_d
      (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω K_sq D_pool τ)
    (hsη : M.SuccessorOf sη η)
    (hIter : Row_iteration_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC))))
      false ω e₀ ma_iter_rule_s (ma_iter_rule_env_l Φ A_κ G_pair T_triv) sη F H)
    (hDη : Entry_d M η D_η F) (hVη : Entry_d M η V_η H) (hGη : Generic_d M D_η V_η D_η G_η)
    (e : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) D_η V_η D_η G_η).Domain)
    (hi : Function.Injective e)
    (he : ∀ a y, (extension_l M (ZFC.models_zf_l hZFC) D_η V_η D_η G_η).mem y (e a) ↔ ∃ c, M.mem c a ∧ e c = y)
    (hv : ∀ a s, Check_d M e₀ a s → Qval_d M D_η V_η D_η G_η s (e a)) :
    let hZF := ZFC.models_zf_l hZFC
    let E := extension_l M hZF D_η V_η D_η G_η
    let hEZF := ZFC.models_zf_l (preserves_zfc_l (hIter.1.stages η D_η V_η hDη hVη).order hZFC hGη)
    let J := kpair_interpretation_l E hEZF.1 (KP.exists_pair (ZF.modelsKP hEZF))
    ∃ Pow_ω, E.IsPowerSetOf Pow_ω (e ω) ∧ E.CardinalLessOrEqual J (e η) Pow_ω := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  have hStage_η := hIter.1.stages η D_η V_η hDη hVη
  have hωκ := hω.subset_limitOrdinal hKP (ZF.infiniteCardinal_isLimitOrdinal hZF I hω (ZF.omega_cardinal_l I hZF hω) hκ)
  obtain_dep ⟨e', he', he'ω⟩ := hω.1.1
  have heq₀ : e₀ = e' := hZF.1.eq_of_same_members e₀ e' (fun x => iff_of_false (he₀ x) (he' x))
  have he₀κ : M.mem e₀ κ := heq₀ ▸ hωκ e' he'ω
  have he₀G : G_η e₀ := by
    obtain_dep ⟨b, hb⟩ := hGη.inhabited
    exact hGη.upward b e₀ hb hStage_η.base (hStage_η.top b (hGη.proper b hb).1)
  have hE : (extension_l M hZF D_η V_η D_η G_η).Models ZFC := preserves_zfc_l hStage_η.order hZFC hGη
  let E := extension_l M hZF D_η V_η D_η G_η
  let hEZF := ZFC.models_zf_l hE
  let hEKP := ZF.modelsKP hEZF
  let J := kpair_interpretation_l E hE.1 (KP.exists_pair hEKP)
  obtain_dep ⟨one, two, R_two, hOne, hTwo_ord, _, htwoω, honeκ, htwoκ, h10, h20, h12, hR_graph, hR_two⟩ :=
    ma_two_atom_rel_l hZF hω hκ he₀
  obtain_dep ⟨τ_two, hτ_two_mem, hτ_two_spec⟩ := ma_two_atom_task_l hZF hω he₀ he₀B hTsp
  obtain_dep ⟨F_two, hF_two, hF_two_spec⟩ := hFib τ_two hτ_two_mem
  obtain ⟨Prod_ηω, hProd_ηω⟩ := ZF.exists_cartesianProduct hZF I η ω
  obtain ⟨id_η, hid_η⟩ := ZF.exists_identityBijection hZF I η
  obtain ⟨K_η, hK_η⟩ := ZF.infinite_product_l I hZF hω hη ⟨id_η, hid_η.1⟩ hη.2 hProd_ηω
  let ρA : Env M 2 := (⟨fun _ => K_η, fun _ => K_η⟩ : Env M 1).push F_two
  let φA : BinarySchema 2 := {
    code := closedₛ .existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 2) .newest (.bound 4))
      (Formula.orderedPairMem kpair_convention_l .newest (.bound 1) (.bound 3))) }
  have hφA w α : φA.denote ρA w α ↔ ∃ γ, M.PairMember I w γ K_η ∧ M.PairMember I γ α F_two := by
    simp only [schema_eval, φA, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_orderedPairMem_iff I, Term.eval_bound]
    dsimp [Env.push]; rfl
  obtain_dep ⟨A_idx, hA_fn, hA_spec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φA ρA
    (source := Prod_ηω) (target := η)
    (fun w hw => by
      obtain_dep ⟨γ, hγη, hwγ⟩ := hK_η.1.2.2 w hw
      obtain_dep ⟨α, _, hγα⟩ := hF_two.1.2.2 γ hγη
      exact ⟨α, (hφA w α).mpr ⟨γ, hwγ, hγα⟩⟩)
    (fun _ _ α₁ α₂ h1 h2 => by
      obtain_dep ⟨γ₁, hw1, hγ1⟩ := (hφA _ α₁).mp h1
      obtain_dep ⟨γ₂, hw2, hγ2⟩ := (hφA _ α₂).mp h2
      have := hK_η.1.1.2 _ γ₁ γ₂ hw1 hw2
      subst γ₂; exact hF_two.1.1.2 γ₁ α₁ α₂ hγ1 hγ2)
    (fun _ α _ h => by
      obtain_dep ⟨_, _, hγα⟩ := (hφA _ α).mp h
      exact hF_two.1.output_mem_of_pairMember hγα)
  have hA_idx : M.IsSetInjectionFromTo I A_idx Prod_ηω η := ⟨hA_fn, fun w₁ w₂ α h1 h2 => by
    obtain_dep ⟨γ₁, hw1, hγ1⟩ := (hφA w₁ α).mp ((hA_spec w₁ α).mp h1).2
    obtain_dep ⟨γ₂, hw2, hγ2⟩ := (hφA w₂ α).mp ((hA_spec w₂ α).mp h2).2
    have := hF_two.2 γ₁ γ₂ α hγ1 hγ2
    subst γ₂; exact hK_η.2 w₁ w₂ γ₁ hw1 hw2⟩
  have hA_idx_Φ {w α} (h : M.PairMember I w α A_idx) : M.PairMember I α τ_two Φ := by
    obtain_dep ⟨γ, _, hγα⟩ := (hφA w α).mp ((hA_spec w α).mp h).2
    exact hF_two_spec γ α hγα
  obtain_dep ⟨c₁, hc₁, _, _⟩ := zf_check_l M hZF hStage_η.base one
  obtain_dep ⟨c₂, hc₂, _, _⟩ := zf_check_l M hZF hStage_η.base two
  have hc₁_ne : c₁ ≠ e₀ := fun heq => by
    obtain_dep ⟨v', _, hv'⟩ := (check_entry_l M hZF.1 (check_ind_l M hZF) (KP.exists_pair hKP) hc₁ e₀ e₀).mpr
      ⟨rfl, e₀, hOne.predecessor_mem, check_empty_l hZF he₀⟩
    exact he₀ v' (heq ▸ hv')
  have hc₂_ne : c₂ ≠ e₀ := fun heq => by
    obtain_dep ⟨v', _, hv'⟩ := (check_entry_l M hZF.1 (check_ind_l M hZF) (KP.exists_pair hKP) hc₂ e₀ e₀).mpr
      ⟨rfl, e₀, (hTwo_ord e₀).mpr (Or.inl hOne.predecessor_mem), check_empty_l hZF he₀⟩
    exact he₀ v' (heq ▸ hv')
  obtain_dep ⟨Q_fun₁, hQ₁_fn, hQ₁_spec⟩ := ma_qfun_l hZFC hω hκ hη hΦ he₀ hA hPair hTriv hsη hIter hDη hVη
    hA_idx honeκ hc₁ hc₁_ne
  obtain_dep ⟨Q_fun₂, hQ₂_fn, hQ₂_spec⟩ := ma_qfun_l hZFC hω hκ hη hΦ he₀ hA hPair hTriv hsη hIter hDη hVη
    hA_idx htwoκ hc₂ hc₂_ne
  obtain_dep ⟨H_η, hHη, _⟩ := Generic_d.value_set_l hZF hStage_η.order hGη e
    (fun a => (gval_check_map_l hStage_η.order hZF hGη he₀G e hv a (e a)).mpr rfl)
  obtain ⟨Pow_ω, hPow_ω⟩ := ZF.exists_powerSet hEZF (e ω)
  let ρF : Env E 3 := ((⟨fun _ => e ω, fun _ => e ω⟩ : Env E 1).push (e Q_fun₂)).push H_η
  let φF : BinarySchema 3 := {
    code := closedₛ .forallE (.iff (.mem .newest (.bound 1))
      (.conj (.mem .newest (.bound 5))
        (.existsE (.existsE (.conj (kpair_m (.bound 1) (.bound 4) (.bound 2))
          (.conj (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 6))
            (.mem .newest (.bound 5)))))))) }
  have hφF d S : φF.denote ρF d S ↔ ∀ n', E.mem n' S ↔
      E.mem n' (e ω) ∧ ∃ w' q', KPair_d E w' d n' ∧ E.PairMember J w' q' (e Q_fun₂) ∧ E.mem q' H_η := by
    simp only [schema_eval, φF, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_conj_iff, Formula.satisfies_exists_iff,
      kpair_sat_l E hE.1, Formula.satisfies_orderedPairMem_iff J,
      Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
      Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push,
      Term.eval_bound_five_push]
    simp only [Term.eval_bound]
    rfl
  obtain_dep ⟨F_cont, hF_cont⟩ := ZF.exists_setInjectionFromTo_of_denote hEZF J φF ρF
    (source := e η) (target := Pow_ω)
    (fun d _ => by
      let ψF : UnarySchema 4 := {
        code := closedₛ .existsE (.existsE (.conj (kpair_m (.bound 1) (.bound 3) (.bound 2))
          (.conj (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 5))
            (.mem .newest (.bound 4))))) }
      obtain_dep ⟨S, hS⟩ := ZF.separation_exists_d hEZF ψF (ρF.push d) (e ω)
      refine ⟨S, (hφF d S).mpr fun n' => (hS n').trans (and_congr_right fun _ => ?_)⟩
      simp only [schema_read, ψF, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        kpair_sat_l E hE.1, Formula.satisfies_orderedPairMem_iff J, Formula.satisfies_mem_iff,
        Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
        Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push,
        Term.eval_bound_five_push]
      simp only [Term.eval_bound]
      rfl)
    (fun _ _ S₁ S₂ h1 h2 => hE.1.eq_of_same_members S₁ S₂ fun n' =>
      ((hφF _ S₁).mp h1 n').trans ((hφF _ S₂).mp h2 n').symm)
    (fun _ S _ h => (hPow_ω S).mpr fun n' hn' => ((hφF _ S).mp h n').mp hn' |>.1)
    (fun d₁ d₂ S hd₁ hd₂ h1 h2 => by
      obtain ⟨δ₁, hδ₁, rfl⟩ := (he η d₁).mp hd₁
      obtain ⟨δ₂, hδ₂, rfl⟩ := (he η d₂).mp hd₂
      classical
      apply Classical.byContradiction
      intro hne
      have hδne : δ₁ ≠ δ₂ := fun h => hne (congrArg e h)
      let ρD : Env M 6 := (((((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push δ₁).push δ₂).push V_η).push Q_fun₂).push Q_fun₁
      let φD : UnarySchema 6 := {
        code := closedₛ .existsE (.conj (.mem .newest (.bound 7))
          (.existsE (.existsE (.existsE (.existsE
            (.conj (kpair_m (.bound 3) (.bound 10) (.bound 4))
              (.conj (kpair_m (.bound 1) (.bound 9) (.bound 4))
                (.conj (Formula.orderedPairMem kpair_convention_l (.bound 3) (.bound 2) (.bound 7))
                  (.conj (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 6))
                    (.conj (entry_m (.bound 5) (.bound 2) (.bound 8))
                      (entry_m (.bound 5) .newest (.bound 8)))))))))))) }
      obtain_dep ⟨D_sep, hD_sep⟩ := ZF.separation_exists_d hZF φD ρD D_η
      have specD r : M.mem r D_sep ↔ M.mem r D_η ∧
          ∃ n, M.mem n ω ∧ ∃ w₁ q₁ w₂ q₂,
            KPair_d M w₁ δ₁ n ∧ KPair_d M w₂ δ₂ n ∧
            M.PairMember I w₁ q₁ Q_fun₂ ∧ M.PairMember I w₂ q₂ Q_fun₁ ∧
            Entry_d M r q₁ V_η ∧ Entry_d M r q₂ V_η := by
        refine (hD_sep r).trans (and_congr_right fun _ => ?_)
        simp only [schema_read, φD, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
          kpair_sat_l M hZF.1, Formula.satisfies_orderedPairMem_iff I, entry_sat_l M hZF.1,
          Definitional.Term.eval_newest, Term.eval_bound]
        dsimp [Env.push]; rfl
      have hDenD : Dense_set_d M D_η V_η D_η D_sep := by
        refine ⟨fun r hr => ⟨((specD r).mp hr).1, fun he => KP.mem_irrefl_d hKP D_η (he ▸ ((specD r).mp hr).1)⟩,
          fun p hp _ => ?_⟩
        obtain_dep ⟨S_supp, hS_supp, hFinS⟩ := hIter.2.1 η D_η hDη p hp
        let φB : UnarySchema 3 := {
          code := closedₛ .existsE (.conj (kpair_m .newest (.bound 2) (.bound 1))
            (.existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 5))
              (.mem .newest (.bound 4))))) }
        obtain ⟨B₁, hB₁⟩ := ZF.separation_exists_d hZF φB ((⟨fun _ => A_idx, fun _ => A_idx⟩ : Env M 1).push S_supp |>.push δ₁) ω
        obtain ⟨B₂, hB₂⟩ := ZF.separation_exists_d hZF φB ((⟨fun _ => A_idx, fun _ => A_idx⟩ : Env M 1).push S_supp |>.push δ₂) ω
        have specB (δ B : M.Domain) (hB : ∀ x, M.mem x B ↔ M.mem x ω ∧ Formula.satisfies
            (((⟨fun _ => A_idx, fun _ => A_idx⟩ : Env M 1).push S_supp |>.push δ).push x) φB.code.erase) n :
            M.mem n B ↔ M.mem n ω ∧ ∃ w α, KPair_d M w δ n ∧ M.PairMember I w α A_idx ∧ M.mem α S_supp := by
          refine (hB n).trans (and_congr_right fun _ => ?_)
          simp only [schema_read, φB, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, kpair_sat_l M hZF.1,
            Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_mem_iff,
            Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
            Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push,
            Term.eval_bound_five_push]
          simp only [Term.eval_bound]
          exact ⟨fun ⟨w, hw, α, hα⟩ => ⟨w, α, hw, hα⟩, fun ⟨w, α, hw, hα⟩ => ⟨w, hw, α, hα⟩⟩
        have hB₁_spec := specB δ₁ B₁ hB₁
        have hB₂_spec := specB δ₂ B₂ hB₂
        have fin_of_bad {δ B} (hB : ∀ n, M.mem n B ↔ M.mem n ω ∧ ∃ w α, KPair_d M w δ n ∧ M.PairMember I w α A_idx ∧ M.mem α S_supp) :
            Finite_d I ω B := by
          let ρJ : Env M 2 := (⟨fun _ => A_idx, fun _ => A_idx⟩ : Env M 1).push δ
          let φJ : BinarySchema 2 := {
            code := closedₛ .existsE (.conj (kpair_m .newest (.bound 3) (.bound 2))
              (Formula.orderedPairMem kpair_convention_l .newest (.bound 1) (.bound 4))) }
          have hφJ n α : φJ.denote ρJ n α ↔ ∃ w, KPair_d M w δ n ∧ M.PairMember I w α A_idx := by
            simp only [schema_eval, φJ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
              kpair_sat_l M hZF.1, Formula.satisfies_orderedPairMem_iff I,
              Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
              Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push]
            simp only [Term.eval_bound]; rfl
          obtain_dep ⟨J_b, hJ_b⟩ := ZF.exists_setInjectionFromTo_of_denote hZF I φJ ρJ (source := B) (target := S_supp)
            (fun n hn => let ⟨_, w, α, hw, hwα, hαS⟩ := (hB n).mp hn; ⟨α, (hφJ n α).mpr ⟨w, hw, hwα⟩⟩)
            (fun _ _ α₁ α₂ h1 h2 => by
              obtain_dep ⟨w₁, hw1, hα1⟩ := (hφJ _ α₁).mp h1
              obtain_dep ⟨w₂, hw2, hα2⟩ := (hφJ _ α₂).mp h2
              have := kpair_unique_l M hZF.1 hw1 hw2
              subst w₂; exact hA_idx.1.1.2 _ α₁ α₂ hα1 hα2)
            (fun n α hn h => by
              obtain_dep ⟨w, hw, hwα⟩ := (hφJ n α).mp h
              obtain_dep ⟨_, w', α', hw', hwα', hα'S⟩ := (hB n).mp hn
              have := kpair_unique_l M hZF.1 hw hw'; subst w'
              have := hA_idx.1.1.2 _ α α' hwα hwα'; subst α'
              exact hα'S)
            (fun n₁ n₂ α _ _ h1 h2 => by
              obtain_dep ⟨w₁, hw1, hα1⟩ := (hφJ n₁ α).mp h1
              obtain_dep ⟨w₂, hw2, hα2⟩ := (hφJ n₂ α).mp h2
              have := hA_idx.2 w₁ w₂ α hα1 hα2
              subst w₂; exact (kpair_injective_l M hw1 hw2).2)
          obtain_dep ⟨m, hmω, g, hg⟩ := hFinS
          exact ⟨m, hmω, ZF.exists_compositionInjection hZF I hJ_b hg⟩
        obtain_dep ⟨U_bad, hU_bad⟩ := KP.exists_unionOfTwo hKP B₁ B₂
        have hFinU := ZF.finite_union_l I hZF hω (fin_of_bad hB₁_spec) (fin_of_bad hB₂_spec) hU_bad
        have hn_ex : ∃ n, M.mem n ω ∧ ¬ M.mem n U_bad := by
          apply Classical.byContradiction
          intro hNo
          have hSubωU : M.MemberSubset ω U_bad := fun n hn =>
            Classical.byContradiction fun hnU => hNo ⟨n, hn, hnU⟩
          have hFinω := ZF.finite_subset_l I hZF hFinU hSubωU
          obtain_dep ⟨m, hmω, hωm⟩ := hFinω
          exact ZF.cardinal_not_le_member_l I hZF (ZF.omega_cardinal_l I hZF hω) hmω hωm
        obtain_dep ⟨n, hnω, hnU⟩ := hn_ex
        obtain ⟨w₁, hw₁⟩ := I.total δ₁ n
        obtain ⟨w₂, hw₂⟩ := I.total δ₂ n
        have hw₁P : M.mem w₁ Prod_ηω := (hProd_ηω w₁).mpr ⟨δ₁, hδ₁, n, hnω, hw₁⟩
        have hw₂P : M.mem w₂ Prod_ηω := (hProd_ηω w₂).mpr ⟨δ₂, hδ₂, n, hnω, hw₂⟩
        obtain_dep ⟨q₁, hq₁_D, hq₁_spec⟩ := hQ₂_fn.2.2 w₁ hw₁P
        obtain_dep ⟨q₂, hq₂_D, hq₂_spec⟩ := hQ₁_fn.2.2 w₂ hw₂P
        obtain_dep ⟨_, α₁, v₁, hw₁α₁, hv₁, hq₁_s⟩ := (hQ₂_spec w₁ q₁).mp hq₁_spec
        obtain_dep ⟨_, α₂, v₂, hw₂α₂, hv₂, hq₂_s⟩ := (hQ₁_spec w₂ q₂).mp hq₂_spec
        have hα₁_η := hA_idx.1.output_mem_of_pairMember hw₁α₁
        have hα₂_η := hA_idx.1.output_mem_of_pairMember hw₂α₂
        have hαne : α₁ ≠ α₂ := fun he => by
          have hw := hA_idx.2 w₁ w₂ α₁ hw₁α₁ (he ▸ hw₂α₂)
          exact hδne (kpair_injective_l M hw₁ (hw ▸ hw₂)).1
        have hpNo1 : ∀ s, ¬ Entry_d M α₁ s p := fun s hs =>
          hnU ((hU_bad n).mpr (Or.inl ((hB₁_spec n).mpr ⟨hnω, w₁, α₁, hw₁, hw₁α₁, (hS_supp α₁).mpr ⟨s, hs⟩⟩)))
        have hpNo2 : ∀ s, ¬ Entry_d M α₂ s p := fun s hs =>
          hnU ((hU_bad n).mpr (Or.inr ((hB₂_spec n).mpr ⟨hnω, w₂, α₂, hw₂, hw₂α₂, (hS_supp α₂).mpr ⟨s, hs⟩⟩)))
        obtain_dep ⟨s₁, D_s1, V_s1, q₁', r₁, hs₁, hDs1, hVs1, _, hq₁'app, hr₁D, hr₁p, hr₁q1, hr₁coord⟩ :=
          ma_stage_splice_two_l hZFC hω hκ hη hΦ he₀ hA hPair hTriv hsη hIter hDη hVη hp hα₁_η hpNo1 htwoκ hc₂
        have hq₁_eq : q₁ = q₁' := by
          rcases hq₁'app with ⟨he, _⟩ | ⟨_, v₁', hv₁', hq₁'s⟩
          · exact False.elim (hc₂_ne he)
          · have hev := kpair_unique_l M hZF.1 hv₁ hv₁'
            exact hZF.1.eq_of_same_members q₁ q₁' fun z => (hq₁_s z).trans ((hq₁'s z).trans
              ⟨fun hz => hz.elim (fun h => False.elim (he₀ z h)) (fun h => hev ▸ h), fun h => Or.inr (hev.symm ▸ h)⟩).symm
        subst q₁'
        have hr₁No2 : ∀ s, ¬ Entry_d M α₂ s r₁ := fun s hs =>
          (hr₁coord α₂ s hs).elim (fun h => hαne h.symm) (hpNo2 s)
        obtain_dep ⟨s₂, D_s2, V_s2, q₂', r₂, hs₂, hDs2, hVs2, _, hq₂'app, hr₂D, hr₂r1, hr₂q2, _⟩ :=
          ma_stage_splice_two_l hZFC hω hκ hη hΦ he₀ hA hPair hTriv hsη hIter hDη hVη hr₁D hα₂_η hr₁No2 honeκ hc₁
        have hq₂_eq : q₂ = q₂' := by
          rcases hq₂'app with ⟨he, _⟩ | ⟨_, v₂', hv₂', hq₂'s⟩
          · exact False.elim (hc₁_ne he)
          · have hev := kpair_unique_l M hZF.1 hv₂ hv₂'
            exact hZF.1.eq_of_same_members q₂ q₂' fun z => (hq₂_s z).trans ((hq₂'s z).trans
              ⟨fun hz => hz.elim (fun h => False.elim (he₀ z h)) (fun h => hev ▸ h), fun h => Or.inr (hev.symm ▸ h)⟩).symm
        subst q₂'
        have hr₂p : Entry_d M r₂ p V_η := hStage_η.order.trans r₂ r₁ p hr₂D hr₁D hp hr₂r1 hr₁p
        have hr₂q1 : Entry_d M r₂ q₁ V_η := hStage_η.order.trans r₂ r₁ q₁ hr₂D hr₁D hq₁_D hr₂r1 hr₁q1
        exact ⟨r₂, ⟨hr₂D, fun he => KP.mem_irrefl_d hKP D_η (he ▸ hr₂D), hr₂p⟩,
          (specD r₂).mpr ⟨hr₂D, n, hnω, w₁, q₁, w₂, q₂, hw₁, hw₂, hq₁_spec, hq₂_spec, hr₂q1, hr₂q2⟩⟩
      obtain ⟨p₀, hp₀⟩ := hGη.inhabited
      obtain_dep ⟨r₀, hr₀G, hr₀⟩ := hGη.meets p₀ hp₀ D_sep (fun r hr => hDenD.2 r hr.1 hr.2.1)
      obtain_dep ⟨hr₀D, n, hnω, w₁, q₁, w₂, q₂, hw₁, hw₂, hq₁_spec, hq₂_spec, hr₀q1, hr₀q2⟩ := (specD r₀).mp hr₀
      have hq₁_G : G_η q₁ := hGη.upward r₀ q₁ hr₀G (hQ₂_fn.output_mem_of_pairMember hq₁_spec) hr₀q1
      have hq₂_G : G_η q₂ := hGη.upward r₀ q₂ hr₀G (hQ₁_fn.output_mem_of_pairMember hq₂_spec) hr₀q2
      obtain_dep ⟨_, α₁, v₁, hw₁α₁, hv₁, hq₁_s⟩ := (hQ₂_spec w₁ q₁).mp hq₁_spec
      obtain_dep ⟨_, α₂, v₂, hw₂α₂, hv₂, hq₂_s⟩ := (hQ₁_spec w₂ q₂).mp hq₂_spec
      have hn_mem_1 : E.mem (e n) S := ((hφF (e δ₁) S).mp h1 (e n)).mpr
        ⟨(image_member_l e hi he).mpr hnω, e w₁, e q₁, image_kpair_l e he hw₁,
          (image_entries_l e he hQ₂_fn.1.1 (e w₁) (e q₁)).mpr ⟨w₁, q₁, hq₁_spec, rfl, rfl⟩,
          (hHη (e q₁)).mpr ⟨q₁, hq₁_G, rfl⟩⟩
      obtain_dep ⟨_, w₂', q₂'_E, hw₂', hq₂', hq'_H⟩ := ((hφF (e δ₂) S).mp h2 (e n)).mp hn_mem_1
      obtain_dep ⟨w₂a, q₂a, hq₂'_spec, hw₂_eq, hq₂a_eq⟩ := (image_entries_l e he hQ₂_fn.1.1 w₂' q₂'_E).mp hq₂'
      have hw₂_kp : KPair_d E (e w₂) (e δ₂) (e n) := image_kpair_l e he hw₂
      have hw₂a_eq : w₂a = w₂ := hi (hw₂_eq.trans (kpair_unique_l E hE.1 hw₂' hw₂_kp))
      subst w₂a
      obtain_dep ⟨q₂b, hq₂b_G, hq₂b_e⟩ := (hHη (e q₂a)).mp (hq₂a_eq ▸ hq'_H)
      have hq₂a_G : G_η q₂a := (hi hq₂b_e) ▸ hq₂b_G
      have hα₂_η := hA_idx.1.output_mem_of_pairMember hw₂α₂
      have hα₂_Φ : Entry_d M α₂ τ_two Φ := hA_idx_Φ hw₂α₂
      have hApp₂a : Row_append_d M α₂ e₀ e₀ c₂ q₂a := by
        obtain_dep ⟨_, α', v', hw'α, hv', hq's⟩ := (hQ₂_spec w₂ q₂a).mp hq₂'_spec
        have := hA_idx.1.1.2 w₂ α' α₂ hw'α hw₂α₂
        subst α'
        exact Or.inr ⟨hc₂_ne, v', hv', fun w => (hq's w).trans ⟨Or.inr, fun hw => hw.elim (fun h => False.elim (he₀ w h)) id⟩⟩
      have hApp₂ : Row_append_d M α₂ e₀ e₀ c₁ q₂ :=
        Or.inr ⟨hc₁_ne, v₂, hv₂, fun w => (hq₂_s w).trans ⟨Or.inr, fun hw => hw.elim (fun h => False.elim (he₀ w h)) id⟩⟩
      exact ma_two_atom_contradiction_l hZFC hω hκ hη hΦ he₀ he₀κ hA hPair hTriv hOne hTwo_ord htwoω
        h10 h20 h12 honeκ htwoκ hc₁ hc₂ hR_graph hR_two hτ_two_spec hsη hIter hDη hVη hGη
        hα₂_η hα₂_Φ hApp₂ hApp₂a hq₂_G hq₂a_G)
  exact ⟨Pow_ω, hPow_ω, F_cont, hF_cont⟩

end ContinuumBounds

end YesMetaZFC.SetTheory.Pmax.Prep

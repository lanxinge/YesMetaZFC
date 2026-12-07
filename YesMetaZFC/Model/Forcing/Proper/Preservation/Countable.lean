import YesMetaZFC.Model.Forcing.Proper.Preservation.CoverValue
import YesMetaZFC.Model.Forcing.Ground.Ordinals
import YesMetaZFC.SetTheory.Card.SmallBound
import YesMetaZFC.Model.Forcing.Proper.Preservation.Cover
import YesMetaZFC.SetTheory.Continuum

section _merged_0_Cofinality
/-! # proper 泛型扩张的可数共尾性保持

新可数共尾集的旧可数覆盖仍共尾，ZF 的严格共尾列构造因此反射精确共尾度 ω。
若旧共尾度大于 ω，则旧覆盖已有严格旧界，扩张中的新可数子集也被同一旧界控制。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z : M.Domain} {U : M.Domain → Prop}
variable (O : Cond_order_d M B R z) (hZFC : M.Models ZFC) (hU : Generic_d M B R z U)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))
local_alias "E" => extension_l M hZF B R z U
local_alias "J" => kpair_interpretation_l E (extension_ext_l O hZF hU) (internal_pair_l O hZF hU)

/-- 对每个旧集合，共尾度等于 ω 在 proper 扩张前后精确等价。 -/
theorem proper_cf_omega_l {ω b α} (hω : M.IsOmega ω) (hPr : Proper_d I ω B R z) (hb : U b)
    (e : M.Domain → (E).Domain) (hi : Function.Injective e)
    (he : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y)
    (hv : ∀ a s, Check_d M b a s → Qval_d M B R z U s (e a)) :
    (E).IsCofinality J (e ω) (e α) ↔ M.IsCofinality I ω α := by
  have hE := preserves_zf_l O hZF hU
  have hw : (E).IsOmega (e ω) := image_omega_l (hEN := hE.1) e hi he hZF (internal_foundation_l O hZF hU) hω
    (fun T => KP.difference_exists_d (ZF.modelsKP hE) T (e ω))
  have mem {a b} := image_member_l e hi he (a := a) (b := b)
  rw [ZF.cf_omega_countable_l J hE hw, ZF.cf_omega_countable_l I hZF hω]
  constructor
  · rintro ⟨Y, hY, hc⟩
    obtain_dep ⟨A, hAα, hAc, hYA⟩ := proper_set_cover_l O hZFC hU hω hPr hb e hv hY.2.1 hc
    have hα := image_ordinal_reflect_l e hi he hE.1 hY.1.1
    have hl : M.IsLimitOrdinal α := by
      refine ⟨hα, ?_, ?_⟩
      · obtain_dep ⟨y, hy⟩ := hY.1.2.1
        obtain_dep ⟨x, hx, _⟩ := (he α y).mp hy
        exact ⟨x, hx⟩
      · intro x hx
        obtain_dep ⟨y, hy, hxy⟩ := hY.1.2.2 (e x) (mem.mpr hx)
        obtain ⟨z, hz, rfl⟩ := (he α y).mp hy
        exact ⟨z, hz, mem.mp hxy⟩
    refine ⟨A, ⟨hl, hAα, fun x => ⟨?_, ?_⟩⟩, hAc⟩
    · intro hx
      obtain_dep ⟨y, hy, hxy⟩ := (hY.2.2 (e x)).mp (mem.mpr hx)
      obtain ⟨a, ha, rfl⟩ := (he A y).mp (hYA y hy)
      exact ⟨a, ha, mem.mp hxy⟩
    · rintro ⟨a, ha, hxa⟩
      exact hα.transitive a (hAα a ha) x hxa
  · rintro ⟨A, hA, F, hF⟩
    exact ⟨e A, image_cofinal_subset_l e hi he hZF.1 (internal_foundation_l O hZF hU) hA, e F,
      image_injection_l (hEN := hE.1) (hPN := internal_pair_l O hZF hU) e hi he hF⟩

/-- 旧共尾度大于 ω 时，每个新可数子集都有严格的旧序数界；无需目标序数正则。 -/
theorem proper_countable_bounded_l {ω b α cf} (hω : M.IsOmega ω) (hPr : Proper_d I ω B R z) (hb : U b)
    (e : M.Domain → (E).Domain) (he : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y)
    (hv : ∀ a s, Check_d M b a s → Qval_d M B R z U s (e a))
    (hcf : M.IsCofinality I cf α) (hωcf : M.mem ω cf) {Y : (E).Domain}
    (hY : (E).MemberSubset Y (e α)) (hc : (E).CardinalLessOrEqual J Y (e ω)) :
    ∃ β, M.mem β α ∧ (E).MemberSubset Y (e β) := by
  obtain_dep ⟨A, hAα, hAc, hYA⟩ := proper_set_cover_l O hZFC hU hω hPr hb e hv hY hc
  obtain_dep ⟨β, hβ, hAb⟩ := (ZF.small_subset_bounded_l I hZF hcf hAα hωcf hAc).exists_bound
  obtain_dep ⟨F, hF⟩ := hcf.hasCofinalSequence
  obtain_dep ⟨γ, hγ, hβγ⟩ := hF.isLimitOrdinal.2.2 β hβ
  refine ⟨γ, hγ, fun y hy => ?_⟩
  obtain ⟨a, ha, rfl⟩ := (he A y).mp (hYA y hy)
  exact (he γ (e a)).mpr ⟨a, (hAb a ha).elim (fun h => h.symm ▸ hβγ)
    (fun h => (hF.isLimitOrdinal.1.mem hγ).transitive β hβγ a h), rfl⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_Cofinality

section _merged_1_Injection
/-! # proper 力迫中的旧集合单射反射

将旧集合的规范名称送入通用可数覆盖构造。正条件下的规范名称覆盖反射为
真实旧集合的包含关系，因而直接取得地模型中的可数性见证。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z : M.Domain}
variable (O : Cond_order_d M B R z) (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))
include O

/-- 旧集合到旧 ω 的实际单射力迫，必已由地模型中的可数性见证实现。 -/
theorem proper_injection_reflect_l {ω b X t w f p} (hω : M.IsOmega ω) (hPr : Proper_d I ω B R z)
    (hb : M.mem b B) (hp : Below_d M B R z p b) (ht : Check_d M b X t) (hw : Check_d M b ω w)
    (hf : Inj_name_d M B R z p t w f) : M.CardinalLessOrEqual I X ω := by
  obtain_dep ⟨q, hqp, A, s, _, ha, hs, h⟩ := proper_name_cover_l O hZFC hω hPr hb hp ht hw hf
  have hXA := check_cover_reflect_l O hZF hb ht hs (below_trans_l O hb hqp hp) h
  obtain_dep ⟨g, hg⟩ := ZF.exists_inclusionInjection hZF I hXA
  obtain_dep ⟨j, hj⟩ := ha
  exact ZF.exists_compositionInjection hZF I hg hj

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_Injection

section _merged_2_Countable
/-! # proper 泛型扩张的可数性反射与 ω₁ 保持

扩张中的实际单射先经真值定理取回一个力迫条件，再反射到地模型。
由此得到全部旧集合的可数性双向对应，地模型 ω 的 Hartogs 序数因而精确保留。
同一个规范嵌入还给出新可数集合的旧覆盖、精确 ω 共尾度保持与旧序数界。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z : M.Domain} {U : M.Domain → Prop}
variable (O : Cond_order_d M B R z) (hZFC : M.Models ZFC) (hU : Generic_d M B R z U)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))
local_alias "E" => extension_l M hZF B R z U
local_alias "J" => kpair_interpretation_l E (extension_ext_l O hZF hU) (internal_pair_l O hZF hU)

theorem proper_countable_reflect_l {ω b X} (hω : M.IsOmega ω) (hPr : Proper_d I ω B R z) (hb : U b)
    (e : M.Domain → (E).Domain) (hv : ∀ a s, Check_d M b a s → Qval_d M B R z U s (e a))
    (hc : (E).CardinalLessOrEqual J (e X) (e ω)) : M.CardinalLessOrEqual I X ω := by
  obtain_dep ⟨F, hF⟩ := hc
  obtain_dep ⟨f, hfn, hf⟩ := value_name_l F
  obtain_dep ⟨t, ht, htn, _⟩ := zf_check_l M hZF (hU.proper b hb).1 X
  obtain_dep ⟨w, hw, hwn, _⟩ := zf_check_l M hZF (hU.proper b hb).1 ω
  let ρ := fn_env_l t w f
  let η := fn_env_l (e X) (e ω) F
  have hρ : Env_val_d hZF ρ η := by
    intro s
    cases s with
    | free _ => exact hv ω w hw
    | bound i => exact Fin.cases hf (Fin.cases (hv X t ht) (fun _ => hv ω w hw)) i
  have hsat : Formula.satisfies η inj_body_m :=
    (Formula.satisfies_isInjectionFromTo_iff J (extension_ext_l O hZF hU) η .newest (.bound 1) (.bound 2)).mpr hF
  obtain_dep ⟨p, hp, hforce⟩ := (forcing_truth_l O hZF hU inj_body_m inj_body_closed_l ρ η hρ).mpr hsat
  obtain_dep ⟨r, hr, hrp, hrb⟩ := hU.directed p b hp hb
  have hr' := hU.proper r hr
  have hforce' := (forces_regular_l O hZF inj_body_m ρ (fun s => qval_name_l (hρ s))).1
    p r (hU.proper p hp).1 ⟨hr'.1, hr'.2, hrp⟩ hforce
  exact proper_injection_reflect_l O hZFC hω hPr (hU.proper b hb).1 ⟨hr'.1, hr'.2, hrb⟩ ht hw
    ⟨htn, hwn, hfn, hforce'⟩

/-- 一次构造规范嵌入，所有旧集合同时满足可数性的精确双向对应。 -/
theorem proper_countable_l {ω b} (hω : M.IsOmega ω) (hPr : Proper_d I ω B R z) (hb : U b) :
    ∃ e : M.Domain → (E).Domain,
      (∀ a s, Check_d M b a s → Qval_d M B R z U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      (∀ X, (E).CardinalLessOrEqual J (e X) (e ω) ↔ M.CardinalLessOrEqual I X ω) ∧
      ∀ X Y, (E).MemberSubset Y (e X) → (E).CardinalLessOrEqual J Y (e ω) →
        ∃ A, M.MemberSubset A X ∧ M.CardinalLessOrEqual I A ω ∧ (E).MemberSubset Y (e A) := by
  obtain_dep ⟨e, hv, he, hi⟩ := check_map_l O hZF hU hb
  refine_pack ⟨e, hv, he, hi, (fun X => ⟨proper_countable_reflect_l O hZFC hU hω hPr hb e hv, ?_⟩),
    fun X Y hY hc => proper_set_cover_l O hZFC hU hω hPr hb e hv hY hc⟩
  rintro ⟨F, hF⟩
  exact ⟨e F, image_injection_l (hEN := extension_ext_l O hZF hU) (hPN := internal_pair_l O hZF hU) e hi he hF⟩

/-- 地模型的第一不可数序数，在每个 proper 泛型扩张中仍恰好是第一不可数序数。 -/
theorem proper_omega_one_l {ω b κ} (hω : M.IsOmega ω) (hPr : Proper_d I ω B R z) (hb : U b)
    (e : M.Domain → (E).Domain) (hi : Function.Injective e)
    (he : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y)
    (hv : ∀ a s, Check_d M b a s → Qval_d M B R z U s (e a)) (hκ : M.IsHartogsNumber I κ ω) :
    (E).IsHartogsNumber J (e κ) (e ω) := by
  have hE := preserves_zf_l O hZF hU
  apply ZF.hartogs_bound_l J hE (image_ordinal_l e hi he hZF.1 (internal_foundation_l O hZF hU) hκ.1)
  · intro α hα
    obtain ⟨a, ha, rfl⟩ := (he κ α).mp hα
    obtain_dep ⟨F, hF⟩ := (hκ.2 a (hκ.1.mem ha)).mp ha
    exact ⟨e F, image_injection_l (hEN := hE.1) (hPN := internal_pair_l O hZF hU) e hi he hF⟩
  · exact fun hc => hκ.not_cardinalLessOrEqual (ZF.modelsKP hZF)
      (proper_countable_reflect_l O hZFC hU hω hPr hb e hv hc)

/-- 规范嵌入、ZFC、ω₁、可数覆盖及可数共尾性保持一次装配。 -/
theorem proper_extension_l {ω b κ} (hω : M.IsOmega ω) (hPr : Proper_d I ω B R z) (hb : U b)
    (hκ : M.IsHartogsNumber I κ ω) : (E).Models ZFC ∧ ∃ e : M.Domain → (E).Domain,
      (∀ a s, Check_d M b a s → Qval_d M B R z U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      (E).IsOmega (e ω) ∧ (E).IsHartogsNumber J (e κ) (e ω) ∧
      (∀ X, (E).CardinalLessOrEqual J (e X) (e ω) ↔ M.CardinalLessOrEqual I X ω) ∧
      (∀ X Y, (E).MemberSubset Y (e X) → (E).CardinalLessOrEqual J Y (e ω) →
        ∃ A, M.MemberSubset A X ∧ M.CardinalLessOrEqual I A ω ∧ (E).MemberSubset Y (e A)) ∧
      (∀ α, (E).IsCofinality J (e ω) (e α) ↔ M.IsCofinality I ω α) ∧
      ∀ α cf, M.IsCofinality I cf α → M.mem ω cf → ∀ Y, (E).MemberSubset Y (e α) →
        (E).CardinalLessOrEqual J Y (e ω) → ∃ β, M.mem β α ∧ (E).MemberSubset Y (e β) := by
  have hE := preserves_zfc_l O hZFC hU
  obtain_dep ⟨e, hv, he, hi, hc, hcover⟩ := proper_countable_l O hZFC hU hω hPr hb
  have hw : (E).IsOmega (e ω) := image_omega_l (hEN := hE.1) e hi he hZF (internal_foundation_l O hZF hU) hω
    (fun T => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l hE)) T (e ω))
  exact_pack ⟨hE, e, hv, he, hi, hw, proper_omega_one_l O hZFC hU hω hPr hb e hi he hv hκ, hc, hcover,
    fun _ => proper_cf_omega_l O hZFC hU hω hPr hb e hi he hv,
    fun _ _ hcf hωcf _ hY hc => proper_countable_bounded_l O hZFC hU hω hPr hb e he hv hcf hωcf hY hc⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_2_Countable

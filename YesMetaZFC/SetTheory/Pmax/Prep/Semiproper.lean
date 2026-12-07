import YesMetaZFC.SetTheory.Pmax.Prep.LevyCardinals
import YesMetaZFC.SetTheory.Card.Cofinality.OmegaAddition
import YesMetaZFC.SetTheory.Ideal.CountableClubTrace
import YesMetaZFC.Model.Forcing.Proper.Elementary.Club
import YesMetaZFC.Model.Forcing.Proper.Elementary.Countable
import YesMetaZFC.Model.Forcing.Proper.Elementary.Cofinal
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Hull
import YesMetaZFC.Model.SetTheory.Internal.RelativizationCorrect
import YesMetaZFC.SetTheory.HereditaryFunction
import YesMetaZFC.SetTheory.HereditaryCover
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.Model.SetTheory.Reflection.RankSkolem
import YesMetaZFC.SetTheory.FinitaryTrace
import YesMetaZFC.SetTheory.IndexedChoice
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # §7.2 半适当捕壳、到正则 `H(χ)` 的提升、坏壳投影与可数族联合捕获

对应 `PMAX_MAXIMALITY.md` §7.2：
1. 定义 `κ`-捕获 `Sp_capture_d`、核心 `W = V_{κ+ω}`（`Sp_core_d`）、
   可数初等扩壳 `Sp_hull_ext_d` 与内部半适当性 `Sp_semiproper_d`；
2. 证明 `selem_restrict_l`（沿内含参数 `H₂ ∈ N` 的初等模型向下限制保持全内部初等性）、
   `selem_fseq_mem_l` 与 `sp_club_trace_mem_l`；
3. 借助全层 currying 司寇伦包 `Sp_pack_d`（`sp_skolem_pack_exists_l`）构造 `X[Y₀]`，
   证明 `sp_lift_hchi_l`（保持 `ω₁` 迹、`Y ∩ W = Y₀`、捕获目标族且继续封闭）；
4. 通过更大 `H(Θ)` 上的 `fc_trace_club_l` + `selem_club_mem_l` 证明 `sp_bad_hchi_stationary_l`
   （非半适当在任意包含核心的正则 `H(χ)` 上生成真实平稳坏壳集）；
5. 经 `indexed_choice_l` 联合迭代得到 `sp_countable_families_l`。
-/

namespace YesMetaZFC.SetTheory.Pmax.Prep
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.InnerModel
universe u
variable {M : Structure.{u}}

section CoreDefs

/-- 可数壳 `Y` 捕获 `A ⊆ 𝒫(κ)`：存在 `B ∈ A ∩ Y` 使迹 `b = Y ∩ κ` 属于 `B`。 -/
set_predicate Sp_capture_d / sp_capture_m (κ A Y) in M :=
  ⟪∃ B b, B ∈ A ∧ B ∈ Y ∧ (∀ x, x ∈ b ↔ x ∈ Y ∧ x ∈ κ) ∧ b ∈ B⟫

/-- 固定核心 `W = V_{κ+ω}`。 -/
noncomputable def Sp_core_d {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (ω κ W : M.Domain) : Prop :=
  ∃ ℓ, M.IsOrdinalAddition I ℓ κ ω ∧ V_d I ℓ W

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) in
/-- 在内部结构 `(W, ∈_R)`（码为 `c`）中，可数初等子模型 `X` 保持 `κ`-迹且捕获 `A` 的可数初等扩壳 `Y`。 -/
set_predicate Sp_hull_ext_d / sp_hull_ext_m (ω κ c W R A X Y) in M using I :=
  ⟪Y ⊆ W ∧ Formula.satisfies_cardinalLessOrEqual_iff(Y, ω) ∧ X ⊆ Y ∧ (∀ ξ ∈ κ, ξ ∈ Y ↔ ξ ∈ X) ∧ (∃ d S, ssub_sat_l(c, d, W, R, Y, S) ∧
    selem_sat_l(ω, c, d)) ∧ Sp_capture_d(κ, A, Y)⟫

@[simp] theorem sp_hull_ext_closed_l {𝒞 : OrderedPairConvention} {d} (ω κ c W R A X Y : Term d)
    (hω : ω.freeSupport = []) (hκ : κ.freeSupport = []) (hc : c.freeSupport = [])
    (hW : W.freeSupport = []) (hR : R.freeSupport = []) (hA : A.freeSupport = [])
    (hX : X.freeSupport = []) (hY : Y.freeSupport = []) :
    (sp_hull_ext_m (𝒞 := 𝒞) ω κ c W R A X Y).FreeClosed :=
  sp_hull_ext_m_freeClosed (𝒞 := 𝒞) ω κ c W R A X Y hω hκ hc hW hR hA hX hY

/-- 核心 `W = V_{κ+ω}` 上的半适当性：俱乐部多含 `A` 的可数壳均可保 `κ`-迹扩张捕获 `A`。 -/
noncomputable def Sp_semiproper_d {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (ω κ A : M.Domain) : Prop :=
  ∀ ℓ W c R, M.IsOrdinalAddition I ℓ κ ω → V_d I ℓ W → Smem_d I c W R → M.mem A W →
    ∃ C, Cc_club_d I ω W C ∧ ∀ X, M.mem X C → M.mem A X → ∃ Y, Sp_hull_ext_d I ω κ c W R A X Y

/-- 存在核心 `W = V_{κ+ω}`，且 `κ ∈ κ + ω` 并在 `W` 上诱导出 `Smem_d`。 -/
theorem sp_core_exists_l (hZFC : M.Models ZFC) {ω κ : M.Domain}
    (hω : M.IsOmega ω) (hκ : M.IsOrdinal κ) :
    let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
    ∃ ℓ W c R, M.IsOrdinalAddition I ℓ κ ω ∧ M.IsLimitOrdinal ℓ ∧ M.mem κ ℓ ∧
      V_d I ℓ W ∧ Smem_d I c W R := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  obtain_dep ⟨ℓ, hAdd, _⟩ := ZF.ordinalAddition_existsUnique hZF I κ (hω.isOrdinal hKP)
  have hLim := (ZF.ordinalAddition_isNormalOrdinalFunction hZF I hκ).limit_value (hω.isLimitOrdinal hKP) hAdd
  obtain_dep ⟨e, he, heω⟩ := hω.1.1
  have hκℓ : M.mem κ ℓ := (ZF.ordinalAddition_mem_iff hZF I (hω.isOrdinal hKP) hAdd).mpr
    (Or.inr ⟨e, heω, (ZF.ordinalAddition_zero_iff hZF I he).mpr rfl⟩)
  obtain_dep ⟨W, hW⟩ := ZF.v_exists_l I hZF hLim.1
  obtain_dep ⟨c, R, hm, hr⟩ := smdl_membership_l I hZF ⟨κ, ZF.v_ordinal_mem_l I hZF hW hκℓ⟩
  exact_pack ⟨ℓ, W, c, R, hAdd, hLim, hκℓ, hW, hm, hr⟩

/-- 若 `A ⊆ 𝒫(κ)`，则 `A` 必落入核心 `W = V_{κ+ω}`。 -/
theorem sp_pow_sub_core_mem_l (hZF : M.Models ZF) {ω κ ℓ W A : M.Domain}
    (hω : M.IsOmega ω) (hκ : M.IsOrdinal κ)
    (hAdd : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP hZF)) ℓ κ ω)
    (hW : V_d (kp_pair_l (ZF.modelsKP hZF)) ℓ W)
    (hA : ∀ B, M.mem B A → M.MemberSubset B κ) : M.mem A W := by
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  obtain_dep ⟨n₀, hn₀, hn₀ω⟩ := hω.1.1
  obtain_dep ⟨n₁, hn₁, hn₁ω⟩ := hω.1.2 n₀ hn₀ω
  obtain_dep ⟨n₂, hn₂, hn₂ω⟩ := hω.1.2 n₁ hn₁ω
  obtain ⟨s₀, hs₀⟩ := ZF.ordinalAddition_existsUnique hZF I κ (hω.members_areOrdinals hKP n₀ hn₀ω)
  obtain ⟨s₁, hs₁⟩ := ZF.ordinalAddition_existsUnique hZF I κ (hω.members_areOrdinals hKP n₁ hn₁ω)
  obtain ⟨s₂, hs₂⟩ := ZF.ordinalAddition_existsUnique hZF I κ (hω.members_areOrdinals hKP n₂ hn₂ω)
  have hs₀κ : s₀ = κ := (ZF.ordinalAddition_zero_iff hZF I hn₀).mp hs₀.1
  subst hs₀κ
  have h01 : M.mem s₀ s₁ := (ZF.ordinalAddition_mem_iff hZF I (hω.members_areOrdinals hKP n₁ hn₁ω) hs₁.1).mpr
    (Or.inr ⟨n₀, (hn₁ n₀).mpr (Or.inr (fun _ => Iff.rfl)), hs₀.1⟩)
  have h12 : M.mem s₁ s₂ := (ZF.ordinalAddition_mem_iff hZF I (hω.members_areOrdinals hKP n₂ hn₂ω) hs₂.1).mpr
    (Or.inr ⟨n₁, (hn₂ n₁).mpr (Or.inr (fun _ => Iff.rfl)), hs₁.1⟩)
  have h2ℓ : M.mem s₂ ℓ := (ZF.ordinalAddition_mem_iff hZF I (hω.isOrdinal hKP) hAdd).mpr
    (Or.inr ⟨n₂, hn₂ω, hs₂.1⟩)
  have h1ℓ := (ZF.ordinalAddition_isNormalOrdinalFunction hZF I hκ).limit_value
    (hω.isLimitOrdinal hKP) hAdd |>.1.transitive s₂ h2ℓ s₁ h12
  have h0ℓ := (ZF.ordinalAddition_isNormalOrdinalFunction hZF I hκ).limit_value
    (hω.isLimitOrdinal hKP) hAdd |>.1.transitive s₁ h1ℓ s₀ h01
  have hLim := (ZF.ordinalAddition_isNormalOrdinalFunction hZF I hκ).limit_value (hω.isLimitOrdinal hKP) hAdd
  obtain ⟨V₀, hV₀⟩ := ZF.v_exists_l I hZF (hLim.1.mem h0ℓ)
  obtain ⟨V₁, hV₁⟩ := ZF.v_exists_l I hZF (hLim.1.mem h1ℓ)
  obtain ⟨V₂, hV₂⟩ := ZF.v_exists_l I hZF (hLim.1.mem h2ℓ)
  have hAV₂ : M.mem A V₂ := (ZF.v_unfold_l I hZF hV₂ A).mpr ⟨s₁, V₁, h12, hV₁, fun B hBA =>
    (ZF.v_unfold_l I hZF hV₁ B).mpr ⟨s₀, V₀, h01, hV₀, fun x hxB =>
      ZF.v_ordinal_mem_l I hZF hV₀ (hA B hBA x hxB)⟩⟩
  exact ZF.v_mono_l I hZF hV₂ hW (hLim.1.transitive.memberSubset h2ℓ) A hAV₂

/-- 给定有限集/值 `y ∈ W` 与有限序列 `s : n → W`，均落在某个有限步 `V_{κ+N}` 内。 -/
theorem sp_v_step_mem_l (hZF : M.Models ZF) {ω κ ℓ W n s y : M.Domain}
    (hω : M.IsOmega ω) (hκ : M.IsOrdinal κ) (hωκ : M.MemberSubset ω κ)
    (hAdd : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP hZF)) ℓ κ ω)
    (hW : V_d (kp_pair_l (ZF.modelsKP hZF)) ℓ W)
    (hn : M.mem n ω) (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hZF)) s n W)
    (hy : M.mem y W) :
    ∃ m σ Vσ, M.mem m ω ∧ M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP hZF)) σ κ m ∧
      M.mem σ ℓ ∧ V_d (kp_pair_l (ZF.modelsKP hZF)) σ Vσ ∧ M.mem y Vσ ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hZF)) s n Vσ ∧
      M.mem s W ∧ M.mem Vσ W := by
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  have hLim := (ZF.ordinalAddition_isNormalOrdinalFunction hZF I hκ).limit_value (hω.isLimitOrdinal hKP) hAdd
  have in_step (z : M.Domain) (hz : M.mem z W) :
      ∃ m σ Vσ, M.mem m ω ∧ M.IsOrdinalAddition I σ κ m ∧ M.mem σ ℓ ∧ V_d I σ Vσ ∧ M.mem z Vσ := by
    obtain_dep ⟨α, Vα, hα, hVα, hzα⟩ := (ZF.v_limit_mem_l I hZF hW hLim.2.2 z).mp hz
    rcases (ZF.ordinalAddition_mem_iff hZF I (hω.isOrdinal hKP) hAdd).mp hα with hακ | ⟨m, hmω, hαm⟩
    · obtain_dep ⟨e, he, heω⟩ := hω.1.1
      obtain_dep ⟨σ, hσ, _⟩ := ZF.ordinalAddition_existsUnique hZF I κ (hω.members_areOrdinals hKP e heω)
      have hσκ : σ = κ := (ZF.ordinalAddition_zero_iff hZF I he).mp hσ
      subst hσκ
      obtain ⟨Vκ, hVκ⟩ := ZF.v_exists_l I hZF hκ
      have hσℓ : M.mem σ ℓ := (ZF.ordinalAddition_mem_iff hZF I (hω.isOrdinal hKP) hAdd).mpr (Or.inr ⟨e, heω, hσ⟩)
      exact_pack ⟨e, σ, Vκ, heω, hσ, hσℓ, hVκ, ZF.v_mono_l I hZF hVα hVκ (hκ.transitive.memberSubset hακ) z hzα⟩
    · exact_pack ⟨m, α, Vα, hmω, hαm, hα, hVα, hzα⟩
  have step_max (m₁ m₂ σ₁ σ₂ V₁ V₂ : M.Domain) (hm₁ : M.mem m₁ ω) (hm₂ : M.mem m₂ ω)
      (hσ₁ : M.IsOrdinalAddition I σ₁ κ m₁) (hσ₂ : M.IsOrdinalAddition I σ₂ κ m₂)
      (hσ₁ℓ : M.mem σ₁ ℓ) (hσ₂ℓ : M.mem σ₂ ℓ) (hV₁ : V_d I σ₁ V₁) (hV₂ : V_d I σ₂ V₂) :
      ∃ m σ Vσ, M.mem m ω ∧ M.IsOrdinalAddition I σ κ m ∧ M.mem σ ℓ ∧ V_d I σ Vσ ∧
        M.MemberSubset V₁ Vσ ∧ M.MemberSubset V₂ Vσ := by
    rcases (hω.members_areOrdinals hKP m₁ hm₁).trichotomy hZF.1 (hω.members_areOrdinals hKP m₂ hm₂)
        (KP.difference_exists_d hKP) (KP.intersection_exists_d hKP m₁ m₂) with hEq | h12 | h21
    · have heqm := hZF.1.eq_of_same_members m₁ m₂ hEq; subst m₂
      let ⟨_, _, hUniq⟩ := ZF.ordinalAddition_existsUnique hZF I κ (hω.members_areOrdinals hKP m₁ hm₁)
      have heqσ := (hUniq σ₁ hσ₁).trans (hUniq σ₂ hσ₂).symm; subst σ₂
      have heqV := ZF.v_unique_l I hZF hV₁ hV₂; subst V₂
      exact_pack ⟨m₁, σ₁, V₁, hm₁, hσ₁, hσ₁ℓ, hV₁, fun _ h => h, fun _ h => h⟩
    · have hσ12 : M.mem σ₁ σ₂ := (ZF.ordinalAddition_mem_iff hZF I (hω.members_areOrdinals hKP m₂ hm₂) hσ₂).mpr
        (Or.inr ⟨m₁, h12, hσ₁⟩)
      exact_pack ⟨m₂, σ₂, V₂, hm₂, hσ₂, hσ₂ℓ, hV₂, ZF.v_mono_l I hZF hV₁ hV₂ ((hLim.1.mem hσ₂ℓ).transitive.memberSubset hσ12),
        fun _ h => h⟩
    · have hσ21 : M.mem σ₂ σ₁ := (ZF.ordinalAddition_mem_iff hZF I (hω.members_areOrdinals hKP m₁ hm₁) hσ₁).mpr
        (Or.inr ⟨m₂, h21, hσ₂⟩)
      exact_pack ⟨m₁, σ₁, V₁, hm₁, hσ₁, hσ₁ℓ, hV₁, fun _ h => h,
        ZF.v_mono_l I hZF hV₂ hV₁ ((hLim.1.mem hσ₁ℓ).transitive.memberSubset hσ21)⟩
  let φ : UnarySchema 6 := {
    code := closedₛ .existsE (.existsE (.existsE (.conj (.mem (.bound 2) (.bound 9))
      (.conj (Formula.isOrdinalAddition kpair_convention_l (.bound 1) (.bound 8) (.bound 2))
      (.conj (.mem (.bound 1) (.bound 7))
      (.conj (v_m kpair_convention_l (.bound 1) .newest)
      (.conj (.mem (.bound 4) .newest)
        (Formula.forallMem (.bound 3) (.imp (.mem .newest (.bound 7))
          (.existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 7))
            (.mem .newest (.bound 2))))))))))))) }
  let ρ : Env M 6 := (((((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push κ).push ℓ).push n).push s).push y
  have hφ k : φ.denote ρ k ↔ ∃ m σ Vσ, M.mem m ω ∧ M.IsOrdinalAddition I σ κ m ∧
      M.mem σ ℓ ∧ V_d I σ Vσ ∧ M.mem y Vσ ∧ ∀ i, M.mem i k → M.mem i n → ∃ x, M.PairMember I i x s ∧ M.mem x Vσ := by
    simp only [schema_eval, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_isOrdinalAddition_iff I hZF.1,
      v_sat_l I hZF.1, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_orderedPairMem_iff I, Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  obtain_dep ⟨m, σ, Vσ, hmω, hσAdd, hσℓ, hVσ, hyσ, hall⟩ := (hφ n).mp (hω.induction _ (ZF.separation_exists_d hZF φ ρ ω)
    (fun e he => (hφ e).mpr (let ⟨m, σ, V, hm, hAdd', hσℓ, hV, hyV⟩ := in_step y hy; ⟨m, σ, V, hm, hAdd', hσℓ, hV, hyV, fun i hi => (he i hi).elim⟩))
    (fun k hk ih j hjk => (hφ j).mpr (by
      obtain_dep ⟨m₁, σ₁, V₁, hm₁, hAdd₁, hσ₁ℓ, hV₁, hy₁, hAll₁⟩ := (hφ k).mp ih
      by_cases hkn : M.mem k n
      · obtain_dep ⟨x, hxW, hkx⟩ := hs.2.2 k hkn
        obtain_dep ⟨m₂, σ₂, V₂, hm₂, hAdd₂, hσ₂ℓ, hV₂, hx₂⟩ := in_step x hxW
        obtain_dep ⟨m, σ, V, hm, hAdd', hσℓ, hV, h1V, h2V⟩ := step_max m₁ m₂ σ₁ σ₂ V₁ V₂ hm₁ hm₂ hAdd₁ hAdd₂ hσ₁ℓ hσ₂ℓ hV₁ hV₂
        refine_pack ⟨m, σ, V, hm, hAdd', hσℓ, hV, h1V y hy₁, fun i hij hin => ?_⟩
        rcases (hjk i).mp hij with hik | hiEq
        · obtain_dep ⟨v, hv₁, hiv⟩ := hAll₁ i hik hin
          exact ⟨v, hv₁, h1V v hiv⟩
        · have hiEq' : i = k := hZF.1.eq_of_same_members i k hiEq
          subst i
          exact ⟨x, hkx, h2V x hx₂⟩
      · refine_pack ⟨m₁, σ₁, V₁, hm₁, hAdd₁, hσ₁ℓ, hV₁, hy₁, fun i hij hin => ?_⟩
        rcases (hjk i).mp hij with hik | hiEq
        · exact hAll₁ i hik hin
        · exact False.elim (hkn ((hZF.1.eq_of_same_members i k hiEq) ▸ hin)))) n hn)
  -- 为 s 与 V_σ 寻找更高一步 V_{σ + 4} ⊆ W
  obtain_dep ⟨m₁, hm₁, hm₁ω⟩ := hω.1.2 m hmω
  obtain_dep ⟨m₂, hm₂, hm₂ω⟩ := hω.1.2 m₁ hm₁ω
  obtain_dep ⟨m₃, hm₃, hm₃ω⟩ := hω.1.2 m₂ hm₂ω
  obtain_dep ⟨m₄, hm₄, hm₄ω⟩ := hω.1.2 m₃ hm₃ω
  obtain_dep ⟨σ₁, hσ₁, _⟩ := ZF.ordinalAddition_existsUnique hZF I κ (hω.members_areOrdinals hKP m₁ hm₁ω)
  obtain_dep ⟨σ₂, hσ₂, _⟩ := ZF.ordinalAddition_existsUnique hZF I κ (hω.members_areOrdinals hKP m₂ hm₂ω)
  obtain_dep ⟨σ₃, hσ₃, _⟩ := ZF.ordinalAddition_existsUnique hZF I κ (hω.members_areOrdinals hKP m₃ hm₃ω)
  obtain_dep ⟨σ₄, hσ₄, _⟩ := ZF.ordinalAddition_existsUnique hZF I κ (hω.members_areOrdinals hKP m₄ hm₄ω)
  have h01 : M.mem σ σ₁ := (ZF.ordinalAddition_mem_iff hZF I (hω.members_areOrdinals hKP m₁ hm₁ω) hσ₁).mpr (Or.inr ⟨m, (hm₁ m).mpr (Or.inr (fun _ => Iff.rfl)), hσAdd⟩)
  have h12 : M.mem σ₁ σ₂ := (ZF.ordinalAddition_mem_iff hZF I (hω.members_areOrdinals hKP m₂ hm₂ω) hσ₂).mpr (Or.inr ⟨m₁, (hm₂ m₁).mpr (Or.inr (fun _ => Iff.rfl)), hσ₁⟩)
  have h23 : M.mem σ₂ σ₃ := (ZF.ordinalAddition_mem_iff hZF I (hω.members_areOrdinals hKP m₃ hm₃ω) hσ₃).mpr (Or.inr ⟨m₂, (hm₃ m₂).mpr (Or.inr (fun _ => Iff.rfl)), hσ₂⟩)
  have h34 : M.mem σ₃ σ₄ := (ZF.ordinalAddition_mem_iff hZF I (hω.members_areOrdinals hKP m₄ hm₄ω) hσ₄).mpr (Or.inr ⟨m₃, (hm₄ m₃).mpr (Or.inr (fun _ => Iff.rfl)), hσ₃⟩)
  have h4ℓ : M.mem σ₄ ℓ := (ZF.ordinalAddition_mem_iff hZF I (hω.isOrdinal hKP) hAdd).mpr (Or.inr ⟨m₄, hm₄ω, hσ₄⟩)
  have h3ℓ := hLim.1.transitive σ₄ h4ℓ σ₃ h34
  have h2ℓ := hLim.1.transitive σ₃ h3ℓ σ₂ h23
  have h1ℓ := hLim.1.transitive σ₂ h2ℓ σ₁ h12
  obtain ⟨V₁, hV₁⟩ := ZF.v_exists_l I hZF (hLim.1.mem h1ℓ)
  obtain ⟨V₂, hV₂⟩ := ZF.v_exists_l I hZF (hLim.1.mem h2ℓ)
  obtain ⟨V₃, hV₃⟩ := ZF.v_exists_l I hZF (hLim.1.mem h3ℓ)
  obtain ⟨V₄, hV₄⟩ := ZF.v_exists_l I hZF (hLim.1.mem h4ℓ)
  have hVσW : M.mem Vσ W := ZF.v_mono_l I hZF hV₁ hW (hLim.1.transitive.memberSubset h1ℓ) Vσ (ZF.v_mem_l I hZF hVσ hV₁ h01)
  have hsFnV : M.IsSetFunctionFromTo I s n Vσ := ⟨hs.1, hs.2.1, fun i hi => by
    obtain_dep ⟨x, hix, hxσ⟩ := hall i hi hi
    exact ⟨x, hxσ, hix⟩⟩
  have hκσ : M.MemberSubset κ σ := by
    obtain_dep ⟨e, he, heω⟩ := hω.1.1
    rcases (hω.members_areOrdinals hKP m hmω).trichotomy hZF.1 (hω.members_areOrdinals hKP e heω)
        (KP.difference_exists_d hKP) (KP.intersection_exists_d hKP m e) with hEq | hme | hem
    · have heq := hZF.1.eq_of_same_members m e hEq; subst m
      rw [(ZF.ordinalAddition_zero_iff hZF I he).mp hσAdd]; exact fun _ h => h
    · exact False.elim (he m hme)
    · have hκMem : M.mem κ σ := (ZF.ordinalAddition_mem_iff hZF I (hω.members_areOrdinals hKP m hmω) hσAdd).mpr
        (Or.inr ⟨e, hem, (ZF.ordinalAddition_zero_iff hZF I he).mpr rfl⟩)
      exact (hLim.1.mem hσℓ).transitive κ hκMem
  have hsV₄ : M.mem s V₄ := (ZF.v_unfold_l I hZF hV₄ s).mpr ⟨σ₃, V₃, h34, hV₃, fun p hp => by
    obtain_dep ⟨i, x, hC⟩ := hs.1.1 p hp
    have hi := hs.input_mem_of_pairMember ⟨p, hC, hp⟩
    obtain_dep ⟨x', hx'σ, hix⟩ := hsFnV.2.2 i hi
    have hxEq : x' = x := hs.1.2 i x' x hix ⟨p, hC, hp⟩
    subst x'
    have hiVσ : M.mem i Vσ := ZF.v_ordinal_mem_l I hZF hVσ (hκσ i (hωκ i ((hω.isOrdinal hKP).transitive n hn i hi)))
    obtain_dep ⟨t₁, t₂, ht₁, ht₂, hpt⟩ := (show KPair_d M p i x from hC)
    have ht₁V₁ : M.mem t₁ V₁ := (ZF.v_unfold_l I hZF hV₁ t₁).mpr ⟨σ, Vσ, h01, hVσ, fun z hz => (ht₁ z).mp hz ▸ hiVσ⟩
    have ht₂V₁ : M.mem t₂ V₁ := (ZF.v_unfold_l I hZF hV₁ t₂).mpr ⟨σ, Vσ, h01, hVσ, fun z hz =>
      ((ht₂ z).mp hz).elim (fun e => e ▸ hiVσ) (fun e => e ▸ hx'σ)⟩
    have hpV₂ : M.mem p V₂ := (ZF.v_unfold_l I hZF hV₂ p).mpr ⟨σ₁, V₁, h12, hV₁, fun z hz =>
      ((hpt z).mp hz).elim (fun e => e ▸ ht₁V₁) (fun e => e ▸ ht₂V₁)⟩
    exact ZF.v_mono_l I hZF hV₂ hV₃ ((hLim.1.mem h3ℓ).transitive.memberSubset h23) p hpV₂⟩
  exact_pack ⟨m, σ, Vσ, hmω, hσAdd, hσℓ, hVσ, hyσ, hsFnV,
    ZF.v_mono_l I hZF hV₄ hW (hLim.1.transitive.memberSubset h4ℓ) s hsV₄, hVσW⟩

/-- 对 `κ` 内部关系（域与值域皆在 `κ` 中）成员自动落入核心 `W = V_{κ+ω}`。 -/
theorem sp_core_rel_mem_l (hZF : M.Models ZF) {ω κ ℓ W F : M.Domain}
    (hω : M.IsOmega ω) (hκ : M.IsOrdinal κ)
    (hAdd : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP hZF)) ℓ κ ω)
    (hW : V_d (kp_pair_l (ZF.modelsKP hZF)) ℓ W)
    (hF : ∀ p, M.mem p F → ∃ a b, M.mem a κ ∧ M.mem b κ ∧ KPair_d M p a b) :
    M.mem F W := by
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  obtain_dep ⟨n₀, hn₀, hn₀ω⟩ := hω.1.1
  obtain_dep ⟨n₁, hn₁, hn₁ω⟩ := hω.1.2 n₀ hn₀ω
  obtain_dep ⟨n₂, hn₂, hn₂ω⟩ := hω.1.2 n₁ hn₁ω
  obtain_dep ⟨n₃, hn₃, hn₃ω⟩ := hω.1.2 n₂ hn₂ω
  obtain ⟨s₀, hs₀⟩ := ZF.ordinalAddition_existsUnique hZF I κ (hω.members_areOrdinals hKP n₀ hn₀ω)
  obtain ⟨s₁, hs₁⟩ := ZF.ordinalAddition_existsUnique hZF I κ (hω.members_areOrdinals hKP n₁ hn₁ω)
  obtain ⟨s₂, hs₂⟩ := ZF.ordinalAddition_existsUnique hZF I κ (hω.members_areOrdinals hKP n₂ hn₂ω)
  obtain ⟨s₃, hs₃⟩ := ZF.ordinalAddition_existsUnique hZF I κ (hω.members_areOrdinals hKP n₃ hn₃ω)
  have hs₀κ : s₀ = κ := (ZF.ordinalAddition_zero_iff hZF I hn₀).mp hs₀.1
  subst hs₀κ
  have hLim := (ZF.ordinalAddition_isNormalOrdinalFunction hZF I hκ).limit_value (hω.isLimitOrdinal hKP) hAdd
  have h01 : M.mem s₀ s₁ := (ZF.ordinalAddition_mem_iff hZF I (hω.members_areOrdinals hKP n₁ hn₁ω) hs₁.1).mpr
    (Or.inr ⟨n₀, (hn₁ n₀).mpr (Or.inr (fun _ => Iff.rfl)), hs₀.1⟩)
  have h12 : M.mem s₁ s₂ := (ZF.ordinalAddition_mem_iff hZF I (hω.members_areOrdinals hKP n₂ hn₂ω) hs₂.1).mpr
    (Or.inr ⟨n₁, (hn₂ n₁).mpr (Or.inr (fun _ => Iff.rfl)), hs₁.1⟩)
  have h23 : M.mem s₂ s₃ := (ZF.ordinalAddition_mem_iff hZF I (hω.members_areOrdinals hKP n₃ hn₃ω) hs₃.1).mpr
    (Or.inr ⟨n₂, (hn₃ n₂).mpr (Or.inr (fun _ => Iff.rfl)), hs₂.1⟩)
  have h3ℓ : M.mem s₃ ℓ := (ZF.ordinalAddition_mem_iff hZF I (hω.isOrdinal hKP) hAdd).mpr (Or.inr ⟨n₃, hn₃ω, hs₃.1⟩)
  have h2ℓ := hLim.1.transitive s₃ h3ℓ s₂ h23
  have h1ℓ := hLim.1.transitive s₂ h2ℓ s₁ h12
  have h0ℓ := hLim.1.transitive s₁ h1ℓ s₀ h01
  obtain ⟨V₀, hV₀⟩ := ZF.v_exists_l I hZF (hLim.1.mem h0ℓ)
  obtain ⟨V₁, hV₁⟩ := ZF.v_exists_l I hZF (hLim.1.mem h1ℓ)
  obtain ⟨V₂, hV₂⟩ := ZF.v_exists_l I hZF (hLim.1.mem h2ℓ)
  obtain ⟨V₃, hV₃⟩ := ZF.v_exists_l I hZF (hLim.1.mem h3ℓ)
  have hFV₃ : M.mem F V₃ := (ZF.v_unfold_l I hZF hV₃ F).mpr ⟨s₂, V₂, h23, hV₂, fun p hp => by
    obtain_dep ⟨a, b, ha, hb, t₁, t₂, ht₁, ht₂, hpt⟩ := hF p hp
    have haV₀ := ZF.v_ordinal_mem_l I hZF hV₀ ha
    have hbV₀ := ZF.v_ordinal_mem_l I hZF hV₀ hb
    have ht₁V₁ : M.mem t₁ V₁ := (ZF.v_unfold_l I hZF hV₁ t₁).mpr ⟨s₀, V₀, h01, hV₀, fun z hz => (ht₁ z).mp hz ▸ haV₀⟩
    have ht₂V₁ : M.mem t₂ V₁ := (ZF.v_unfold_l I hZF hV₁ t₂).mpr ⟨s₀, V₀, h01, hV₀, fun z hz =>
      ((ht₂ z).mp hz).elim (fun e => e ▸ haV₀) (fun e => e ▸ hbV₀)⟩
    exact (ZF.v_unfold_l I hZF hV₂ p).mpr ⟨s₁, V₁, h12, hV₁, fun z hz =>
      ((hpt z).mp hz).elim (fun e => e ▸ ht₁V₁) (fun e => e ▸ ht₂V₁)⟩⟩
  exact ZF.v_mono_l I hZF hV₃ hW (hLim.1.transitive.memberSubset h3ℓ) F hFV₃

end CoreDefs

section ElementaryHelpers

/-- 若传递模型 `(H, ∈)` 含空集并对可数集单元素插入封闭，则 `X ≺ H` 对 `X` 中的内部有限序列封闭。 -/
theorem selem_fseq_mem_l (hZF : M.Models ZF) {ω c d H R X S n s} (hω : M.IsOmega ω)
    (hM : Smem_d (kp_pair_l (ZF.modelsKP hZF)) c H R) (hH : M.TransitiveSet H)
    (hEmp : ∃ e, M.mem e H ∧ ∀ z, ¬ M.mem z e)
    (hIns : ∀ r p, M.mem r H → M.mem p H → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP hZF)) r ω →
      ∃ r', M.mem r' H ∧ ∀ z, M.mem z r' ↔ M.mem z r ∨ z = p)
    (hS : Ssub_d (kp_pair_l (ZF.modelsKP hZF)) c d H R X S)
    (he : Selem_d (kp_pair_l (ZF.modelsKP hZF)) ω c d)
    (hωX : M.mem ω X) (hn : M.mem n ω)
    (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hZF)) s n X) : M.mem s X := by
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  let L := smdl_structure_l I (R := R) hM.1.2.1
  let Q := smdl_structure_l I (R := S) hS.target.2.1
  have hωSub := selem_omega_subset_l I hM.2 hH hZF hω hS he hωX
  have kpair_in_H {a b} (ha : M.mem a H) (hb : M.mem b H) :
      ∃ p, M.mem p H ∧ KPair_d M p a b := by
    obtain_dep ⟨e, heH, heEmp⟩ := hEmp
    have heCnt : M.CardinalLessOrEqual I e ω := ZF.exists_inclusionInjection hZF I fun z hz => (heEmp z hz).elim
    obtain_dep ⟨s₁, hs₁H, hs₁⟩ := hIns e a heH ha heCnt
    have hs₁Cnt := ZF.countable_insert_l I hZF hω heCnt hs₁
    obtain_dep ⟨s₂, hs₂H, hs₂⟩ := hIns s₁ b hs₁H hb hs₁Cnt
    have hs₂Cnt := ZF.countable_insert_l I hZF hω hs₁Cnt hs₂
    obtain_dep ⟨p₀, hp₀H, hp₀⟩ := hIns e s₁ heH hs₁H heCnt
    have hp₀Cnt := ZF.countable_insert_l I hZF hω heCnt hp₀
    obtain_dep ⟨p, hpH, hp⟩ := hIns p₀ s₂ hp₀H hs₂H hp₀Cnt
    refine_pack ⟨p, hpH, s₁, s₂, ?_, ?_, ?_⟩
    · intro z; exact (hs₁ z).trans ⟨fun h => h.elim (fun h' => (heEmp z h').elim) id, Or.inr⟩
    · intro z; exact (hs₂ z).trans ⟨fun h => h.elim (fun h' => Or.inl ((hs₁ z).mp h' |>.elim (fun h'' => (heEmp z h'').elim) id)) Or.inr,
        fun h => h.elim (fun h' => Or.inl ((hs₁ z).mpr (Or.inr h'))) Or.inr⟩
    · intro z; exact (hp z).trans ⟨fun h => h.elim (fun h' => Or.inl ((hp₀ z).mp h' |>.elim (fun h'' => (heEmp z h'').elim) id)) Or.inr,
        fun h => h.elim (fun h' => Or.inl ((hp₀ z).mpr (Or.inr h'))) Or.inr⟩
  let ρ : Env M 2 := (⟨fun _ => X, fun _ => X⟩ : Env M 1).push s
  let φ : UnarySchema 2 := {
    code := closedₛ .existsE (.conj (.mem .newest (.bound 3))
      (Formula.isRestriction kpair_convention_l .newest (.bound 2) (.bound 1))) }
  have hφ k : φ.denote ρ k ↔ ∃ r, M.mem r X ∧ M.IsRestrictionOf I r s k := by
    simp only [schema_eval, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_isRestriction_iff I,
      Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  have hall : ∀ k, M.mem k ω → ∃ r, M.mem r X ∧ M.IsRestrictionOf I r s k := by
    intro k hk
    refine (hφ k).mp (hω.induction _ (ZF.separation_exists_d hZF φ ρ ω) ?_ ?_ k hk)
    · intro e₀ he₀
      refine (hφ e₀).mpr ?_
      obtain_dep ⟨e₁, he₁H, he₁⟩ := hEmp
      let φ₀ : UnarySchema 0 := { code := closedₛ .forallE (.neg (.mem .newest (.bound 1))) }
      let ρ₀L : Env L 0 := ⟨Fin.elim0, fun _ => ⟨e₁, he₁H⟩⟩
      let ρ₀Q : Env Q 0 := ⟨Fin.elim0, fun _ => ⟨ω, hωX⟩⟩
      obtain_dep ⟨r, hr⟩ := selem_witness_l I hZF hω hS he φ₀ ρ₀L ρ₀Q (fun i => Fin.elim0 i)
        ⟨⟨e₁, he₁H⟩, fun z hz => he₁ z.val ((smem_member_l I hM.1 hM.2 z _).mp hz)⟩
      have hrEmp : ∀ z, ¬ M.mem z r.val := fun z hz =>
        hr ⟨z, hH r.val (hS.subset r.val r.property) z hz⟩
          ((smem_member_l I hM.1 hM.2 ⟨z, _⟩ ⟨r.val, _⟩).mpr hz)
      refine ⟨r.val, r.property, ⟨fun p hp => (hrEmp p hp).elim, fun i y => ?_⟩⟩
      exact ⟨fun ⟨q, _, hq⟩ => (hrEmp q hq).elim, fun h => (he₀ i h.1).elim⟩
    · intro k hk ih m hmk
      refine (hφ m).mpr ?_
      obtain_dep ⟨r, hrX, hrRestr⟩ := (hφ k).mp ih
      by_cases hkn : M.mem k n
      · obtain_dep ⟨y, hyX, hky⟩ := hs.2.2 k hkn
        have hkX := hωSub k hk
        obtain_dep ⟨p, hpH, hpKP⟩ := kpair_in_H (hS.subset k hkX) (hS.subset y hyX)
        have hrCnt : M.CardinalLessOrEqual I r ω := by
          obtain ⟨r₀, hr₀⟩ := ZF.exists_restriction hZF I s k
          have hEq : r = r₀ := hZF.1.eq_of_same_members r r₀ fun q => by
            constructor
            · intro hq
              obtain_dep ⟨i, x, hC⟩ := hrRestr.1 q hq
              obtain_dep ⟨hik, hix⟩ := (hrRestr.2 i x).mp ⟨q, hC, hq⟩
              obtain_dep ⟨q', hC', hqr₀⟩ := (hr₀.2 i x).mpr ⟨hik, hix⟩
              exact (I.unique hC hC') ▸ hqr₀
            · intro hq
              obtain_dep ⟨i, x, hC⟩ := hr₀.1 q hq
              obtain_dep ⟨hik, hix⟩ := (hr₀.2 i x).mp ⟨q, hC, hq⟩
              obtain_dep ⟨q', hC', hqr⟩ := (hrRestr.2 i x).mpr ⟨hik, hix⟩
              exact (I.unique hC hC') ▸ hqr
          rw [hEq]
          have hSub_k : M.MemberSubset r₀ s := fun q hq => by
            obtain_dep ⟨i, x, hC⟩ := hr₀.1 q hq
            obtain_dep ⟨q', hC', hqs⟩ := ((hr₀.2 i x).mp ⟨q, hC, hq⟩).2
            exact (I.unique hC hC') ▸ hqs
          let φK : BinarySchema 0 := { code := closedₛ .existsE (kpair_m (.bound 2) (.bound 1) .newest) }
          have hφK q i : φK.denote ⟨Fin.elim0, fun _ => r₀⟩ q i ↔ ∃ x, KPair_d M q i x := by
            simp only [schema_eval, φK, Formula.satisfies_exists_iff, kpair_sat_l M hZF.1,
              Definitional.Term.eval_newest, Term.eval_bound]
            rfl
          obtain_dep ⟨F_dom, hF_dom⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φK ⟨Fin.elim0, fun _ => r₀⟩
            (source := r₀) (target := k)
            (fun q hq => let ⟨i, x, hC⟩ := hr₀.1 q hq; ⟨i, (hφK q i).mpr ⟨x, hC⟩⟩)
            (fun q _ i₁ i₂ h1 h2 => by
              obtain ⟨x₁, hKP₁⟩ := (hφK q i₁).mp h1
              obtain ⟨x₂, hKP₂⟩ := (hφK q i₂).mp h2
              exact (kpair_injective_l M hKP₁ hKP₂).1)
            (fun q i hq h => by
              obtain_dep ⟨x, hKP⟩ := (hφK q i).mp h
              obtain_dep ⟨i', x', hC'⟩ := hr₀.1 q hq
              obtain_dep ⟨hiEq, _⟩ := kpair_injective_l M hKP hC'
              rw [hiEq]
              exact ((hr₀.2 i' x').mp ⟨q, hC', hq⟩).1)
          have hInj_rn : M.IsSetInjectionFromTo I F_dom r₀ k := ⟨hF_dom.1, fun q₁ q₂ i h1 h2 => by
            have hq₁ := hF_dom.1.input_mem_of_pairMember h1
            have hq₂ := hF_dom.1.input_mem_of_pairMember h2
            obtain ⟨x₁, hKP₁⟩ := (hφK q₁ i).mp ((hF_dom.2 q₁ i).mp h1).2
            obtain ⟨x₂, hKP₂⟩ := (hφK q₂ i).mp ((hF_dom.2 q₂ i).mp h2).2
            obtain_dep ⟨i₁, y₁, hC₁⟩ := hr₀.1 q₁ hq₁
            obtain_dep ⟨i₂, y₂, hC₂⟩ := hr₀.1 q₂ hq₂
            obtain ⟨hi₁, _⟩ := kpair_injective_l M hC₁ hKP₁
            obtain ⟨hi₂, _⟩ := kpair_injective_l M hC₂ hKP₂
            have hyEq := hs.1.2 i y₁ y₂
              ⟨q₁, hi₁ ▸ hC₁, hSub_k q₁ hq₁⟩ ⟨q₂, hi₂ ▸ hC₂, hSub_k q₂ hq₂⟩
            have hC₂' : KPair_d M q₂ i₁ y₁ := by
              rw [hyEq, hi₁, ← hi₂]
              exact hC₂
            exact kpair_unique_l M hZF.1 hC₁ hC₂'⟩
          obtain_dep ⟨f_nw, hf_nw⟩ := ZF.exists_inclusionInjection hZF I (hω.transitive hKP k hk)
          exact ZF.exists_compositionInjection hZF I hInj_rn hf_nw
        obtain_dep ⟨r', hr'H, hr'Spec⟩ := hIns r p (hS.subset r hrX) hpH hrCnt
        let ρL : Env L 3 := ((⟨fun _ => ⟨r, hS.subset r hrX⟩, fun _ => ⟨r, hS.subset r hrX⟩⟩ : Env L 1).push
          ⟨k, hS.subset k hkX⟩).push ⟨y, hS.subset y hyX⟩
        let ρQ : Env Q 3 := ((⟨fun _ => ⟨r, hrX⟩, fun _ => ⟨r, hrX⟩⟩ : Env Q 1).push ⟨k, hkX⟩).push ⟨y, hyX⟩
        let ψ : UnarySchema 3 := {
          code := closedₛ .forallE (.iff (.mem .newest (.bound 1)) (.disj (.mem .newest (.bound 4))
            (kpair_m .newest (.bound 3) (.bound 2)))) }
        have hψ (z : L.Domain) : ψ.denote ρL z ↔ ∀ v, M.mem v H →
            (M.mem v z.val ↔ M.mem v r ∨ KPair_d M v k y) := by
          simp only [schema_eval, ψ, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
            Formula.satisfies_disj_iff, Formula.satisfies_mem_iff,
            kpair_sat_l L (smem_ext_l I hM.1 hM.2 hH hZF.1),
            Definitional.Term.eval_newest, Term.eval_bound]
          constructor
          · intro h v hvH
            let v' : L.Domain := ⟨v, hvH⟩
            exact (smem_member_l I hM.1 hM.2 v' z).symm.trans ((h v').trans (or_congr
              (smem_member_l I hM.1 hM.2 v' ⟨r, hS.subset r hrX⟩)
              (smem_kpair_l I hM.1 hM.2 hH v' ⟨k, hS.subset k hkX⟩ ⟨y, hS.subset y hyX⟩)))
          · intro h v'
            exact (smem_member_l I hM.1 hM.2 v' z).trans ((h v'.val v'.property).trans (or_congr
              (smem_member_l I hM.1 hM.2 v' ⟨r, hS.subset r hrX⟩).symm
              (smem_kpair_l I hM.1 hM.2 hH v' ⟨k, hS.subset k hkX⟩ ⟨y, hS.subset y hyX⟩).symm))
        obtain_dep ⟨z, hz⟩ := selem_witness_l I hZF hω hS he ψ ρL ρQ (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
          ⟨⟨r', hr'H⟩, (hψ ⟨r', hr'H⟩).mpr fun v _ => (hr'Spec v).trans (or_congr_right
            ⟨fun e => e ▸ hpKP, fun h => kpair_unique_l M hZF.1 h hpKP⟩)⟩
        have hzSpec := (hψ ⟨z.val, hS.subset z.val z.property⟩).mp hz
        refine ⟨z.val, z.property, ⟨fun q hq => ?_, fun i x => ?_⟩⟩
        · rcases (hzSpec q (hH z.val (hS.subset z.val z.property) q hq)).mp hq with hqr | hqKP
          · exact hrRestr.1 q hqr
          · exact ⟨k, y, hqKP⟩
        · constructor
          · rintro ⟨q, hqKP, hqz⟩
            rcases (hzSpec q (hH z.val (hS.subset z.val z.property) q hqz)).mp hqz with hqr | hqKP'
            · obtain_dep ⟨hik, his⟩ := (hrRestr.2 i x).mp ⟨q, hqKP, hqr⟩
              exact ⟨(hmk i).mpr (Or.inl hik), his⟩
            · obtain ⟨rfl, rfl⟩ := I.injective hqKP hqKP'
              exact ⟨(hmk i).mpr (Or.inr (fun _ => Iff.rfl)), hky⟩
          · rintro ⟨him, hix⟩
            rcases (hmk i).mp him with hik | hiEq
            · obtain_dep ⟨q, hqKP, hqr⟩ := (hrRestr.2 i x).mpr ⟨hik, hix⟩
              exact ⟨q, hqKP, (hzSpec q (hH r (hS.subset r hrX) q hqr)).mpr (Or.inl hqr)⟩
            · have hiEq' : i = k := hZF.1.eq_of_same_members i k hiEq
              subst i
              have hxEq : x = y := hs.1.2 k x y hix hky
              subst x
              exact ⟨p, hpKP, (hzSpec p hpH).mpr (Or.inr hpKP)⟩
      · refine ⟨r, hrX, ⟨hrRestr.1, fun i x => ?_⟩⟩
        exact ⟨fun h => let ⟨hik, his⟩ := (hrRestr.2 i x).mp h; ⟨(hmk i).mpr (Or.inl hik), his⟩,
          fun ⟨him, hix⟩ => by
            rcases (hmk i).mp him with hik | hiEq
            · exact (hrRestr.2 i x).mpr ⟨hik, hix⟩
            · exact False.elim (hkn ((hZF.1.eq_of_same_members i k hiEq) ▸ hs.input_mem_of_pairMember hix))⟩
  obtain_dep ⟨r, hrX, hrRestr⟩ := hall n hn
  have hrEq : r = s := hZF.1.eq_of_same_members r s fun q => ⟨fun hqr => by
    obtain_dep ⟨i, x, hC⟩ := hrRestr.1 q hqr
    obtain_dep ⟨q', hC', hqs⟩ := ((hrRestr.2 i x).mp ⟨q, hC, hqr⟩).2
    exact (I.unique hC hC') ▸ hqs, fun hqs => by
    obtain_dep ⟨i, x, hC⟩ := hs.1.1 q hqs
    have hi := hs.input_mem_of_pairMember ⟨q, hC, hqs⟩
    obtain_dep ⟨q', hC', hqr⟩ := (hrRestr.2 i x).mpr ⟨hi, ⟨q, hC, hqs⟩⟩
    exact (I.unique hC' hC) ▸ hqr⟩
  exact hrEq ▸ hrX

/-- 初等子模型含小传递载体参数时，其与该载体的交仍在其中构成全内部初等子模型。 -/
theorem selem_restrict_l (hZF : M.Models ZF) {ω c₁ H₁ R₁ c₂ H₂ R₂ d₁ N S₁ N₂}
    (hω : M.IsOmega ω)
    (hM₁ : Smem_d (kp_pair_l (ZF.modelsKP hZF)) c₁ H₁ R₁) (hH₁ : M.TransitiveSet H₁)
    (hM₂ : Smem_d (kp_pair_l (ZF.modelsKP hZF)) c₂ H₂ R₂)
    (hH₂_mem : M.mem H₂ H₁) (hH₂_sub : M.MemberSubset H₂ H₁)
    (hSub₁ : Ssub_d (kp_pair_l (ZF.modelsKP hZF)) c₁ d₁ H₁ R₁ N S₁)
    (he₁ : Selem_d (kp_pair_l (ZF.modelsKP hZF)) ω c₁ d₁)
    (hH₂_N : M.mem H₂ N) (hN₂ : ∀ x, M.mem x N₂ ↔ M.mem x N ∧ M.mem x H₂)
    (hN₂_ne : ∃ x, M.mem x N₂) :
    ∃ d₂ S₂, Ssub_d (kp_pair_l (ZF.modelsKP hZF)) c₂ d₂ H₂ R₂ N₂ S₂ ∧
      Selem_d (kp_pair_l (ZF.modelsKP hZF)) ω c₂ d₂ := by
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  obtain_dep ⟨d₂, S₂, hSub₂⟩ := smdl_substructure_l I hZF hM₂.1 (fun x hx => ((hN₂ x).mp hx).2) hN₂_ne
  obtain_dep ⟨C, hC⟩ := scode_exists_l I hZF hω
  obtain ⟨E₁, hE₁⟩ := ZF.exists_functionSpace hZF I ω H₁
  obtain ⟨E₂, hE₂⟩ := ZF.exists_functionSpace hZF I ω H₂
  obtain ⟨D₁, hD₁⟩ := ZF.exists_functionSpace hZF I ω N
  obtain ⟨D₂, hD₂⟩ := ZF.exists_functionSpace hZF I ω N₂
  let _ := hH₁
  refine ⟨d₂, S₂, hSub₂, (selem_decode_l I hZF.1 hSub₂ hC).mpr fun a f ha hf => ?_⟩
  obtain_dep ⟨n, F, r, code, hF, hr⟩ := (hC a).mp ha
  obtain_dep ⟨b, m, G, T, hb, bound, state⟩ := sr_compile_l I hZF hω hF
  obtain_dep ⟨u, _, hru⟩ := state.map.2.2 r hr
  obtain_dep ⟨a', ha'⟩ := I.total G u
  have ha'C : M.mem a' C := (hC a').mpr ⟨m, G, u, ha', state.program, state.map.output_mem_of_pairMember hru⟩
  have hfN : M.IsSetFunctionFromTo I f ω N := hf.mono_target_l I fun x hx => ((hN₂ x).mp hx).1
  obtain_dep ⟨g, hgUp, hgFn⟩ := senv_update_exists_l I hZF hfN hb hH₂_N
  have hAgree : Senv_agree_d I b f g := by
    intro i v hi
    have hne : i ≠ b := fun h => KP.mem_irrefl_d hKP b (h ▸ hi)
    exact ((hgUp.2 i v).trans ((or_iff_right fun h => hne h.1).trans ⟨And.right, fun h => ⟨hne, h⟩⟩)).symm
  have hgb : M.PairMember I b H₂ g := (hgUp.2 b H₂).mpr (Or.inl ⟨rfl, rfl⟩)
  have ctxH : Sr_context_d I ω H₂ R₂ H₁ R₁ H₂ E₂ E₁ := sr_context_l I hM₂ hM₁ hH₂_sub hH₂_mem hE₂ hE₁
  have ctxN : Sr_context_d I ω N₂ S₂ N S₁ H₂ D₂ D₁ := by
    refine ⟨fun x hx => ((hN₂ x).mp hx).1, fun x y hx₂ hy₂ => ?_, fun x hxN => ?_, hD₂, hD₁⟩
    · have hxH := ((hN₂ x).mp hx₂).2
      have hyH := ((hN₂ y).mp hy₂).2
      have hxN := ((hN₂ x).mp hx₂).1
      have hyN := ((hN₂ y).mp hy₂).1
      exact (hSub₂.relation x y).trans ⟨fun h =>
        (hSub₁.relation x y).mpr ⟨hxN, hyN, (hM₁.2 x y).mpr ⟨hSub₁.subset x hxN, hSub₁.subset y hyN, ((hM₂.2 x y).mp h.2.2).2.2⟩⟩,
        fun h => ⟨hx₂, hy₂, (hM₂.2 x y).mpr ⟨hxH, hyH, ((hM₁.2 x y).mp ((hSub₁.relation x y).mp h).2.2).2.2⟩⟩⟩
    · exact (hSub₁.relation x H₂).trans ⟨fun ⟨_, _, h⟩ =>
        (hN₂ x).mpr ⟨hxN, ((hM₁.2 x H₂).mp h).2.2⟩,
        fun hx₂ => ⟨hxN, hH₂_N, (hM₁.2 x H₂).mpr ⟨hSub₁.subset x hxN, hH₂_mem, ((hN₂ x).mp hx₂).2⟩⟩⟩
  have hRowH := state.correct_l I hZF hF bound ctxH hr hru (f := f) (g := g)
    ((hE₂ f).mpr (hf.mono_target_l I (fun x hx => ((hN₂ x).mp hx).2)))
    ((hE₁ g).mpr (hgFn.mono_target_l I hSub₁.subset)) hgb hAgree
  have hRowN := state.correct_l I hZF hF bound ctxN hr hru (f := f) (g := g)
    ((hD₂ f).mpr hf) ((hD₁ g).mpr hgFn) hgb hAgree
  have hSatF₂ := satisfies_decode_l I hZF.1 hSub₂.source ⟨code, hF, hr⟩ hE₂ (f := f)
  have hSatG₁ := satisfies_decode_l I hZF.1 hSub₁.source ⟨ha', state.program, state.map.output_mem_of_pairMember hru⟩ hE₁ (f := g)
  have hSatG₁' := satisfies_decode_l I hZF.1 hSub₁.target ⟨ha', state.program, state.map.output_mem_of_pairMember hru⟩ hD₁ (f := g)
  have hSatF₂' := satisfies_decode_l I hZF.1 hSub₂.target ⟨code, hF, hr⟩ hD₂ (f := f)
  have hElem := (selem_decode_l I hZF.1 hSub₁ hC).mp he₁ a' g ha'C hgFn
  exact hSatF₂.trans (hRowH.trans (hSatG₁.symm.trans (hElem.trans (hSatG₁'.trans (hRowN.symm.trans hSatF₂'.symm)))))

/-- 在核心 `W = V_{κ+ω}` 中的 `Y₀ ≺ W`，凡落入 `Y₀ ∩ κ` 的序数均整段包含于 `Y₀`。 -/
theorem selem_core_ordinal_subset_l (hZF : M.Models ZF) {ω κ ℓ cW W RW d₀ Y₀ S₀ α}
    (hω : M.IsOmega ω) (hκ : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP hZF)) κ ω)
    (hAdd : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP hZF)) ℓ κ ω)
    (hW : V_d (kp_pair_l (ZF.modelsKP hZF)) ℓ W)
    (hM : Smem_d (kp_pair_l (ZF.modelsKP hZF)) cW W RW)
    (hS : Ssub_d (kp_pair_l (ZF.modelsKP hZF)) cW d₀ W RW Y₀ S₀)
    (he : Selem_d (kp_pair_l (ZF.modelsKP hZF)) ω cW d₀)
    (hωY : M.mem ω Y₀) (hαY : M.mem α Y₀) (hακ : M.mem α κ) : M.MemberSubset α Y₀ := by
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  have hκOrd := (hκ.isCardinal hZF I).1
  have hWtr := v_transitive_l I hW
  have hωκ : M.mem ω κ := (hκ.2 ω (hω.isOrdinal hKP)).mpr (ZF.exists_identityBijection hZF I ω |>.imp fun _ h => h.1)
  obtain_dep ⟨F, hF⟩ := (hκ.2 α (hκOrd.mem hακ)).mp hακ
  have hFW : M.mem F W := sp_core_rel_mem_l hZF hω hκOrd hAdd hW fun p hp => by
    obtain_dep ⟨ξ, n, hC⟩ := hF.1.1.1 p hp
    exact ⟨ξ, n, hκOrd.transitive α hακ ξ (hF.1.input_mem_of_pairMember ⟨p, hC, hp⟩),
      hκOrd.transitive ω hωκ n (hF.1.output_mem_of_pairMember ⟨p, hC, hp⟩), hC⟩
  let L := smdl_structure_l I (R := RW) hM.1.2.1
  let Q := smdl_structure_l I (R := S₀) hS.target.2.1
  have hEL := smem_ext_l I hM.1 hM.2 hWtr hZF.1
  have hPL : ∀ a b : L.Domain, ∃ p, Pair_d L p a b := by
    intro a b
    obtain_dep ⟨p, hp⟩ := KP.exists_pair hKP a.val b.val
    have hLim := (ZF.ordinalAddition_isNormalOrdinalFunction hZF I hκOrd).limit_value (hω.isLimitOrdinal hKP) hAdd
    obtain_dep ⟨σ₁, V₁, hσ₁, hV₁, ha₁⟩ := (ZF.v_limit_mem_l I hZF hW hLim.2.2 a.val).mp a.property
    obtain_dep ⟨σ₂, V₂, hσ₂, hV₂, hb₂⟩ := (ZF.v_limit_mem_l I hZF hW hLim.2.2 b.val).mp b.property
    rcases (hLim.1.mem hσ₁).trichotomy hZF.1 (hLim.1.mem hσ₂)
        (KP.difference_exists_d hKP) (KP.intersection_exists_d hKP σ₁ σ₂) with hEq | h12 | h21
    · have hσEq := hZF.1.eq_of_same_members σ₁ σ₂ hEq
      subst σ₂
      obtain_dep ⟨σ₃, hσ₃, h13⟩ := hLim.2.2 σ₁ hσ₁
      obtain ⟨V₃, hV₃⟩ := ZF.v_exists_l I hZF (hLim.1.mem hσ₃)
      have hb₁ : M.mem b.val V₁ := (ZF.v_unique_l I hZF hV₁ hV₂) ▸ hb₂
      have hpW := ZF.v_mono_l I hZF hV₃ hW (hLim.1.transitive.memberSubset hσ₃) p
        ((ZF.v_unfold_l I hZF hV₃ p).mpr ⟨σ₁, V₁, h13, hV₁, fun z hz => ((hp z).mp hz).elim (fun e => e ▸ ha₁) (fun e => e ▸ hb₁)⟩)
      exact ⟨⟨p, hpW⟩, (smem_pair_l I hM.1 hM.2 hWtr ⟨p, hpW⟩ a b).mpr hp⟩
    · obtain_dep ⟨σ₃, hσ₃, h23⟩ := hLim.2.2 σ₂ hσ₂
      obtain ⟨V₃, hV₃⟩ := ZF.v_exists_l I hZF (hLim.1.mem hσ₃)
      have ha₂ := ZF.v_mono_l I hZF hV₁ hV₂ ((hLim.1.mem hσ₂).transitive.memberSubset h12) a.val ha₁
      have hpW := ZF.v_mono_l I hZF hV₃ hW (hLim.1.transitive.memberSubset hσ₃) p
        ((ZF.v_unfold_l I hZF hV₃ p).mpr ⟨σ₂, V₂, h23, hV₂, fun z hz => ((hp z).mp hz).elim (fun e => e ▸ ha₂) (fun e => e ▸ hb₂)⟩)
      exact ⟨⟨p, hpW⟩, (smem_pair_l I hM.1 hM.2 hWtr ⟨p, hpW⟩ a b).mpr hp⟩
    · obtain_dep ⟨σ₃, hσ₃, h13⟩ := hLim.2.2 σ₁ hσ₁
      obtain ⟨V₃, hV₃⟩ := ZF.v_exists_l I hZF (hLim.1.mem hσ₃)
      have hb₁ := ZF.v_mono_l I hZF hV₂ hV₁ ((hLim.1.mem hσ₁).transitive.memberSubset h21) b.val hb₂
      have hpW := ZF.v_mono_l I hZF hV₃ hW (hLim.1.transitive.memberSubset hσ₃) p
        ((ZF.v_unfold_l I hZF hV₃ p).mpr ⟨σ₁, V₁, h13, hV₁, fun z hz => ((hp z).mp hz).elim (fun e => e ▸ ha₁) (fun e => e ▸ hb₁)⟩)
      exact ⟨⟨p, hpW⟩, (smem_pair_l I hM.1 hM.2 hWtr ⟨p, hpW⟩ a b).mpr hp⟩
  let JL := kpair_interpretation_l L hEL hPL
  let ρL : Env L 2 := (⟨fun _ => ⟨ω, hS.subset ω hωY⟩, fun _ => ⟨ω, hS.subset ω hωY⟩⟩ : Env L 1).push ⟨α, hS.subset α hαY⟩
  let ρQ : Env Q 2 := (⟨fun _ => ⟨ω, hωY⟩, fun _ => ⟨ω, hωY⟩⟩ : Env Q 1).push ⟨α, hαY⟩
  let φ : UnarySchema 2 := { code := closedₛ Formula.isInjectionFromTo kpair_convention_l .newest (.bound 1) (.bound 2) }
  have hφ (f : L.Domain) : φ.denote ρL f ↔ M.IsSetInjectionFromTo I f.val α ω := by
    apply (UnarySchema.read_open _ _ ρL f).trans
    exact (Formula.satisfies_isInjectionFromTo_iff JL hEL _ _ _ _).trans
      (smem_injection_l I hM.1 hM.2 hWtr hZF.1 (KP.exists_pair hKP) hPL f _ _)
  obtain_dep ⟨f, hf⟩ := selem_witness_l I hZF hω hS he φ ρL ρQ (Fin.cases rfl (fun _ => rfl))
    ⟨⟨F, hFW⟩, (hφ ⟨F, hFW⟩).mpr hF⟩
  have hfInj := (hφ ⟨f.val, hS.subset f.val f.property⟩).mp hf
  have hωSub := selem_omega_subset_l I hM.2 hWtr hZF hω hS he hωY
  intro ξ hξ
  obtain_dep ⟨n, hn, hξn⟩ := hfInj.1.2.2 ξ hξ
  obtain_dep ⟨ξ', hξ'Y, hξ'n⟩ := selem_entry_witness_l I hM.2 hWtr hZF hω hS he f.property (hωSub n hn) ⟨ξ, hξn⟩
  exact hfInj.2 ξ' ξ n hξ'n hξn ▸ hξ'Y

/-- `sp_club_trace_mem_l` 直接封装 `selem_club_mem_l`。 -/
theorem sp_club_trace_mem_l (hZFC : M.Models ZFC) {ω χ H c T d N S C X K} (hω : M.IsOmega ω)
    (hχ : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) χ)
    (hωχ : M.mem ω χ)
    (hH : H_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) χ H)
    (hM : Smem_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) c H T)
    (hS : Ssub_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) c d H T N S)
    (he : Selem_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω c d)
    (hωN : M.mem ω N) (hCN : M.mem C N)
    (hN : M.CardinalLessOrEqual (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) N ω)
    (hC : Cc_club_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω X C)
    (hK : ∀ x, M.mem x K ↔ M.mem x N ∧ M.mem x X) : M.mem K C :=
  selem_club_mem_l hZFC hω hχ hωχ hH hM hS he hωN hCN hN hC hK

end ElementaryHelpers

section HChiLifting

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 从函数序列 `F_seq : n → H` 与核心元素列 `w : n → W` 组装合成参数 `s : n → H`。 -/
set_predicate Sp_curry_arg_d / sp_curry_arg_m[𝒞] (n F_seq w s) in M using I :=
  ⟪∀ j ∈ n,  ∃ a g x, Formula.satisfies_orderedPairMem_iff(j, a, w) ∧ Formula.satisfies_orderedPairMem_iff(j, g, F_seq) ∧ Formula.satisfies_orderedPairMem_iff(a, x, g) ∧ Formula.satisfies_orderedPairMem_iff(j, x, s)⟫

end

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 合法 currying 求值条件：`w : n → W` 且每个 `F_seq(j)` 皆是从 `W` 到 `H` 的集合函数。 -/
set_predicate Sp_curry_good_d / sp_curry_good_m[𝒞] (W H n F_seq w) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(w, n, W) ∧ ∀ j ∈ n,  ∃ g, Formula.satisfies_orderedPairMem_iff(j, g, F_seq) ∧ Formula.satisfies_isFunctionFromTo_iff(g, W, H)⟫

end

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 单步 currying 函数的值规范：`G = K_next(t, F_seq)` 在 `w ∈ W` 处等于 `K_prev(t, j ↦ F_seq(j)(w(j)))` 或基点 `u`。 -/
set_predicate Sp_curry_val_d / sp_curry_val_m[𝒞] (ω W H u K_prev p w v) in M using I :=
  ⟪∃ t F_seq n, OrderedPairConvention.Interpretation.satisfies_code_iff(p, t, F_seq) ∧ n ∈ ω ∧
    Formula.satisfies_isFunctionFromTo_iff(F_seq, n, H) ∧
    ((Sp_curry_good_d(W, H, n, F_seq, w) ∧
      (∃ s q, Formula.satisfies_isFunctionFromTo_iff(s, n, H) ∧ Sp_curry_arg_d(n, F_seq, w, s) ∧
        OrderedPairConvention.Interpretation.satisfies_code_iff(q, t, s) ∧ Formula.satisfies_orderedPairMem_iff(q, v, K_prev))) ∨
      (¬ Sp_curry_good_d(W, H, n, F_seq, w) ∧ Formula.satisfies_extensionalEq_iff_eq(v, u)))⟫

end

@[simp] theorem sp_curry_val_closed_l {d} (𝒞 : OrderedPairConvention) (ω W H u K_prev p w v : Term d)
    (h1 : ω.freeSupport = []) (h2 : W.freeSupport = []) (h3 : H.freeSupport = [])
    (h4 : u.freeSupport = []) (h5 : K_prev.freeSupport = []) (h6 : p.freeSupport = [])
    (h7 : w.freeSupport = []) (h8 : v.freeSupport = []) :
    (sp_curry_val_m 𝒞 ω W H u K_prev p w v).FreeClosed := by
  simp -implicitDefEqProofs [sp_curry_val_m, sp_curry_good_m, sp_curry_arg_m,
    Definitional.Formula.FreeClosed, h1, h2, h3, h4, h5, h6, h7, h8]

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 从 `K_prev : D₀ → H` 递推至下一 currying 层 `K_next : D₀ → H`。 -/
set_predicate Sp_curry_step_d / sp_curry_step_m[𝒞] (ω W H u D₀ K_prev K_next) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(K_next, D₀, H) ∧ ∀ p G, Formula.satisfies_orderedPairMem_iff(p, G, K_next) → Formula.satisfies_isFunctionFromTo_iff(G, W, H) ∧ ∀ w v, Formula.satisfies_orderedPairMem_iff(w, v, G) ↔ w ∈ W ∧
    Sp_curry_val_d(ω, W, H, u, K_prev, p, w, v)⟫

end

@[simp] theorem sp_curry_step_closed_l {d} (𝒞 : OrderedPairConvention)
    (ω W H u D₀ K_prev K_next : Term d)
    (h1 : ω.freeSupport = []) (h2 : W.freeSupport = []) (h3 : H.freeSupport = [])
    (h4 : u.freeSupport = []) (h5 : D₀.freeSupport = []) (h6 : K_prev.freeSupport = [])
    (h7 : K_next.freeSupport = []) :
    (sp_curry_step_m 𝒞 ω W H u D₀ K_prev K_next).FreeClosed := by
  simp -implicitDefEqProofs [sp_curry_step_m,
    Definitional.Formula.FreeClosed, h1, h2, h3, h4, h5, h6, h7]

private theorem sp_fseq_domain_unique_l (hE : Extensional M) {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation M) {s n₁ n₂ A₁ A₂ : M.Domain}
    (h₁ : M.IsSetFunctionFromTo I s n₁ A₁) (h₂ : M.IsSetFunctionFromTo I s n₂ A₂) : n₁ = n₂ := by
  refine hE.eq_of_same_members n₁ n₂ fun j => ⟨fun hj => ?_, fun hj => ?_⟩
  · obtain_dep ⟨x, _, hjx⟩ := h₁.2.2 j hj
    exact h₂.input_mem_of_pairMember hjx
  · obtain_dep ⟨x, _, hjx⟩ := h₂.2.2 j hj
    exact h₁.input_mem_of_pairMember hjx

private theorem sp_fseq_ext_eq_l (hE : Extensional M) {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation M) {s₁ s₂ n A₁ A₂ : M.Domain}
    (h₁ : M.IsSetFunctionFromTo I s₁ n A₁) (h₂ : M.IsSetFunctionFromTo I s₂ n A₂)
    (hAgree : ∀ j, M.mem j n → ∀ x, M.PairMember I j x s₁ → M.PairMember I j x s₂) :
    s₁ = s₂ := by
  refine hE.eq_of_same_members s₁ s₂ fun p => ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain_dep ⟨j, x, hC⟩ := h₁.1.1 p hp
    have hj := h₁.input_mem_of_pairMember ⟨p, hC, hp⟩
    obtain_dep ⟨q, hqC, hqs₂⟩ := hAgree j hj x ⟨p, hC, hp⟩
    exact (I.unique hC hqC) ▸ hqs₂
  · obtain_dep ⟨j, x, hC⟩ := h₂.1.1 p hp
    have hj := h₂.input_mem_of_pairMember ⟨p, hC, hp⟩
    obtain_dep ⟨y, _, hjy⟩ := h₁.2.2 j hj
    have hyx : y = x := h₂.1.2 j y x (hAgree j hj y hjy) ⟨p, hC, hp⟩
    subst y
    obtain_dep ⟨q, hqC, hqs₁⟩ := hjy
    exact (I.unique hC hqC) ▸ hqs₁

private theorem sp_curry_val_total_l (hZFC : M.Models ZFC) {ω W H u S_H T₀ D₀ K_prev p w : M.Domain}
    (_hω : M.IsOmega ω)
    (hS : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω H S_H)
    (hD : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) D₀ T₀ S_H)
    (hu : M.mem u H)
    (hK : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) K_prev D₀ H)
    (hp : M.mem p D₀) :
    ∃ v, M.mem v H ∧
      Sp_curry_val_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω W H u K_prev p w v := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  obtain_dep ⟨t, ht, F_seq, hFS, hpCode⟩ := (hD p).mp hp
  obtain_dep ⟨n, hn, hFFn⟩ := (hS F_seq).mp hFS
  by_cases hG : Sp_curry_good_d I W H n F_seq w
  · let φs : BinarySchema 2 := {
      code := closedₛ .existsE (.existsE (.conj
        (Formula.orderedPairMem kpair_convention_l (.bound 3) (.bound 1) (.bound 4))
        (.conj (Formula.orderedPairMem kpair_convention_l (.bound 3) .newest (.bound 5))
          (Formula.orderedPairMem kpair_convention_l (.bound 1) (.bound 2) .newest)))) }
    let ρs : Env M 2 := ⟨Fin.cases w (fun _ => F_seq), fun _ => w⟩
    have hφs j x : φs.denote ρs j x ↔
        ∃ a g, M.PairMember I j a w ∧ M.PairMember I j g F_seq ∧ M.PairMember I a x g := by
      simp only [schema_eval, φs, ρs, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_orderedPairMem_iff I, Definitional.Term.eval_newest, Term.eval_bound]
      rfl
    obtain_dep ⟨s, hsFn, hsSpec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φs ρs
      (source := n) (target := H)
      (fun j hj => by
        obtain_dep ⟨a, _, hja⟩ := hG.1.2.2 j hj
        obtain_dep ⟨g, hqg, hgFn⟩ := hG.2 j hj
        obtain_dep ⟨x, hxH, hax⟩ := hgFn.2.2 a (hG.1.output_mem_of_pairMember hja)
        exact ⟨x, (hφs j x).mpr ⟨a, g, hja, hqg, hax⟩⟩)
      (fun j _ x₁ x₂ h1 h2 => by
        obtain_dep ⟨a₁, g₁, hja₁, hqg₁, hax₁⟩ := (hφs j x₁).mp h1
        obtain_dep ⟨a₂, g₂, hja₂, hqg₂, hax₂⟩ := (hφs j x₂).mp h2
        have haEq := hG.1.1.2 j a₁ a₂ hja₁ hja₂
        have hgEq := hFFn.1.2 j g₁ g₂ hqg₁ hqg₂
        obtain_dep ⟨g', hqg', hg'Fn⟩ := hG.2 j (hG.1.input_mem_of_pairMember hja₁)
        have hg₁g' := hFFn.1.2 j g₁ g' hqg₁ hqg'
        rw [← haEq, ← hgEq] at hax₂
        rw [hg₁g'] at hax₁ hax₂
        exact hg'Fn.1.2 a₁ x₁ x₂ hax₁ hax₂)
      (fun j x _ h => by
        obtain_dep ⟨a, g, hja, hqg, hax⟩ := (hφs j x).mp h
        obtain_dep ⟨g', hqg', hg'Fn⟩ := hG.2 j (hG.1.input_mem_of_pairMember hja)
        have hgg' := hFFn.1.2 j g g' hqg hqg'
        rw [hgg'] at hax
        exact hg'Fn.output_mem_of_pairMember hax)
    have hArg : Sp_curry_arg_d I n F_seq w s := fun j hj => by
      obtain_dep ⟨x, _, hjx⟩ := hsFn.2.2 j hj
      obtain_dep ⟨a, g, hja, hqg, hax⟩ := (hφs j x).mp ((hsSpec j x).mp hjx).2
      exact_pack ⟨a, g, x, hja, hqg, hax, hjx⟩
    have hsS : M.mem s S_H := (hS s).mpr ⟨n, hn, hsFn⟩
    obtain_dep ⟨q, hqCode⟩ := I.total t s
    have hqD : M.mem q D₀ := (hD q).mpr ⟨t, ht, s, hsS, hqCode⟩
    obtain_dep ⟨v, hvH, hqv⟩ := hK.2.2 q hqD
    exact_pack ⟨v, hvH, t, F_seq, n, hpCode, hn, hFFn, Or.inl ⟨hG, s, q, hsFn, hArg, hqCode, hqv⟩⟩
  · exact_pack ⟨u, hu, t, F_seq, n, hpCode, hn, hFFn, Or.inr ⟨hG, rfl⟩⟩

private theorem sp_curry_val_unique_l (hE : Extensional M) {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation M) {ω W H u D₀ K_prev p w v₁ v₂ : M.Domain}
    (hK : M.IsSetFunctionFromTo I K_prev D₀ H)
    (h₁ : Sp_curry_val_d I ω W H u K_prev p w v₁)
    (h₂ : Sp_curry_val_d I ω W H u K_prev p w v₂) : v₁ = v₂ := by
  obtain_dep ⟨t₁, F₁, n₁, hp₁, _, hF₁, b₁⟩ := h₁
  obtain_dep ⟨t₂, F₂, n₂, hp₂, _, hF₂, b₂⟩ := h₂
  obtain_dep ⟨htEq, hFEq⟩ := I.injective hp₁ hp₂
  subst t₂; subst F₂
  have hnEq := sp_fseq_domain_unique_l hE I hF₁ hF₂
  subst n₂
  rcases b₁ with ⟨hG₁, s₁, q₁, hs₁, ha₁, hq₁, hk₁⟩ | ⟨hnG₁, hv₁⟩ <;>
    rcases b₂ with ⟨hG₂, s₂, q₂, hs₂, ha₂, hq₂, hk₂⟩ | ⟨hnG₂, hv₂⟩
  · have hsEq : s₁ = s₂ := sp_fseq_ext_eq_l hE I hs₁ hs₂ fun j hj x hxs₁ => by
      obtain_dep ⟨a₁, g₁, x₁, hja₁, hqg₁, hax₁, hjx₁⟩ := ha₁ j hj
      obtain_dep ⟨a₂, g₂, x₂, hja₂, hqg₂, hax₂, hjx₂⟩ := ha₂ j hj
      obtain_dep ⟨g', hqg', hg'Fn⟩ := hG₁.2 j hj
      have haEq := hG₁.1.1.2 j a₁ a₂ hja₁ hja₂
      have hg₁' := hF₁.1.2 j g₁ g' hqg₁ hqg'
      have hg₂' := hF₁.1.2 j g₂ g' hqg₂ hqg'
      rw [← haEq, hg₂'] at hax₂
      rw [hg₁'] at hax₁
      have hxEq := hg'Fn.1.2 a₁ x₁ x₂ hax₁ hax₂
      have hx₁ : x₁ = x := hs₁.1.2 j x₁ x hjx₁ hxs₁
      rw [← hx₁, hxEq]
      exact hjx₂
    subst s₂
    have hqEq := I.unique hq₁ hq₂
    subst q₂
    exact hK.1.2 q₁ v₁ v₂ hk₁ hk₂
  · exact (hnG₂ hG₁).elim
  · exact (hnG₁ hG₂).elim
  · exact hv₁.trans hv₂.symm

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate sp_curry_graph_native_d / sp_curry_graph_m[𝒞] (ω W H u K_prev p G) in M using I satisfies sp_curry_graph_native_sat_l :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(G, W, H) ∧ ∀ x7 x8, Formula.satisfies_orderedPairMem_iff(x7, x8, G) ↔ x7 ∈ W ∧ Sp_curry_val_d(ω, W, H, u, K_prev, p, x7, x8)⟫

end

@[simp] theorem sp_curry_graph_closed_l {d} (𝒞 : OrderedPairConvention)
    (ω W H u K_prev p G : Term d)
    (h1 : ω.freeSupport = []) (h2 : W.freeSupport = []) (h3 : H.freeSupport = [])
    (h4 : u.freeSupport = []) (h5 : K_prev.freeSupport = []) (h6 : p.freeSupport = [])
    (h7 : G.freeSupport = []) :
    (sp_curry_graph_m 𝒞 ω W H u K_prev p G).FreeClosed := by
  simp -implicitDefEqProofs [sp_curry_graph_m,
    Definitional.Formula.FreeClosed, h1, h2, h3, h4, h5, h6, h7]

theorem sp_curry_graph_sat_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (hE : Extensional M)
    {d} (ρ : Env M d) (ω W H u K_prev p G : Term d) :
    Formula.satisfies ρ (sp_curry_graph_m 𝒞 ω W H u K_prev p G) ↔
      M.IsSetFunctionFromTo I (G.eval ρ) (W.eval ρ) (H.eval ρ) ∧
        ∀ w v, M.PairMember I w v (G.eval ρ) ↔ M.mem w (W.eval ρ) ∧
          Sp_curry_val_d I (ω.eval ρ) (W.eval ρ) (H.eval ρ) (u.eval ρ) (K_prev.eval ρ)
            (p.eval ρ) w v := by
  simp only [sp_curry_graph_m, Formula.satisfies_conj_iff, Formula.satisfies_isFunctionFromTo_iff I hE,
    Formula.satisfies_forall_iff, Formula.satisfies_iff_iff, Formula.satisfies_orderedPairMem_iff I,
    Formula.satisfies_mem_iff, sp_curry_val_sat_l I hE, Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest]

private theorem sp_curry_step_exists_l (hZFC : M.Models ZFC) {ω χ H u S_H T₀ D₀ W K_prev : M.Domain}
    (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ)
    (hωχ : M.mem ω χ) (hH : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ H)
    (hS : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω H S_H)
    (hD : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) D₀ T₀ S_H)
    (hu : M.mem u H) (hWH : M.mem W H)
    (hK : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) K_prev D₀ H) :
    ∃ K_next, Sp_curry_step_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω W H u D₀ K_prev K_next := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  let ρK : Env M 6 := (((((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push W).push H).push u).push D₀).push K_prev
  let φK : BinarySchema 6 := {
    code := closedₛ[by simp -implicitDefEqProofs] sp_curry_graph_m kpair_convention_l
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 2) (.bound 1) .newest }
  have hφK p G : φK.denote ρK p G ↔
      M.IsSetFunctionFromTo I G W H ∧
        ∀ w v, M.PairMember I w v G ↔ M.mem w W ∧ Sp_curry_val_d I ω W H u K_prev p w v := by
    simp only [schema_eval, φK, sp_curry_graph_sat_l I hZF.1, ρK,
      Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  obtain_dep ⟨K_next, hKFn, hKSpec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φK ρK
    (source := D₀) (target := H)
    (fun p hpD => by
      let ρG : Env M 6 := (((((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push W).push H).push u).push K_prev).push p
      let φG : BinarySchema 6 := {
        code := closedₛ[by simp -implicitDefEqProofs] sp_curry_val_m kpair_convention_l
          (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
      have hφG w v : φG.denote ρG w v ↔ Sp_curry_val_d I ω W H u K_prev p w v := by
        simp only [schema_eval, φG, sp_curry_val_sat_l I hZF.1, ρG,
          Definitional.Term.eval_newest, Term.eval_bound]
        rfl
      obtain_dep ⟨G, hGFn, hGSpec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φG ρG
        (source := W) (target := H)
        (fun w _ => (sp_curry_val_total_l hZFC hω hS hD hu hK hpD).imp fun v hv => (hφG w v).mpr hv.2)
        (fun w _ v₁ v₂ h1 h2 => sp_curry_val_unique_l hZF.1 I hK ((hφG w v₁).mp h1) ((hφG w v₂).mp h2))
        (fun w v _ h => by
          obtain_dep ⟨v', hv'H, hv'Spec⟩ := sp_curry_val_total_l hZFC hω hS hD hu hK hpD (w := w)
          exact (sp_curry_val_unique_l hZF.1 I hK ((hφG w v).mp h) hv'Spec) ▸ hv'H)
      exact ⟨G, (hφK p G).mpr ⟨hGFn, fun w v => (hGSpec w v).trans (and_congr_right fun _ => hφG w v)⟩⟩)
    (fun p _ G₁ G₂ h1 h2 => by
      obtain ⟨hG₁, hS₁⟩ := (hφK p G₁).mp h1
      obtain ⟨hG₂, hS₂⟩ := (hφK p G₂).mp h2
      exact sp_fseq_ext_eq_l hZF.1 I hG₁ hG₂ fun w hw v hwv =>
        (hS₂ w v).mpr ((hS₁ w v).mp hwv))
    (fun p G hpD h => by
      obtain_dep ⟨hGFn, _⟩ := (hφK p G).mp h
      exact ZFC.h_function_l hZFC hω hχ hωχ hH hWH hGFn)
  exact ⟨K_next, hKFn, fun p G hpG => (hφK p G).mp ((hKSpec p G).mp hpG).2⟩

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Sp_inf_val_d / sp_inf_val_m[𝒞] (T₀ S_H e₀ n₁ n₂ n₃ n₄ ω κ W Vseq K_chain p z) in M using I :=
  ⟪∃ m t k r l s, t ∈ T₀ ∧ s ∈ S_H ∧ OrderedPairConvention.Interpretation.satisfies_code_iff(r, t, k) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(l, m, r) ∧ OrderedPairConvention.Interpretation.satisfies_code_iff(p, l, s) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(k, e₀) ∧ ∃ Km q, Formula.satisfies_orderedPairMem_iff(m, Km, K_chain) ∧
      OrderedPairConvention.Interpretation.satisfies_code_iff(q, t, s) ∧ Formula.satisfies_orderedPairMem_iff(q, z, Km)) ∨
     (Formula.satisfies_extensionalEq_iff_eq(k, n₁) ∧ Formula.satisfies_extensionalEq_iff_eq(z, e₀)) ∨
     (Formula.satisfies_extensionalEq_iff_eq(k, n₂) ∧ Formula.satisfies_extensionalEq_iff_eq(z, ω)) ∨
     (Formula.satisfies_extensionalEq_iff_eq(k, n₃) ∧ Formula.satisfies_extensionalEq_iff_eq(z, κ)) ∨
     (Formula.satisfies_extensionalEq_iff_eq(k, n₄) ∧ Formula.satisfies_extensionalEq_iff_eq(z, W)) ∨
     ((¬ Formula.satisfies_extensionalEq_iff_eq(k, e₀)) ∧ (¬ Formula.satisfies_extensionalEq_iff_eq(k, n₁)) ∧
      (¬ Formula.satisfies_extensionalEq_iff_eq(k, n₂)) ∧ (¬ Formula.satisfies_extensionalEq_iff_eq(k, n₃)) ∧
      (¬ Formula.satisfies_extensionalEq_iff_eq(k, n₄)) ∧ Formula.satisfies_extensionalEq_iff_eq(z, Vseq)))⟫

end

@[simp] theorem sp_inf_val_closed_l {d} (𝒞 : OrderedPairConvention)
    (T₀ S_H e₀ n₁ n₂ n₃ n₄ ω κ W Vseq K_chain p z : Term d)
    (h1 : T₀.freeSupport = []) (h2 : S_H.freeSupport = []) (h3 : e₀.freeSupport = [])
    (h4 : n₁.freeSupport = []) (h5 : n₂.freeSupport = []) (h6 : n₃.freeSupport = [])
    (h7 : n₄.freeSupport = []) (h8 : ω.freeSupport = []) (h9 : κ.freeSupport = [])
    (h10 : W.freeSupport = []) (h11 : Vseq.freeSupport = []) (h12 : K_chain.freeSupport = [])
    (h13 : p.freeSupport = []) (h14 : z.freeSupport = []) :
    (sp_inf_val_m 𝒞 T₀ S_H e₀ n₁ n₂ n₃ n₄ ω κ W Vseq K_chain p z).FreeClosed := by
  simp -implicitDefEqProofs [sp_inf_val_m, Definitional.Formula.FreeClosed,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

/-- `Sp_pack_wit_d`：保存用于构造全层 currying 司寇伦包 `Sp_pack_d` 的所有内部证物与编码。 -/
noncomputable def Sp_pack_wit_d {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (ω H cH κ _ℓ W S_H T_inf K_inf : M.Domain) : Prop :=
  ∃ e₀ n₁ n₂ n₃ n₄ n₅ Vseq u C T₀ D₀ B_sp K_chain P₀,
    (∀ z, ¬ M.mem z e₀) ∧ M.mem e₀ ω ∧
    M.SuccessorOf n₁ e₀ ∧ M.mem n₁ ω ∧
    M.SuccessorOf n₂ n₁ ∧ M.mem n₂ ω ∧
    M.SuccessorOf n₃ n₂ ∧ M.mem n₃ ω ∧
    M.SuccessorOf n₄ n₃ ∧ M.mem n₄ ω ∧
    M.SuccessorOf n₅ n₄ ∧ M.mem n₅ ω ∧
    M.mem Vseq H ∧ M.IsSetFunctionFromTo I Vseq ω H ∧
    (∀ m Vm, M.PairMember I m Vm Vseq ↔ M.mem m ω ∧ ∃ σ, M.IsOrdinalAddition I σ κ m ∧ V_d I σ Vm) ∧
    M.IsCartesianProduct I P₀ T₀ ω ∧ M.IsCartesianProduct I T_inf ω P₀ ∧
    M.IsFunctionSpace I B_sp D₀ H ∧
    (∃ K₀, Ssk_d I ω cH H u C S_H T₀ D₀ K₀ ∧
      M.IsSetFunctionFromTo I K_chain ω B_sp ∧
      M.PairMember I e₀ K₀ K_chain ∧
      ∀ i j K_i K_j, M.SuccessorOf j i → M.PairMember I i K_i K_chain → M.PairMember I j K_j K_chain →
        Sp_curry_step_d I ω W H u D₀ K_i K_j) ∧
    ∀ m t k r l s p z, M.mem m ω → M.mem t T₀ → M.mem k ω → M.mem s S_H →
      I.Codes r t k → I.Codes l m r → I.Codes p l s →
      (M.PairMember I p z K_inf ↔ Sp_inf_val_d I T₀ S_H e₀ n₁ n₂ n₃ n₄ ω κ W Vseq K_chain p z)

/-- `H(χ)` 上带全层 currying 与常数释放键的司寇伦包，用于将核心扩张提升到任意 `H(χ)`。 -/
structure Sp_pack_d {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (ω χ H cH RH κ ℓ W S_H T_inf D_inf K_inf : M.Domain) : Prop where
  omega : M.IsOmega ω
  reg : M.IsRegularCardinal I χ
  omega_lt_chi : M.mem ω χ
  hset : H_d I χ H
  hmem : Smem_d I cH H RH
  hartogs : M.IsHartogsNumber I κ ω
  add : M.IsOrdinalAddition I ℓ κ ω
  core : V_d I ℓ W
  core_mem : M.mem W H
  space : Fseq_space_d I ω H S_H
  labels_count : M.CardinalLessOrEqual I T_inf ω
  domain : M.IsCartesianProduct I D_inf T_inf S_H
  graph : M.IsSetFunctionFromTo I K_inf D_inf H
  wit : Sp_pack_wit_d I ω H cH κ ℓ W S_H T_inf K_inf

/-- 对 `K_inf` 闭合的任意子集 `X ⊆ H` 自动构成全内部初等子模型，并含 `κ, ω, W, Vseq, e₀, u`。 -/
theorem Sp_pack_d.closed_props_l (hZFC : M.Models ZFC)
    {ω χ H cH RH κ ℓ W S_H T_inf D_inf K_inf X : M.Domain}
    (hPack : Sp_pack_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC)))
      ω χ H cH RH κ ℓ W S_H T_inf D_inf K_inf)
    (hSub : M.MemberSubset X H)
    (hClosed : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω T_inf K_inf X) :
    ∃ dX SX, Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) cH dX H RH X SX ∧
      Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω cH dX ∧
      M.mem ω X ∧ M.mem κ X ∧ M.mem W X ∧
      ∃ e₀ Vseq, (∀ z, ¬ M.mem z e₀) ∧ M.mem e₀ X ∧ M.mem Vseq X ∧
        M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) Vseq ω H ∧
        (∀ m Vm, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m Vm Vseq ↔
          M.mem m ω ∧ ∃ σ, M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) σ κ m ∧
            V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) σ Vm) := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  obtain_dep ⟨e₀, n₁, n₂, n₃, n₄, n₅, Vseq, u, C, T₀, D₀, B_sp, K_chain, P₀,
    he₀, he₀ω, hn₁, hn₁ω, hn₂, hn₂ω, hn₃, hn₃ω, hn₄, hn₄ω, hn₅, hn₅ω,
    _, hVseqFn, hVseqSpec, hP₀, hTinf, _, hK₀, hKinf⟩ := hPack.wit
  obtain_dep ⟨K₀, hSsk₀, hChainFn, hK₀Chain, _⟩ := hK₀
  have hEmptyFn : M.IsSetFunctionFromTo I e₀ e₀ X :=
    ⟨⟨fun p hp => (he₀ p hp).elim, fun _ _ _ ⟨p, _, hp⟩ => (he₀ p hp).elim⟩,
      fun i => ⟨fun hi => (he₀ i hi).elim, fun ⟨_, p, _, hp⟩ => (he₀ p hp).elim⟩,
      fun i hi => (he₀ i hi).elim⟩
  have he₀S : M.mem e₀ S_H := (hPack.space e₀).mpr ⟨e₀, he₀ω, hEmptyFn.mono_target_l I hSub⟩
  obtain_dep ⟨a₀, l₀, F₀, k₀, _, ha₀, _, _⟩ := source_compile_l I hZF hPack.omega (.falsum : Formula 1 0)
    (by simp only [Definitional.Formula.FreeClosed])
  have ha₀C : M.mem a₀ C := (hSsk₀.codes a₀).mpr ⟨l₀, F₀, k₀, ha₀⟩
  obtain ⟨t₀, ht₀⟩ := I.total a₀ e₀
  have ht₀T : M.mem t₀ T₀ := (hSsk₀.labels t₀).mpr ⟨a₀, ha₀C, e₀, he₀ω, ht₀⟩
  have key_mem (k v : M.Domain) (hkω : M.mem k ω) (hv : ∀ r l p, I.Codes r t₀ k → I.Codes l e₀ r →
      I.Codes p l e₀ → M.PairMember I p v K_inf) : M.mem v X := by
    obtain_dep ⟨r, hr⟩ := I.total t₀ k
    obtain_dep ⟨l, hl⟩ := I.total e₀ r
    obtain_dep ⟨p, hp⟩ := I.total l e₀
    have hlT : M.mem l T_inf := (hTinf l).mpr ⟨e₀, he₀ω, r, (hP₀ r).mpr ⟨t₀, ht₀T, k, hkω, hr⟩, hl⟩
    exact hClosed v ⟨e₀, e₀, l, p, he₀ω, hEmptyFn, hlT, hp, hv r l p hr hl hp⟩
  have ord_lt_irrefl {a b : M.Domain} (_ha : M.mem a ω) (_hb : M.mem b ω) (hab : M.mem a b) : a ≠ b :=
    fun he => KP.mem_irrefl_d hKP b (he ▸ hab)
  have m01 : M.mem e₀ n₁ := (hn₁ e₀).mpr (Or.inr (fun _ => Iff.rfl))
  have m12 : M.mem n₁ n₂ := (hn₂ n₁).mpr (Or.inr (fun _ => Iff.rfl))
  have m23 : M.mem n₂ n₃ := (hn₃ n₂).mpr (Or.inr (fun _ => Iff.rfl))
  have m34 : M.mem n₃ n₄ := (hn₄ n₃).mpr (Or.inr (fun _ => Iff.rfl))
  have m45 : M.mem n₄ n₅ := (hn₅ n₄).mpr (Or.inr (fun _ => Iff.rfl))
  have o2 := hPack.omega.members_areOrdinals hKP n₂ hn₂ω
  have o3 := hPack.omega.members_areOrdinals hKP n₃ hn₃ω
  have o4 := hPack.omega.members_areOrdinals hKP n₄ hn₄ω
  have o5 := hPack.omega.members_areOrdinals hKP n₅ hn₅ω
  have m02 := o2.transitive n₁ m12 e₀ m01
  have m03 := o3.transitive n₂ m23 e₀ m02
  have m04 := o4.transitive n₃ m34 e₀ m03
  have m05 := o5.transitive n₄ m45 e₀ m04
  have m13 := o3.transitive n₂ m23 n₁ m12
  have m14 := o4.transitive n₃ m34 n₁ m13
  have m15 := o5.transitive n₄ m45 n₁ m14
  have m24 := o4.transitive n₃ m34 n₂ m23
  have m25 := o5.transitive n₄ m45 n₂ m24
  have m35 := o5.transitive n₄ m45 n₃ m34
  have eval_const (k v : M.Domain) (hkω : M.mem k ω) (hCase : ∀ r l p, I.Codes r t₀ k →
      I.Codes l e₀ r → I.Codes p l e₀ → Sp_inf_val_d I T₀ S_H e₀ n₁ n₂ n₃ n₄ ω κ W Vseq K_chain p v) :
      M.mem v X :=
    key_mem k v hkω fun r l p hr hl hp =>
      (hKinf e₀ t₀ k r l e₀ p v he₀ω ht₀T hkω he₀S hr hl hp).mpr (hCase r l p hr hl hp)
  have he₀X : M.mem e₀ X := eval_const n₁ e₀ hn₁ω fun r l p hr hl hp =>
    ⟨e₀, t₀, n₁, r, l, e₀, ht₀T, he₀S, hr, hl, hp, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hωX : M.mem ω X := eval_const n₂ ω hn₂ω fun r l p hr hl hp =>
    ⟨e₀, t₀, n₂, r, l, e₀, ht₀T, he₀S, hr, hl, hp, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have hκX : M.mem κ X := eval_const n₃ κ hn₃ω fun r l p hr hl hp =>
    ⟨e₀, t₀, n₃, r, l, e₀, ht₀T, he₀S, hr, hl, hp, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  have hWX : M.mem W X := eval_const n₄ W hn₄ω fun r l p hr hl hp =>
    ⟨e₀, t₀, n₄, r, l, e₀, ht₀T, he₀S, hr, hl, hp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
  have hVseqX : M.mem Vseq X := eval_const n₅ Vseq hn₅ω fun r l p hr hl hp =>
    ⟨e₀, t₀, n₅, r, l, e₀, ht₀T, he₀S, hr, hl, hp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨(ord_lt_irrefl he₀ω hn₅ω m05).symm, (ord_lt_irrefl hn₁ω hn₅ω m15).symm,
       (ord_lt_irrefl hn₂ω hn₅ω m25).symm, (ord_lt_irrefl hn₃ω hn₅ω m35).symm,
       (ord_lt_irrefl hn₄ω hn₅ω m45).symm, rfl⟩))))⟩
  have hFcK₀ : Fc_closed_d I ω T₀ K₀ X := by
    intro x ⟨n, s, t, q, hn, hs, htT, hq, hqx⟩
    obtain_dep ⟨r, hr⟩ := I.total t e₀
    obtain_dep ⟨l, hl⟩ := I.total e₀ r
    obtain_dep ⟨p, hp⟩ := I.total l s
    have hsS : M.mem s S_H := (hPack.space s).mpr ⟨n, hn, hs.mono_target_l I hSub⟩
    have hlT : M.mem l T_inf := (hTinf l).mpr ⟨e₀, he₀ω, r, (hP₀ r).mpr ⟨t, htT, e₀, he₀ω, hr⟩, hl⟩
    have hpx := (hKinf e₀ t e₀ r l s p x he₀ω htT he₀ω hsS hr hl hp).mpr
      ⟨e₀, t, e₀, r, l, s, htT, hsS, hr, hl, hp, Or.inl ⟨rfl, K₀, q, hK₀Chain, hq, hqx⟩⟩
    exact hClosed x ⟨n, s, l, p, hn, hs, hlT, hp, hpx⟩
  obtain_dep ⟨dX, SX, hSubX, heX⟩ := selem_of_skolem_l I hZF hPack.omega hPack.hmem.1 hSsk₀.codes hSub
    (hSsk₀.point_mem_l I hZF hPack.omega hPack.hmem.1 hFcK₀) (hSsk₀.closed_l I hSub hFcK₀)
  exact_pack ⟨dX, SX, hSubX, heX, hωX, hκX, hWX, e₀, Vseq, he₀, he₀X, hVseqX, hVseqFn, hVseqSpec⟩

/-- 在满足半适当包条件的正则 `H(χ)` 上构造完整 `Sp_pack_d`。 -/
theorem sp_skolem_pack_exists_l (hZFC : M.Models ZFC) {ω χ H cH RH κ ℓ W : M.Domain}
    (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ)
    (hωχ : M.mem ω χ) (hH : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ H)
    (hM : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) cH H RH)
    (hκ : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ ω)
    (hAdd : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ℓ κ ω)
    (hW : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ℓ W) (hWH : M.mem W H) :
    ∃ S_H T_inf D_inf K_inf, Sp_pack_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC)))
      ω χ H cH RH κ ℓ W S_H T_inf D_inf K_inf := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  have hκOrd := (hκ.isCardinal hZF I).1
  have hHtr := ZF.h_transitive_l I hZF hH
  have hωH := ZF.h_ordinal_l I hZF hχ.isLimitOrdinal hH hωχ
  have hLim := (ZF.ordinalAddition_isNormalOrdinalFunction hZF I hκOrd).limit_value
    (hω.isLimitOrdinal hKP) hAdd
  obtain_dep ⟨e₀, he₀, he₀ω⟩ := hω.1.1
  obtain_dep ⟨n₁, hn₁, hn₁ω⟩ := hω.1.2 e₀ he₀ω
  obtain_dep ⟨n₂, hn₂, hn₂ω⟩ := hω.1.2 n₁ hn₁ω
  obtain_dep ⟨n₃, hn₃, hn₃ω⟩ := hω.1.2 n₂ hn₂ω
  obtain_dep ⟨n₄, hn₄, hn₄ω⟩ := hω.1.2 n₃ hn₃ω
  obtain_dep ⟨n₅, hn₅, hn₅ω⟩ := hω.1.2 n₄ hn₄ω
  -- 构造 `Vseq : ω → H`，将每个 `m ∈ ω` 映至 `V_{κ+m} ∈ W ⊆ H`
  let φV : BinarySchema 1 := {
    code := closedₛ .existsE (.conj
      (Formula.isOrdinalAddition kpair_convention_l .newest (.bound 3) (.bound 2))
      (v_m kpair_convention_l .newest (.bound 1))) }
  let ρV : Env M 1 := ⟨fun _ => κ, fun _ => κ⟩
  have hφV m Vm : φV.denote ρV m Vm ↔ ∃ σ, M.IsOrdinalAddition I σ κ m ∧ V_d I σ Vm := by
    simp only [schema_eval, φV, ρV, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_isOrdinalAddition_iff I hZF.1, v_sat_l I hZF.1,
      Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  obtain_dep ⟨Vseq, hVseqFn, hVseqSpec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φV ρV
    (source := ω) (target := H)
    (fun m hm => by
      obtain_dep ⟨σ, hσAdd, _⟩ := ZF.ordinalAddition_existsUnique hZF I κ (hω.members_areOrdinals hKP m hm)
      have hσℓ : M.mem σ ℓ := (ZF.ordinalAddition_mem_iff hZF I (hω.isOrdinal hKP) hAdd).mpr (Or.inr ⟨m, hm, hσAdd⟩)
      obtain_dep ⟨Vm, hVm⟩ := ZF.v_exists_l I hZF (hLim.1.mem hσℓ)
      exact ⟨Vm, (hφV m Vm).mpr ⟨σ, hσAdd, hVm⟩⟩)
    (fun m hm V₁ V₂ h1 h2 => by
      obtain_dep ⟨σ₁, hσ₁, hV₁⟩ := (hφV m V₁).mp h1
      obtain_dep ⟨σ₂, hσ₂, hV₂⟩ := (hφV m V₂).mp h2
      obtain_dep ⟨_, _, hUniq⟩ := ZF.ordinalAddition_existsUnique hZF I κ (hω.members_areOrdinals hKP m hm)
      have hσEq := (hUniq σ₁ hσ₁).trans (hUniq σ₂ hσ₂).symm
      subst σ₂
      exact ZF.v_unique_l I hZF hV₁ hV₂)
    (fun m Vm hm h => by
      obtain_dep ⟨σ, hσAdd, hVm⟩ := (hφV m Vm).mp h
      have hσℓ : M.mem σ ℓ := (ZF.ordinalAddition_mem_iff hZF I (hω.isOrdinal hKP) hAdd).mpr (Or.inr ⟨m, hm, hσAdd⟩)
      exact hHtr W hWH Vm (ZF.v_mem_l I hZF hVm hW hσℓ))
  have hVseqH : M.mem Vseq H := ZFC.h_function_l hZFC hω hχ hωχ hH hωH hVseqFn
  -- 构造基底司寇伦图并用 `indexed_choice_l` 沿内部 `ω` 递归 currying
  obtain_dep ⟨u, C, S_H, T₀, D₀, K₀, hSsk₀⟩ := ssk_exists_l I hZFC hω cH ⟨W, hWH⟩
  obtain_dep ⟨B_sp, hB_sp⟩ := ZF.exists_functionSpace hZF I D₀ H
  let ρC : Env M 5 := ((((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push W).push H).push u).push D₀
  let φC : UnarySchema 7 := {
    code := closedₛ[by simp -implicitDefEqProofs] sp_curry_step_m kpair_convention_l
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 1) .newest }
  have hφC i K_p K_n : φC.denote ((ρC.push i).push K_p) K_n ↔ Sp_curry_step_d I ω W H u D₀ K_p K_n := by
    simp only [schema_eval, φC, ρC, sp_curry_step_sat_l I hZF.1,
      Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  obtain_dep ⟨K_chain, hChainFn, hChainZero, hChainSucc⟩ := ZFC.indexed_choice_l I hZFC φC ρC hω
    ((hB_sp K₀).mpr hSsk₀.graph)
    (fun i K_p _ hKp => by
      obtain_dep ⟨K_n, hKn⟩ := sp_curry_step_exists_l hZFC hω hχ hωχ hH hSsk₀.params hSsk₀.domain
        hSsk₀.point hWH ((hB_sp K_p).mp hKp)
      exact ⟨K_n, (hB_sp K_n).mpr hKn.1, (hφC i K_p K_n).mpr hKn⟩)
  -- 构造扩展标签域 `T_inf = ω × (T₀ × ω)` 及全景 Skolem 图 `K_inf`
  obtain ⟨P₀, hP₀⟩ := ZF.exists_cartesianProduct hZF I T₀ ω
  obtain_dep ⟨T_inf, hT_inf⟩ := ZF.exists_cartesianProduct hZF I ω P₀
  obtain_dep ⟨D_inf, hD_inf⟩ := ZF.exists_cartesianProduct hZF I T_inf S_H
  obtain ⟨idω, hidω⟩ := ZF.exists_identityBijection hZF I ω
  have hC_cnt := scode_countable_l I hZF hω hSsk₀.codes
  have hT₀_cnt := ZF.countable_product_l I hZF hω hC_cnt ⟨idω, hidω.1⟩ hSsk₀.labels
  have hP₀_cnt := ZF.countable_product_l I hZF hω hT₀_cnt ⟨idω, hidω.1⟩ hP₀
  have hTinf_cnt := ZF.countable_product_l I hZF hω ⟨idω, hidω.1⟩ hP₀_cnt hT_inf
  have hκW : M.mem κ W := ZF.v_ordinal_mem_l I hZF hW
    ((ZF.ordinalAddition_mem_iff hZF I (hω.isOrdinal hKP) hAdd).mpr
      (Or.inr ⟨e₀, he₀ω, (ZF.ordinalAddition_zero_iff hZF I he₀).mpr rfl⟩))
  have hκH := hHtr W hWH κ hκW
  let ρInf : Env M 12 := ((((((((((((⟨fun _ => T₀, fun _ => T₀⟩ : Env M 1).push S_H).push
    e₀).push n₁).push n₂).push n₃).push n₄).push ω).push κ).push W).push Vseq).push K_chain)
  let φInf : BinarySchema 12 := {
    code := closedₛ[by simp -implicitDefEqProofs] sp_inf_val_m kpair_convention_l
      (.bound 13) (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have hφInf p z : φInf.denote ρInf p z ↔
      Sp_inf_val_d I T₀ S_H e₀ n₁ n₂ n₃ n₄ ω κ W Vseq K_chain p z := by
    simp only [schema_eval, φInf, ρInf, sp_inf_val_sat_l I hZF.1,
      Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  obtain_dep ⟨K_inf, hKinfFn, hKinfSpec⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φInf ρInf
    (source := D_inf) (target := H)
    (fun p hp => by
      obtain_dep ⟨l, hlT, s, hsS, hpls⟩ := (hD_inf p).mp hp
      obtain_dep ⟨m, hmω, r, hrP, hlmr⟩ := (hT_inf l).mp hlT
      obtain_dep ⟨t, htT, k, hkω, hrtk⟩ := (hP₀ r).mp hrP
      by_cases h0 : k = e₀
      · subst h0
        obtain_dep ⟨Km, hKmB, hmKm⟩ := hChainFn.2.2 m hmω
        obtain_dep ⟨q, hqts⟩ := I.total t s
        have hqD₀ : M.mem q D₀ := (hSsk₀.domain q).mpr ⟨t, htT, s, hsS, hqts⟩
        obtain_dep ⟨z, _, hqz⟩ := ((hB_sp Km).mp hKmB).2.2 q hqD₀
        exact ⟨z, (hφInf p z).mpr ⟨m, t, k, r, l, s, htT, hsS, hrtk, hlmr, hpls,
          Or.inl ⟨rfl, Km, q, hmKm, hqts, hqz⟩⟩⟩
      · by_cases h1 : k = n₁
        · exact ⟨e₀, (hφInf p e₀).mpr
            ⟨m, t, k, r, l, s, htT, hsS, hrtk, hlmr, hpls, Or.inr (Or.inl ⟨h1, rfl⟩)⟩⟩
        · by_cases h2 : k = n₂
          · exact ⟨ω, (hφInf p ω).mpr
              ⟨m, t, k, r, l, s, htT, hsS, hrtk, hlmr, hpls, Or.inr (Or.inr (Or.inl ⟨h2, rfl⟩))⟩⟩
          · by_cases h3 : k = n₃
            · exact ⟨κ, (hφInf p κ).mpr
                ⟨m, t, k, r, l, s, htT, hsS, hrtk, hlmr, hpls, Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩)))⟩⟩
            · by_cases h4 : k = n₄
              · exact ⟨W, (hφInf p W).mpr
                  ⟨m, t, k, r, l, s, htT, hsS, hrtk, hlmr, hpls, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, rfl⟩))))⟩⟩
              · exact ⟨Vseq, (hφInf p Vseq).mpr
                  ⟨m, t, k, r, l, s, htT, hsS, hrtk, hlmr, hpls, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, h1, h2, h3, h4, rfl⟩))))⟩⟩)
    (fun p hp z₁ z₂ h1 h2 => by
      have ord_lt_irrefl {a b : M.Domain} (_ha : M.mem a ω) (_hb : M.mem b ω) (hab : M.mem a b) : a ≠ b :=
        fun he => KP.mem_irrefl_d hKP b (he ▸ hab)
      have m01 : M.mem e₀ n₁ := (hn₁ e₀).mpr (Or.inr (fun _ => Iff.rfl))
      have m12 : M.mem n₁ n₂ := (hn₂ n₁).mpr (Or.inr (fun _ => Iff.rfl))
      have m23 : M.mem n₂ n₃ := (hn₃ n₂).mpr (Or.inr (fun _ => Iff.rfl))
      have m34 : M.mem n₃ n₄ := (hn₄ n₃).mpr (Or.inr (fun _ => Iff.rfl))
      have o2 := hω.members_areOrdinals hKP n₂ hn₂ω
      have o3 := hω.members_areOrdinals hKP n₃ hn₃ω
      have o4 := hω.members_areOrdinals hKP n₄ hn₄ω
      have h01 := ord_lt_irrefl he₀ω hn₁ω m01
      have h02 := ord_lt_irrefl he₀ω hn₂ω (o2.transitive n₁ m12 e₀ m01)
      have h03 := ord_lt_irrefl he₀ω hn₃ω (o3.transitive n₂ m23 e₀ (o2.transitive n₁ m12 e₀ m01))
      have h04 := ord_lt_irrefl he₀ω hn₄ω (o4.transitive n₃ m34 e₀ (o3.transitive n₂ m23 e₀ (o2.transitive n₁ m12 e₀ m01)))
      have h12 := ord_lt_irrefl hn₁ω hn₂ω m12
      have h13 := ord_lt_irrefl hn₁ω hn₃ω (o3.transitive n₂ m23 n₁ m12)
      have h14 := ord_lt_irrefl hn₁ω hn₄ω (o4.transitive n₃ m34 n₁ (o3.transitive n₂ m23 n₁ m12))
      have h23 := ord_lt_irrefl hn₂ω hn₃ω m23
      have h24 := ord_lt_irrefl hn₂ω hn₄ω (o4.transitive n₃ m34 n₂ m23)
      have h34 := ord_lt_irrefl hn₃ω hn₄ω m34
      obtain_dep ⟨l, hlT, _, _, _⟩ := (hD_inf p).mp hp
      obtain_dep ⟨m, hmω, _, _, _⟩ := (hT_inf l).mp hlT
      obtain_dep ⟨m₁, t₁, k₁, r₁, l₁, s₁, ht₁, _, hr₁, hl₁, hp₁, hb₁⟩ := (hφInf p z₁).mp h1
      obtain_dep ⟨m₂, t₂, k₂, r₂, l₂, s₂, _, _, hr₂, hl₂, hp₂, hb₂⟩ := (hφInf p z₂).mp h2
      obtain ⟨rfl, rfl⟩ := I.injective hp₁ hp₂
      obtain ⟨rfl, rfl⟩ := I.injective hl₁ hl₂
      obtain ⟨rfl, rfl⟩ := I.injective hr₁ hr₂
      rcases hb₁ with ⟨hk₁0, Km₁, q₁, hKm₁, hq₁, hz₁⟩ | ⟨hk₁1, hz₁⟩ | ⟨hk₁2, hz₁⟩ | ⟨hk₁3, hz₁⟩ | ⟨hk₁4, hz₁⟩ | ⟨a0, a1, a2, a3, a4, hz₁⟩ <;>
        rcases hb₂ with ⟨hk₂0, Km₂, q₂, hKm₂, hq₂, hz₂⟩ | ⟨hk₂1, hz₂⟩ | ⟨hk₂2, hz₂⟩ | ⟨hk₂3, hz₂⟩ | ⟨hk₂4, hz₂⟩ | ⟨b0, b1, b2, b3, b4, hz₂⟩
      · have hKmEq := hChainFn.1.2 m₁ Km₁ Km₂ hKm₁ hKm₂
        subst Km₂
        have hqEq := I.unique hq₁ hq₂
        subst q₂
        exact ((hB_sp Km₁).mp (hChainFn.output_mem_of_pairMember hKm₁)).1.2 q₁ z₁ z₂ hz₁ hz₂
      all_goals try exact hz₁.trans hz₂.symm
      all_goals exact False.elim (by
        first
        | exact a0 hk₂0 | exact b0 hk₁0 | exact a1 hk₂1 | exact b1 hk₁1
        | exact a2 hk₂2 | exact b2 hk₁2 | exact a3 hk₂3 | exact b3 hk₁3
        | exact a4 hk₂4 | exact b4 hk₁4
        | exact h01 (hk₁0.symm.trans hk₂1) | exact h01 (hk₂0.symm.trans hk₁1)
        | exact h02 (hk₁0.symm.trans hk₂2) | exact h02 (hk₂0.symm.trans hk₁2)
        | exact h03 (hk₁0.symm.trans hk₂3) | exact h03 (hk₂0.symm.trans hk₁3)
        | exact h04 (hk₁0.symm.trans hk₂4) | exact h04 (hk₂0.symm.trans hk₁4)
        | exact h12 (hk₁1.symm.trans hk₂2) | exact h12 (hk₂1.symm.trans hk₁2)
        | exact h13 (hk₁1.symm.trans hk₂3) | exact h13 (hk₂1.symm.trans hk₁3)
        | exact h14 (hk₁1.symm.trans hk₂4) | exact h14 (hk₂1.symm.trans hk₁4)
        | exact h23 (hk₁2.symm.trans hk₂3) | exact h23 (hk₂2.symm.trans hk₁3)
        | exact h24 (hk₁2.symm.trans hk₂4) | exact h24 (hk₂2.symm.trans hk₁4)
        | exact h34 (hk₁3.symm.trans hk₂4) | exact h34 (hk₂3.symm.trans hk₁4)))
    (fun p z hp h => by
      obtain_dep ⟨m, t, k, r, l, s, _, _, _, _, _, hb⟩ := (hφInf p z).mp h
      rcases hb with ⟨_, Km, q, hKm, _, hqz⟩ | ⟨_, hz⟩ | ⟨_, hz⟩ | ⟨_, hz⟩ | ⟨_, hz⟩ | ⟨_, _, _, _, _, hz⟩
      · exact ((hB_sp Km).mp (hChainFn.output_mem_of_pairMember hKm)).output_mem_of_pairMember hqz
      · rw [hz]; exact hHtr ω hωH e₀ he₀ω
      · rw [hz]; exact hωH
      · rw [hz]; exact hκH
      · rw [hz]; exact hWH
      · rw [hz]; exact hVseqH)
  exact ⟨S_H, T_inf, D_inf, K_inf,
    ⟨hω, hχ, hωχ, hH, hM, hκ, hAdd, hW, hWH, hSsk₀.params, hTinf_cnt, hD_inf, hKinfFn,
      e₀, n₁, n₂, n₃, n₄, n₅, Vseq, u, C, T₀, D₀, B_sp, K_chain, P₀,
      he₀, he₀ω, hn₁, hn₁ω, hn₂, hn₂ω, hn₃, hn₃ω, hn₄, hn₄ω, hn₅, hn₅ω,
      hVseqH, hVseqFn, (fun m Vm => (hVseqSpec m Vm).trans (and_congr_right fun _ => hφV m Vm)),
      hP₀, hT_inf, hB_sp,
      ⟨K₀, hSsk₀, hChainFn, hChainZero e₀ he₀, fun i j K_i K_j hij hi hj => (hφC i K_i K_j).mp (hChainSucc i j K_i K_j hij hi hj)⟩,
      fun m t k r l s p z hm ht hk hs hr hl hp =>
        ⟨fun h => (hφInf p z).mp ((hKinfSpec p z).mp h).2,
         fun h => (hKinfSpec p z).mpr ⟨(hD_inf p).mpr ⟨l, (hT_inf l).mpr ⟨m, hm, r, (hP₀ r).mpr ⟨t, ht, k, hk, hr⟩, hl⟩, s, hs, hp⟩, (hφInf p z).mpr h⟩⟩⟩⟩

end HChiLifting

end YesMetaZFC.SetTheory.Pmax.Prep

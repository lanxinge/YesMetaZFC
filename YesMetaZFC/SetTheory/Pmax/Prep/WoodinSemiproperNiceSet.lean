import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperNice
import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperFactor
import YesMetaZFC.Model.SetTheory.Reflection.ZfcTransfer
import YesMetaZFC.Model.Forcing.Reflection.Transitive
import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial
import YesMetaZFC.SetTheory.InaccessibleHierarchy

/-! # 集合索引深度-1 好名称与传递 ZFC 子模型强迫嵌入

为 `WoodinSemiproperBudgetWitness.lean` 与 `WoodinSemiproperSkolem.lean` 提供：
1. `Lcoll_nice_set_d` / `lcoll_nice_set_m`：对任意集合 `X` 的深度-1 好名称（每项形如
   `⟨check_a, q⟩`，其中 `a ∈ X`、`q ∈ B \ {B}`），以及求值、因子同构搬运 `lcoll_nice_set_factor_l`
   和外延回拉 `lcoll_nice_set_from_ext_l`；
2. 传递 ZFC 子模型 `rt_model_l W nx` 上名称、规范名称、等号/隶属力迫的绝对性
   `rt_name_iff_l`、`rt_check_iff_l`、`rt_eq_force_iff_l`、`rt_mem_force_iff_l`；
3. 遗传泛型扩张自然嵌入 `rt_extension_embed_l`：`N_str[G'] ↪ M[G]`，精确刻画其像为 `Ng_mem_d`。
-/

namespace YesMetaZFC.SetTheory.Pmax.Prep
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

private theorem nset_eval_const {M : Structure.{u}} {d : Nat} (a : M.Domain) (k : Fin d) :
    Definitional.Term.eval (⟨fun _ => a, fun _ => a⟩ : Env M d) (.bound k) = a := rfl

private theorem nset_eval_bound8_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 8)) {v : M.Domain} :
    Definitional.Term.eval (ρ.push v) (.bound 8) = Definitional.Term.eval ρ (.bound 7) := rfl

private theorem nset_eval_bound9_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 9)) {v : M.Domain} :
    Definitional.Term.eval (ρ.push v) (.bound 9) = Definitional.Term.eval ρ (.bound 8) := rfl

private theorem nset_mem_closed {k} (s t : Term k)
    (hs : s.freeSupport = [] := by rfl) (ht : t.freeSupport = [] := by rfl) :
    (YesMetaZFC.SetTheory.Definitional.Formula.mem s t : Formula 1 k).FreeClosed := ⟨hs, ht⟩

private theorem nset_eq_closed {k} (s t : Term k)
    (hs : s.freeSupport = [] := by rfl) (ht : t.freeSupport = [] := by rfl) :
    (Formula.extensionalEq s t).FreeClosed := fun i => by
  cases i using Fin.cases with
  | zero => exact hs
  | succ j => cases j using Fin.cases with | zero => exact ht | succ r => exact r.elim0

private theorem nset_kpair_iff_l {M : Structure.{u}} (hE : Extensional M)
    (I : kpair_convention_l.Interpretation M) (q a b : M.Domain) :
    I.Codes q a b ↔ KPair_d M q a b := by
  let σ : Env M 3 := ((⟨fun _ => q, fun _ => q⟩ : Env M 1).push a).push b
  exact (I.satisfies_code_iff σ (.bound 2) (.bound 1) .newest).symm.trans
    (kpair_sat_l M hE σ (.bound 2) (.bound 1) .newest)

private theorem nset_card_lt_of_surj_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {η F A B : M.Domain}
    (hReg : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hFun : M.IsSetFunctionFromTo (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) F A B)
    (hSurj : M.IsSetSurjectiveOnto (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) F A B)
    (hA : M.CardinalLess (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) A η) :
    M.CardinalLess (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) B η := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP hZF))
  obtain_dep ⟨μ, hμη, fμ, hfμ⟩ := ZF.ordinal_small_bound_l I hZF hReg.isCardinal.1 hA
  obtain_dep ⟨gBA, hgBA⟩ := ZFC.surjection_bound_l I hZFC hFun hSurj
  obtain_dep ⟨inc, hinc⟩ := ZF.exists_inclusionInjection hZF I (hReg.isCardinal.1.transitive μ hμη)
  obtain_dep ⟨h1, hh1⟩ := ZF.exists_compositionInjection hZF I hgBA hfμ
  obtain_dep ⟨h2, hh2⟩ := ZF.exists_compositionInjection hZF I hh1 hinc
  refine ⟨⟨h2, hh2⟩, fun hEq => ?_⟩
  obtain_dep ⟨gE, hgE⟩ := hEq.symm hZF I
  exact ZF.cardinal_not_le_member_l I hZF hReg.isCardinal hμη
    (ZF.exists_compositionInjection hZF I hgE.1 hh1)

section NiceSet

/-- `B` 中关于集合 `X` 子集的深度-1 好名称：每项形如 `⟨check_a, q⟩`，其中 `a ∈ X`、`q ∈ B`、`q ≠ B`。 -/
set_predicate Lcoll_nice_set_d[M] / lcoll_nice_set_m (e₀ X B τ) in M :=
  ⟪∀ w ∈ τ,  ∃ a s q, a ∈ X ∧ check_sat_l(e₀, a, s) ∧ q ∈ B ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(q, B) ∧
    KPair_d(w, s, q)⟫

/-- `Lcoll_nice_set_d` 自动满足 `Name_d M B τ`。 -/
theorem lcoll_nice_set_name_l {M : Structure.{u}} (hZF : M.Models ZF) {e₀ X B τ : M.Domain}
    (he₀ : M.mem e₀ B) (hNice : Lcoll_nice_set_d M e₀ X B τ) : Name_d M B τ :=
  lcoll_nice_sub_name_l hZF he₀ hNice

/-- 集合索引好名称单调提升到更大的偏序 `B'`。 -/
theorem lcoll_nice_set_mono_l {M : Structure.{u}} {e₀ X B B' τ : M.Domain}
    (hSub : M.MemberSubset B B') (hB' : ¬ M.mem B' B) (hNice : Lcoll_nice_set_d M e₀ X B τ) :
    Lcoll_nice_set_d M e₀ X B' τ := by
  intro w hw
  obtain_dep ⟨a, s, q, ha, hs, hqB, _, hKw⟩ := hNice w hw
  exact_pack ⟨a, s, q, ha, hs, hSub q hqB, fun hEq => hB' (hEq ▸ hqB), hKw⟩

/-- `Lcoll_nice_set_d` 的实现始终为 `e(X)` 的子集，且逐点隶属等价于名称中存在活条件。 -/
theorem lcoll_nice_set_val_l {M : Structure.{u}} {B R z e₀ X τ : M.Domain}
    (O : Cond_order_d M B R z) (hZF : M.Models ZF) {G : M.Domain → Prop} (hG : Generic_d M B R z G)
    (e : M.Domain → (extension_l M hZF B R z G).Domain)
    (hi : Function.Injective e)
    (he : ∀ a y, (extension_l M hZF B R z G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (hv : ∀ a s, Check_d M e₀ a s → Qval_d M B R z G s (e a))
    (hNice : Lcoll_nice_set_d M e₀ X B τ)
    {A : (extension_l M hZF B R z G).Domain} (hA : Qval_d M B R z G τ A) :
    (extension_l M hZF B R z G).MemberSubset A (e X) ∧
      ∀ a, M.mem a X → ((extension_l M hZF B R z G).mem (e a) A ↔
        ∃ s q, Check_d M e₀ a s ∧ Entry_d M s q τ ∧ G q) :=
  lcoll_nice_sub_val_l O hZF hG e hi he hv hNice hA

/-- 在 `G_δ = G_α × H_tail` 因子分解下，`B_α` 里的集合好名称于两扩张求值一致。 -/
theorem lcoll_nice_set_factor_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {e₀ X B_δ R_δ B_α R_α : M.Domain} {G_δ G_α : M.Domain → Prop}
    (O_δ : Cond_order_d M B_δ R_δ B_δ) (O_α : Cond_order_d M B_α R_α B_α)
    (hGδ : Generic_d M B_δ R_δ B_δ G_δ) (hGα : Generic_d M B_α R_α B_α G_α)
    {E_T : Structure.{u}} (hExtT : Extensional E_T)
    (φ : (extension_l M (ZFC.models_zf_l hZFC) B_δ R_δ B_δ G_δ).Domain → E_T.Domain)
    (hφ : ∀ x y, (extension_l M (ZFC.models_zf_l hZFC) B_δ R_δ B_δ G_δ).mem x y ↔ E_T.mem (φ x) (φ y))
    (hSurj : Function.Surjective φ)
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
    (φ_grd : ∀ a, φ (e_δ a) = e_T (e_α a))
    (hAgree : ∀ q, M.mem q B_α → (G_α q ↔ G_δ q))
    (hSubB : M.MemberSubset B_α B_δ)
    {τ : M.Domain}
    {S_δ : (extension_l M (ZFC.models_zf_l hZFC) B_δ R_δ B_δ G_δ).Domain}
    {S_α : (extension_l M (ZFC.models_zf_l hZFC) B_α R_α B_α G_α).Domain}
    (hNice : Lcoll_nice_set_d M e₀ X B_α τ)
    (hSδ : Qval_d M B_δ R_δ B_δ G_δ τ S_δ)
    (hSα : Qval_d M B_α R_α B_α G_α τ S_α) :
    φ S_δ = e_T S_α :=
  lcoll_nice_sub_factor_l hZFC O_δ O_α hGδ hGα hExtT φ hφ hSurj e_δ hi_δ he_δ hv_δ
    e_α hi_α he_α hv_α e_T he_T φ_grd hAgree hSubB hNice hSδ hSα

/-- 若 `δ` 为极限序数且 `a ∈ V_δ`，则单元集 `{a}` 仍在 `V_δ` 中。 -/
theorem lcoll_v_singleton_mem_l {M : Structure.{u}} (hZF : M.Models ZF) {δ V a sa : M.Domain}
    (hV : V_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) δ V)
    (hLim : M.IsLimitOrdinal δ) (ha : M.mem a V) (hsa : M.IsSingletonOf sa a) :
    M.mem sa V := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  obtain_dep ⟨β₀, W₀, hβ₀, hW₀, hxW₀⟩ := (ZF.v_unfold_l I hZF hV a).mp ha
  obtain_dep ⟨β₁, hβ₁, h₀₁⟩ := hLim.2.2 β₀ hβ₀
  obtain ⟨W₁, hW₁⟩ := ZF.v_exists_l I hZF ((v_ordinal_l I hV).mem hβ₁)
  have haW₁ : M.mem a W₁ := (ZF.v_unfold_l I hZF hW₁ a).mpr ⟨β₀, W₀, h₀₁, hW₀, hxW₀⟩
  exact (ZF.v_unfold_l I hZF hV sa).mpr ⟨β₁, W₁, hβ₁, hW₁, fun z hz => (hsa z).mp hz ▸ haW₁⟩

/-- 若 `δ` 为极限序数且 `a, b ∈ V_δ`，则其 Kuratowski 序对仍在 `V_δ` 中。 -/
theorem lcoll_v_pair_mem_l {M : Structure.{u}} (hZF : M.Models ZF) {δ V a b p : M.Domain}
    (hV : V_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) δ V)
    (hLim : M.IsLimitOrdinal δ) (ha : M.mem a V) (hb : M.mem b V) (hp : KPair_d M p a b) :
    M.mem p V := by
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  obtain_dep ⟨sa, hsa⟩ := KP.exists_singleton hKP a
  obtain_dep ⟨sb, hsb⟩ := KP.exists_singleton hKP b
  have hsaV := lcoll_v_singleton_mem_l hZF hV hLim ha hsa
  have hsbV := lcoll_v_singleton_mem_l hZF hV hLim hb hsb
  obtain_dep ⟨P, hP⟩ := ZF.exists_cartesianProduct hZF I sa sb
  have hPV := ZF.v_product_mem_l I hZF hV hLim hsaV hsbV hP
  have hpP : M.mem p P := (hP p).mpr ⟨a, (hsa a).mpr rfl, b, (hsb b).mpr rfl,
    (nset_kpair_iff_l hZF.1 I p a b).mpr hp⟩
  exact v_transitive_l I hV P hPV p hpP

/-- 在强不可达基数 `η` 处，任意 `a ∈ V_η` 的规范名称 `Check_d M e₀ a s` 仍落入 `V_η`。 -/
theorem lcoll_check_set_v_mem_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω η V_η e₀ : M.Domain}
    (hω : M.IsOmega ω) (hωη : M.mem ω η)
    (hRegη : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hStrη : M.IsStrongLimitCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hVη : V_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η V_η)
    (he₀ : ∀ x, ¬ M.mem x e₀) :
    ∀ a s, M.mem a V_η → Check_d M e₀ a s → M.mem s V_η := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP hZF))
  have hH := ZFC.inaccessible_hereditary_l I hZFC hω hωη hRegη hStrη hVη
  have he₀V : M.mem e₀ V_η := by
    obtain ⟨v₀, hv₀⟩ := hRegη.isLimitOrdinal.2.1
    obtain ⟨W₀, hW₀⟩ := ZF.v_exists_l I hZF ((v_ordinal_l I hVη).mem hv₀)
    exact (ZF.v_unfold_l I hZF hVη e₀).mpr ⟨v₀, W₀, hv₀, hW₀, fun z hz => False.elim (he₀ z hz)⟩
  let ρ : Env M 2 := (⟨fun _ => V_η, fun _ => V_η⟩ : Env M 1).push e₀
  let φ : UnarySchema 2 := {
    code := closedₛ[⟨nset_mem_closed _ _ rfl rfl,
      check_m_freeClosed _ _ _ rfl rfl rfl, nset_mem_closed _ _ rfl rfl⟩] .imp (.mem .newest (.bound 2)) (.forallE (.imp (check_m (.bound 2) (.bound 1) .newest)
      (.mem .newest (.bound 3)))) }
  have hφ x : φ.denote ρ x ↔ M.mem x V_η → ∀ s, Check_d M e₀ x s → M.mem s V_η := by
    simp only [schema_eval, φ, ρ, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_forall_iff, check_sat_l M hZF.1, Definitional.Term.eval_newest,
      Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push, nset_eval_const]
    rfl
  intro a s haV hs
  refine (hφ a).mp (ZF.mem_ind_l M hZF I φ ρ (fun x ih => (hφ x).mpr fun hxV t ht => ?_) a) haV s hs
  have htSub : M.MemberSubset t V_η := fun p hp => by
    obtain_dep ⟨y, s', hyx, hs', hKp⟩ := (check_mem_l M hZF.1 (check_ind_l M hZF) ht p).mp hp
    have hyV := v_transitive_l I hVη x hxV y hyx
    have hs'V := (hφ y).mp (ih y hyx) hyV s' hs'
    exact lcoll_v_pair_mem_l hZF hVη hRegη.isLimitOrdinal hs'V he₀V hKp
  obtain_dep ⟨T, μ, hT, hμη, ⟨fT, hfT⟩⟩ := (hH x).mp hxV
  obtain_dep ⟨incT, hincT⟩ := ZF.exists_inclusionInjection hZF I (hT.1 x hT.2.1)
  obtain ⟨incμ, hincμ⟩ := ZF.exists_inclusionInjection hZF I (hRegη.isCardinal.1.transitive μ hμη)
  obtain ⟨fxμ, hfxμ⟩ := ZF.exists_compositionInjection hZF I hincT hfT
  obtain ⟨fxη, hfxη⟩ := ZF.exists_compositionInjection hZF I hfxμ hincμ
  have hxLess : M.CardinalLess I x η := ⟨⟨fxη, hfxη⟩, fun hEq => by
    obtain_dep ⟨gE, hgE⟩ := hEq.symm hZF I
    exact ZF.cardinal_not_le_member_l I hZF hRegη.isCardinal hμη
      (ZF.exists_compositionInjection hZF I hgE.1 hfxμ)⟩
  obtain_dep ⟨P, hP⟩ := ZF.exists_cartesianProduct hZF I x t
  let ρF : Env M 1 := ⟨fun _ => e₀, fun _ => e₀⟩
  let ψF : UnarySchema 1 := {
    code := closedₛ[⟨kpair_m_freeClosed _ _ _ rfl rfl rfl,
      check_m_freeClosed _ _ _ rfl rfl rfl, kpair_m_freeClosed _ _ _ rfl rfl rfl⟩] .existsE (.existsE (.existsE (.conj
      (kpair_m (.bound 3) (.bound 2) (.bound 1))
      (.conj (check_m (.bound 4) (.bound 2) .newest)
        (kpair_m (.bound 1) .newest (.bound 4)))))) }
  have hψF v : ψF.denote ρF v ↔ ∃ y p u, KPair_d M v y p ∧ Check_d M e₀ y u ∧ KPair_d M p u e₀ := by
    simp only [schema_eval, ψF, ρF, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      kpair_sat_l M hZF.1, check_sat_l M hZF.1, Definitional.Term.eval_newest,
      Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
      Term.eval_bound_three_push, Term.eval_bound_four_push, nset_eval_const]
  obtain_dep ⟨F, hF⟩ := ZF.separation_exists_d hZF ψF ρF P
  have hFspec v : M.mem v F ↔ M.mem v P ∧ ∃ y p u, KPair_d M v y p ∧ Check_d M e₀ y u ∧ KPair_d M p u e₀ :=
    (hF v).trans (and_congr_right fun _ => hψF v)
  have hFfun : M.IsSetFunctionFromTo I F x t := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro v hv
      obtain_dep ⟨y, _, p, _, hCp⟩ := (hP v).mp ((hFspec v).mp hv).1
      exact ⟨y, p, hCp⟩
    · intro y p₁ p₂ hp₁ hp₂
      obtain_dep ⟨v₁, hCv₁, hv₁⟩ := hp₁
      obtain_dep ⟨v₂, hCv₂, hv₂⟩ := hp₂
      obtain_dep ⟨_, y₁, _, u₁, hK₁, hu₁, hKp₁⟩ := (hFspec v₁).mp hv₁
      obtain_dep ⟨_, y₂, _, u₂, hK₂, hu₂, hKp₂⟩ := (hFspec v₂).mp hv₂
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M ((nset_kpair_iff_l hZF.1 I v₁ y p₁).mp hCv₁) hK₁
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M ((nset_kpair_iff_l hZF.1 I v₂ y p₂).mp hCv₂) hK₂
      have huEq := check_unique_l M hZF.1 (check_ind_l M hZF) e₀ y u₁ u₂ hu₁ hu₂
      exact kpair_unique_l M hZF.1 hKp₁ (huEq ▸ hKp₂)
    · intro y
      refine ⟨fun hy => ?_, ?_⟩
      · obtain_dep ⟨u, hu⟩ := check_exists_l M hZF.1 (check_ind_l M hZF) (check_ops_l M hZF) e₀ y
        obtain_dep ⟨p, hCp⟩ := I.total u e₀
        have hKp := (nset_kpair_iff_l hZF.1 I p u e₀).mp hCp
        have hpt : M.mem p t := (check_mem_l M hZF.1 (check_ind_l M hZF) ht p).mpr ⟨y, u, hy, hu, hKp⟩
        obtain_dep ⟨v, hCv⟩ := I.total y p
        have hKy := (nset_kpair_iff_l hZF.1 I v y p).mp hCv
        exact ⟨p, v, hCv, (hFspec v).mpr ⟨(hP v).mpr ⟨y, hy, p, hpt, hCv⟩, y, p, u, hKy, hu, hKp⟩⟩
      · rintro ⟨p, v, hCv, hvF⟩
        obtain_dep ⟨hvP, _⟩ := (hFspec v).mp hvF
        obtain_dep ⟨y', hy', p', _, hCv'⟩ := (hP v).mp hvP
        have hEq := kpair_injective_l M
          ((nset_kpair_iff_l hZF.1 I v y p).mp hCv) ((nset_kpair_iff_l hZF.1 I v y' p').mp hCv')
        exact hEq.1 ▸ hy'
    · intro y hy
      obtain_dep ⟨u, hu⟩ := check_exists_l M hZF.1 (check_ind_l M hZF) (check_ops_l M hZF) e₀ y
      obtain_dep ⟨p, hCp⟩ := I.total u e₀
      have hKp := (nset_kpair_iff_l hZF.1 I p u e₀).mp hCp
      have hpt : M.mem p t := (check_mem_l M hZF.1 (check_ind_l M hZF) ht p).mpr ⟨y, u, hy, hu, hKp⟩
      obtain_dep ⟨v, hCv⟩ := I.total y p
      have hKy := (nset_kpair_iff_l hZF.1 I v y p).mp hCv
      exact ⟨p, hpt, v, hCv, (hFspec v).mpr ⟨(hP v).mpr ⟨y, hy, p, hpt, hCv⟩, y, p, u, hKy, hu, hKp⟩⟩
  have hFsurj : M.IsSetSurjectiveOnto I F x t := fun p hpt => by
    obtain_dep ⟨y, u, hy, hu, hKp⟩ := (check_mem_l M hZF.1 (check_ind_l M hZF) ht p).mp hpt
    obtain_dep ⟨v, hCv⟩ := I.total y p
    have hKy := (nset_kpair_iff_l hZF.1 I v y p).mp hCv
    exact ⟨y, hy, v, hCv, (hFspec v).mpr ⟨(hP v).mpr ⟨y, hy, p, hpt, hCv⟩, y, p, u, hKy, hu, hKp⟩⟩
  exact lcoll_small_sub_v_eta_l hZFC hω hωη hRegη hVη htSub
    (nset_card_lt_of_surj_l hZFC hRegη hFfun hFsurj hxLess)

/-- `X ∈ V_η` 的情况下，任何在 `B_η` 扩张中成立 `S' ⊆ e_η(X)` 的集合都可回拉为
    落入 `V_η` 的 `Lcoll_nice_set_d M e₀ X B_η` 名称。 -/
theorem lcoll_nice_set_from_ext_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ η V_η B_η R_η e₀ b_G X : M.Domain}
    (hω : M.IsOmega ω) (hωη : M.mem ω η)
    (hκ : M.IsHartogsNumber (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ ω)
    (hκη : M.mem κ η)
    (hRegη : M.IsRegularCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hStrη : M.IsStrongLimitCardinal (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η)
    (hVη : V_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) η V_η)
    (hCol : Lcoll_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω κ η B_η R_η)
    (O : Cond_order_d M B_η R_η B_η)
    (he₀ : ∀ x, ¬ M.mem x e₀) (he₀B : M.mem e₀ B_η)
    (hXV : M.mem X V_η)
    {G : M.Domain → Prop} (hG : Generic_d M B_η R_η B_η G) (hbG : G b_G)
    (e_η : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B_η R_η B_η G).Domain)
    (hi : Function.Injective e_η)
    (he : ∀ a y, (extension_l M (ZFC.models_zf_l hZFC) B_η R_η B_η G).mem y (e_η a) ↔ ∃ x, M.mem x a ∧ e_η x = y)
    (hv : ∀ a s', Check_d M b_G a s' → Qval_d M B_η R_η B_η G s' (e_η a))
    {S' : (extension_l M (ZFC.models_zf_l hZFC) B_η R_η B_η G).Domain}
    (hS' : (extension_l M (ZFC.models_zf_l hZFC) B_η R_η B_η G).MemberSubset S' (e_η X)) :
    ∃ τ, Lcoll_nice_set_d M e₀ X B_η τ ∧ M.mem τ V_η ∧ Qval_d M B_η R_η B_η G τ S' := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  have he₀G : G e₀ :=
    hG.upward b_G e₀ hbG he₀B ((hCol.2.2 b_G e₀).mpr ⟨(hG.proper b_G hbG).1, he₀B, fun z hz => False.elim (he₀ z hz)⟩)
  have hv₀ := lcoll_check_top_qval_l O hZF hG he₀G hbG e_η hv
  obtain_dep ⟨σ₀, _, hσ₀Val⟩ := value_name_l (R := R_η) (z := B_η) (U := G) S'
  have hBsubV : M.MemberSubset B_η V_η :=
    (lcoll_on_inacc_v_mem_l hZFC hω hωη hRegη hStrη hκη hVη).1 η B_η R_η (fun _ h => h) hCol
  have hH := ZFC.inaccessible_hereditary_l I hZFC hω hωη hRegη hStrη hVη
  obtain_dep ⟨T_X, μ₀, hTX, hμ₀η, ⟨gμ, hgμ⟩⟩ := (hH X).mp hXV
  obtain_dep ⟨incTX, hincTX⟩ := ZF.exists_inclusionInjection hZF I (hTX.1 X hTX.2.1)
  obtain ⟨fXμ, hfXμ⟩ := ZF.exists_compositionInjection hZF I hincTX hgμ
  have hXleqμ : M.CardinalLessOrEqual I X μ₀ := ⟨fXμ, hfXμ⟩
  let ρP : Env M 4 := (((⟨fun _ => B_η, fun _ => B_η⟩ : Env M 1).push R_η).push e₀).push σ₀
  -- ρP.push a |>.push P 后：B_η(5), R_η(4), e₀(3), σ₀(2), a(1), P(0)
  -- 再 .existsE (c_a) .existsE (A) 后：B_η(7), R_η(6), e₀(5), σ₀(4), a(3), P(2), c_a(1), A(0)
  let ψA₁ : Formula 1 8 := Formula.forallMem .newest
    (.conj (.mem .newest (.bound 8))
      (.conj (.neg (Formula.extensionalEq .newest (.bound 8)))
        (mem_force_m (.bound 8) (.bound 7) (.bound 8) .newest (.bound 2) (.bound 5))))
  let ψA₂ : Formula 1 8 := antichain_m (.bound 7) (.bound 6) (.bound 7) .newest
  let ψA₃ : Formula 1 8 := Formula.forallMem (.bound 7)
    (.imp (.neg (Formula.extensionalEq .newest (.bound 8)))
      (.imp (mem_force_m (.bound 8) (.bound 7) (.bound 8) .newest (.bound 2) (.bound 5))
        (.existsE (.conj (.mem .newest (.bound 2))
          (cmp_m (.bound 9) (.bound 8) (.bound 9) (.bound 1) .newest)))))
  let ψFP : Formula 1 8 := .forallE (.iff (.mem .newest (.bound 3))
    (.existsE (.conj (.mem .newest (.bound 2)) (kpair_m (.bound 1) (.bound 3) .newest))))
  have hψA₁ : ψA₁.FreeClosed := (Formula.forallMem_freeClosed _ _).mpr ⟨rfl,
    ⟨nset_mem_closed _ _ rfl rfl, nset_eq_closed _ _ rfl rfl,
      mem_force_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl⟩⟩
  have hψA₂ : ψA₂.FreeClosed := antichain_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  have hψA₃ : ψA₃.FreeClosed := (Formula.forallMem_freeClosed _ _).mpr ⟨rfl,
    ⟨nset_eq_closed _ _ rfl rfl, mem_force_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl,
      ⟨nset_mem_closed _ _ rfl rfl, cmp_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl⟩⟩⟩
  have hψFP : ψFP.FreeClosed := ⟨nset_mem_closed _ _ rfl rfl,
    ⟨nset_mem_closed _ _ rfl rfl, kpair_m_freeClosed _ _ _ rfl rfl rfl⟩⟩
  let ψP : BinarySchema 4 := {
    code := closedₛ[⟨check_m_freeClosed _ _ _ rfl rfl rfl, hψA₁, hψA₂, hψA₃, hψFP⟩] .existsE (.existsE (.conj
      (check_m (.bound 5) (.bound 3) (.bound 1))
      (.conj ψA₁ (.conj ψA₂ (.conj ψA₃ ψFP))))) }
  have hPiece a P : ψP.denote ρP a P ↔ ∃ c_a A, Check_d M e₀ a c_a ∧
      (∀ q, M.mem q A → M.mem q B_η ∧ q ≠ B_η ∧ Mem_force_d M B_η R_η B_η q c_a σ₀) ∧
      Antichain_d M B_η R_η B_η A ∧
      (∀ q, M.mem q B_η → q ≠ B_η → Mem_force_d M B_η R_η B_η q c_a σ₀ →
        ∃ r, M.mem r A ∧ Cmp_d M B_η R_η B_η q r) ∧
      (∀ w, M.mem w P ↔ ∃ q, M.mem q A ∧ KPair_d M w c_a q) := by
    simp only [schema_eval, ψP, ψA₁, ψA₂, ψA₃, ψFP, ρP,
      Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_forallMem_iff, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
      Formula.satisfies_imp_iff, Formula.satisfies_mem_iff, Formula.satisfies_neg_iff,
      Formula.satisfies_extensionalEq_iff_eq hZF.1, check_sat_l M hZF.1, mem_force_sat_l M hZF.1,
      antichain_sat_l M hZF.1, cmp_sat_l M hZF.1, kpair_sat_l M hZF.1,
      Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
      Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push,
      Term.eval_bound_five_push, Term.eval_bound_six_push, Term.eval_bound_seven_push,
      nset_eval_bound8_push, nset_eval_bound9_push, nset_eval_const]
  obtain_dep ⟨F_s, hFs, hFsSpec⟩ := ZFC.uniformize_formula_l I hZFC ψP ρP (X := X) (Y := V_η) (fun a ha => by
    obtain_dep ⟨c_a, hc_a, _, _⟩ := zf_check_l M hZF he₀B a
    let ρD : Env M 4 := (((⟨fun _ => B_η, fun _ => B_η⟩ : Env M 1).push R_η).push c_a).push σ₀
    let φD : UnarySchema 4 := {
      code := closedₛ[⟨nset_eq_closed _ _ rfl rfl,
        mem_force_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl⟩] .conj (.neg (Formula.extensionalEq .newest (.bound 4)))
        (mem_force_m (.bound 4) (.bound 3) (.bound 4) .newest (.bound 2) (.bound 1)) }
    have hφD q : φD.denote ρD q ↔ q ≠ B_η ∧ Mem_force_d M B_η R_η B_η q c_a σ₀ := by
      simp only [schema_eval, φD, ρD, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
        Formula.satisfies_extensionalEq_iff_eq hZF.1, mem_force_sat_l M hZF.1,
        Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_two_push,
        Term.eval_bound_three_push, Term.eval_bound_four_push, nset_eval_const]
      rfl
    obtain_dep ⟨D_a, hDa⟩ := ZF.separation_exists_d hZF φD ρD B_η
    have hDaSpec q : M.mem q D_a ↔ M.mem q B_η ∧ q ≠ B_η ∧ Mem_force_d M B_η R_η B_η q c_a σ₀ :=
      (hDa q).trans (and_congr_right fun _ => hφD q)
    obtain_dep ⟨A_a, hAaSub, hAaAnti, hAaMax⟩ := antichain_subset_l hZFC O D_a
    have hAaLess : M.CardinalLess I A_a η := lcoll_eta_cc_l hZFC hω hωη hκ hκη hRegη hStrη hVη hCol hAaAnti
    have hAaV : M.mem A_a V_η := lcoll_small_sub_v_eta_l hZFC hω hωη hRegη hVη
      (fun q hq => hBsubV q ((hDaSpec q).mp (hAaSub q hq)).1) hAaLess
    have haV := v_transitive_l I hVη X hXV a ha
    have hc_aV : M.mem c_a V_η := lcoll_check_set_v_mem_l hZFC hω hωη hRegη hStrη hVη he₀ a c_a haV hc_a
    obtain_dep ⟨sc, hsc⟩ := KP.exists_singleton hKP c_a
    obtain_dep ⟨Prod_a, hProd_a⟩ := ZF.exists_cartesianProduct hZF I sc A_a
    have hscV := lcoll_v_singleton_mem_l hZF hVη hRegη.isLimitOrdinal hc_aV hsc
    have hProdV := ZF.v_product_mem_l I hZF hVη hRegη.isLimitOrdinal hscV hAaV hProd_a
    refine ⟨Prod_a, hProdV, (hPiece a Prod_a).mpr ⟨c_a, A_a, hc_a,
      fun q hq => (hDaSpec q).mp (hAaSub q hq), hAaAnti, fun q hqB hqne hF => ?_, fun w => ?_⟩⟩
    · exact hAaMax q ((hDaSpec q).mpr ⟨hqB, hqne, hF⟩) hqB hqne
    · refine (hProd_a w).trans ⟨?_, ?_⟩
      · rintro ⟨x, hxsc, q, hqA, hCw⟩
        exact ⟨q, hqA, ((hsc x).mp hxsc) ▸ (nset_kpair_iff_l hZF.1 I w x q).mp hCw⟩
      · rintro ⟨q, hqA, hKw⟩
        exact ⟨c_a, (hsc c_a).mpr rfl, q, hqA, (nset_kpair_iff_l hZF.1 I w c_a q).mpr hKw⟩)
  obtain_dep ⟨C_fam, hCfam⟩ := ZF.exists_range_of_setFunction hZF I hFs.1 hFs.2.1
  obtain ⟨τ, hτU⟩ := KP.exists_union hKP C_fam
  have hτNice : Lcoll_nice_set_d M e₀ X B_η τ := by
    intro w hw
    obtain_dep ⟨P, hPC, hwP⟩ := (hτU w).mp hw
    obtain_dep ⟨a, haP⟩ := (hCfam P).mp hPC
    have haX := hFs.input_mem_of_pairMember haP
    obtain_dep ⟨c_a, A_a, hc_a, hAsub, _, _, hPspec⟩ := (hPiece a P).mp (hFsSpec a P haP)
    obtain_dep ⟨q, hqA, hKw⟩ := (hPspec w).mp hwP
    obtain_dep ⟨hqB, hne, _⟩ := hAsub q hqA
    exact_pack ⟨a, c_a, q, haX, hc_a, hqB, hne, hKw⟩
  have hτSubV : M.MemberSubset τ V_η := fun w hw => by
    obtain_dep ⟨a, s, q, haX, hs, hqB, _, hKw⟩ := hτNice w hw
    have hsV := lcoll_check_set_v_mem_l hZFC hω hωη hRegη hStrη hVη he₀ a s
      (v_transitive_l I hVη X hXV a haX) hs
    exact lcoll_v_pair_mem_l hZF hVη hRegη.isLimitOrdinal hsV (hBsubV q hqB) hKw
  have hCleqX : M.CardinalLessOrEqual I C_fam X := by
    have hFsSurj : M.IsSetSurjectiveOnto I F_s X C_fam := fun P hP => by
      obtain_dep ⟨a, haP⟩ := (hCfam P).mp hP
      exact ⟨a, hFs.input_mem_of_pairMember haP, haP⟩
    have hFsSub : M.IsSetFunctionFromTo I F_s X C_fam :=
      ⟨hFs.1, hFs.2.1, fun a ha => let ⟨P, _, haP⟩ := hFs.2.2 a ha
        ⟨P, (hCfam P).mpr ⟨a, haP⟩, haP⟩⟩
    exact ZFC.surjection_bound_l I hZFC hFsSub hFsSurj
  obtain_dep ⟨fCX, hfCX⟩ := hCleqX
  obtain ⟨fXμ', hfXμ'⟩ := hXleqμ
  obtain ⟨fCμ, hfCμ⟩ := ZF.exists_compositionInjection hZF I hfCX hfXμ'
  obtain_dep ⟨ν, hνη, hτleq⟩ := ZFC.small_union_l I hZFC hω hRegη hωη hμ₀η ⟨fCμ, hfCμ⟩ hτU (fun P hPC => by
    obtain_dep ⟨a, haP⟩ := (hCfam P).mp hPC
    have hPV := hFs.output_mem_of_pairMember haP
    obtain_dep ⟨T, μ, hT, hμη, ⟨fT, hfT⟩⟩ := (hH P).mp hPV
    obtain_dep ⟨incT, hincT⟩ := ZF.exists_inclusionInjection hZF I (hT.1 P hT.2.1)
    obtain ⟨incμ, hincμ⟩ := ZF.exists_inclusionInjection hZF I (hRegη.isCardinal.1.transitive μ hμη)
    obtain ⟨fPμ, hfPμ⟩ := ZF.exists_compositionInjection hZF I hincT hfT
    obtain ⟨fPη, hfPη⟩ := ZF.exists_compositionInjection hZF I hfPμ hincμ
    refine ZF.ordinal_small_bound_l I hZF hRegη.isCardinal.1 ⟨⟨fPη, hfPη⟩, fun hEq => ?_⟩
    obtain_dep ⟨gE, hgE⟩ := hEq.symm hZF I
    exact ZF.cardinal_not_le_member_l I hZF hRegη.isCardinal hμη
      (ZF.exists_compositionInjection hZF I hgE.1 hfPμ))
  have hτLess : M.CardinalLess I τ η := by
    obtain ⟨fτ, hfτ⟩ := hτleq
    obtain_dep ⟨inc, hinc⟩ := ZF.exists_inclusionInjection hZF I (hRegη.isCardinal.1.transitive ν hνη)
    refine ⟨ZF.exists_compositionInjection hZF I hfτ hinc, fun hEq => ?_⟩
    obtain_dep ⟨gE, hgE⟩ := hEq.symm hZF I
    exact ZF.cardinal_not_le_member_l I hZF hRegη.isCardinal hνη
      (ZF.exists_compositionInjection hZF I hgE.1 hfτ)
  have hτV := lcoll_small_sub_v_eta_l hZFC hω hωη hRegη hVη hτSubV hτLess
  have hExt := extension_ext_l O hZF hG
  have hτName := lcoll_nice_set_name_l hZF he₀B hτNice
  obtain ⟨S_τ, hSτVal⟩ := name_value_l (R := R_η) (z := B_η) (U := G) hτName
  obtain ⟨hSτSub, hSτPt⟩ := lcoll_nice_set_val_l O hZF hG e_η hi he hv₀ hτNice hSτVal
  have hEqVal : S_τ = S' := by
    apply hExt.eq_of_same_members
    intro x
    constructor
    · intro hx
      obtain ⟨a, haX, rfl⟩ := (he X x).mp (hSτSub x hx)
      obtain_dep ⟨s, q, hs, hsq, hqG⟩ := (hSτPt a haX).mp hx
      obtain_dep ⟨w, hKw, hwτ⟩ := hsq
      obtain_dep ⟨P, hPC, hwP⟩ := (hτU w).mp hwτ
      obtain_dep ⟨a', ha'P⟩ := (hCfam P).mp hPC
      obtain_dep ⟨c_a', A_a', hc_a', hAsub, _, _, hPspec⟩ := (hPiece a' P).mp (hFsSpec a' P ha'P)
      obtain_dep ⟨q', hq'A, hKw'⟩ := (hPspec w).mp hwP
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hKw hKw'
      have hqm := (hAsub q hq'A).2.2
      have haEq : a' = a := hi (qval_unique_l (hv₀ a' s hc_a') (hv₀ a s hs))
      exact haEq ▸ (qval_mem_forcing_l O hZF hG (hv₀ a' s hc_a') hσ₀Val).mp ⟨q, hqG, hqm⟩
    · intro hx
      obtain ⟨a, haX, rfl⟩ := (he X x).mp (hS' x hx)
      obtain_dep ⟨P, _, haP⟩ := hFs.2.2 a haX
      obtain_dep ⟨c_a, A_a, hc_a, hAsub, _, hAmax, hPspec⟩ := (hPiece a P).mp (hFsSpec a P haP)
      obtain_dep ⟨r, hrG, hrm⟩ := (qval_mem_forcing_l O hZF hG (hv₀ a c_a hc_a) hσ₀Val).mpr hx
      let ηD : Env M 4 := (((⟨fun _ => B_η, fun _ => B_η⟩ : Env M 1).push R_η).push A_a).push B_η
      let ψDense : UnarySchema 4 := {
        code := closedₛ[⟨nset_mem_closed _ _ rfl rfl, below_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl⟩] .existsE (.conj (.mem .newest (.bound 3))
          (below_m (.bound 5) (.bound 4) (.bound 5) (.bound 1) .newest)) }
      have hψDense u : ψDense.denote ηD u ↔ ∃ q, M.mem q A_a ∧ Below_d M B_η R_η B_η u q := by
        simp only [schema_eval, ψDense, ηD, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
          Formula.satisfies_mem_iff, below_sat_l M hZF.1, Definitional.Term.eval_newest,
          Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
          Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push,
          nset_eval_const]
      obtain_dep ⟨D_meet, hDmeet⟩ := ZF.separation_exists_d hZF ψDense ηD B_η
      have hDense : Dense_d M B_η R_η B_η (fun u => M.mem u D_meet) r := by
        intro u hu
        have huForce : Mem_force_d M B_η R_η B_η u c_a σ₀ :=
          (regular_mem_l O c_a σ₀).1 r u (hG.proper r hrG).1 hu hrm
        obtain_dep ⟨q, hqA, hCmp⟩ := hAmax u hu.1 hu.2.1 huForce
        obtain_dep ⟨u', hu'u, hu'q⟩ := hCmp
        exact ⟨u', hu'u,
          (hDmeet u').mpr ⟨hu'u.1, (hψDense u').mpr ⟨q, hqA, ⟨hu'u.1, hu'u.2.1, hu'q⟩⟩⟩⟩
      obtain_dep ⟨u, huG, huD⟩ := hG.meets r hrG D_meet hDense
      obtain_dep ⟨q, hqA, huq⟩ := (hψDense u).mp ((hDmeet u).mp huD).2
      have hqG : G q := hG.upward u q huG (hAsub q hqA).1 huq.2.2
      exact (hSτPt a haX).mpr ⟨c_a, q, hc_a, by
        obtain_dep ⟨w, hCw⟩ := I.total c_a q
        have hKw := (nset_kpair_iff_l hZF.1 I w c_a q).mp hCw
        exact ⟨w, hKw, (hτU w).mpr ⟨P, (hCfam P).mpr ⟨a, haP⟩, (hPspec w).mpr ⟨q, hqA, hKw⟩⟩⟩,
        hqG⟩
  exact ⟨τ, hτNice, hτV, hEqVal ▸ hSτVal⟩

end NiceSet

section RtForcing

private theorem rt_kpair_iff_l {M : Structure.{u}} {W : M.Domain} (hW : M.TransitiveSet W)
    (nx : Nonempty {x // M.mem x W}) (p a b : (rt_model_l W nx).Domain) :
    KPair_d (rt_model_l W nx) p a b ↔ KPair_d M p.val a.val b.val := by
  let N := rt_model_l W nx
  have hSing (s x : N.Domain) : N.IsSingletonOf s x ↔ M.IsSingletonOf s.val x.val := by
    refine ⟨fun h z => ⟨fun hz => ?_, fun hEq => hEq ▸ ((h x).mpr rfl)⟩,
      fun h z => (h z.val).trans ⟨Subtype.ext, congrArg Subtype.val⟩⟩
    exact congrArg Subtype.val ((h ⟨z, hW s.val s.property z hz⟩).mp hz)
  have hPair (t x y : N.Domain) : Pair_d N t x y ↔ Pair_d M t.val x.val y.val := by
    refine ⟨fun h z => ⟨fun hz => ?_, fun hEq => ?_⟩,
      fun h z => (h z.val).trans (or_congr ⟨Subtype.ext, congrArg Subtype.val⟩ ⟨Subtype.ext, congrArg Subtype.val⟩)⟩
    · exact ((h ⟨z, hW t.val t.property z hz⟩).mp hz).elim
        (fun e => Or.inl (congrArg Subtype.val e)) (fun e => Or.inr (congrArg Subtype.val e))
    · exact (h ⟨z, hEq.elim (fun e => e ▸ x.property) (fun e => e ▸ y.property)⟩).mpr
        (hEq.elim (fun e => Or.inl (Subtype.ext e)) (fun e => Or.inr (Subtype.ext e)))
  constructor
  · rintro ⟨s, t, hs, ht, hp⟩
    exact ⟨s.val, t.val, (hSing s a).mp hs, (hPair t a b).mp ht, (hPair p s t).mp hp⟩
  · rintro ⟨s, t, hs, ht, hp⟩
    have hsW : M.mem s W := hW p.val p.property s ((hp s).mpr (Or.inl rfl))
    have htW : M.mem t W := hW p.val p.property t ((hp t).mpr (Or.inr rfl))
    exact ⟨⟨s, hsW⟩, ⟨t, htW⟩, (hSing ⟨s, hsW⟩ a).mpr hs, (hPair ⟨t, htW⟩ a b).mpr ht,
      (hPair p ⟨s, hsW⟩ ⟨t, htW⟩).mpr hp⟩

private theorem rt_entry_iff_l {M : Structure.{u}} {W : M.Domain} (hW : M.TransitiveSet W)
    (nx : Nonempty {x // M.mem x W}) (x t F : (rt_model_l W nx).Domain) :
    Entry_d (rt_model_l W nx) x t F ↔ Entry_d M x.val t.val F.val := by
  constructor
  · rintro ⟨p, hKp, hpF⟩
    exact ⟨p.val, (rt_kpair_iff_l hW nx p x t).mp hKp, hpF⟩
  · rintro ⟨p, hKp, hpF⟩
    have hpW : M.mem p W := hW F.val F.property p hpF
    exact ⟨⟨p, hpW⟩, (rt_kpair_iff_l hW nx ⟨p, hpW⟩ x t).mpr hKp, hpF⟩

private theorem rt_below_iff_l {M : Structure.{u}} {W : M.Domain} (hW : M.TransitiveSet W)
    (nx : Nonempty {x // M.mem x W}) (B R z q p : (rt_model_l W nx).Domain) :
    Below_d (rt_model_l W nx) B R z q p ↔ Below_d M B.val R.val z.val q.val p.val :=
  and_congr Iff.rfl (and_congr (not_congr ⟨congrArg Subtype.val, Subtype.ext⟩)
    (rt_entry_iff_l hW nx q p R))

/-- 传递子模型 `rt_model_l W nx` 自动继承强迫偏序 `Cond_order_d`。 -/
theorem rt_cond_order_l {M : Structure.{u}} {W : M.Domain} (hW : M.TransitiveSet W)
    (nx : Nonempty {x // M.mem x W}) {B R z : (rt_model_l W nx).Domain}
    (O : Cond_order_d M B.val R.val z.val) :
    Cond_order_d (rt_model_l W nx) B R z :=
  ⟨fun p hp => (rt_entry_iff_l hW nx p p R).mpr (O.refl p.val hp),
   fun p q r hp hq hr hpq hqr => (rt_entry_iff_l hW nx p r R).mpr
     (O.trans p.val q.val r.val hp hq hr
       ((rt_entry_iff_l hW nx p q R).mp hpq) ((rt_entry_iff_l hW nx q r R).mp hqr)),
   fun p hp hpz => Subtype.ext (O.zero p.val hp ((rt_entry_iff_l hW nx p z R).mp hpz))⟩

/-- `M`-泛型滤子限制到任意包含条件集 `B` 的传递子模型上仍是泛型滤子。 -/
theorem rt_generic_l {M : Structure.{u}} {W : M.Domain} (hW : M.TransitiveSet W)
    (nx : Nonempty {x // M.mem x W}) {B R z : (rt_model_l W nx).Domain} {G : M.Domain → Prop}
    (hG : Generic_d M B.val R.val z.val G) :
    Generic_d (rt_model_l W nx) B R z (fun q => G q.val) := by
  refine ⟨fun p hp => let h := hG.proper p.val hp; ⟨h.1, fun e => h.2 (congrArg Subtype.val e)⟩,
    ?_, fun p q hp hq hpq => hG.upward p.val q.val hp hq ((rt_entry_iff_l hW nx p q R).mp hpq),
    fun p q hp hq => ?_, fun p hp D hD => ?_⟩
  · obtain_dep ⟨p, hp⟩ := hG.inhabited
    exact ⟨⟨p, hW B.val B.property p (hG.proper p hp).1⟩, hp⟩
  · obtain_dep ⟨r, hr, hrp, hrq⟩ := hG.directed p.val q.val hp hq
    let r' : (rt_model_l W nx).Domain := ⟨r, hW B.val B.property r (hG.proper r hr).1⟩
    exact ⟨r', hr, (rt_entry_iff_l hW nx r' p R).mpr hrp, (rt_entry_iff_l hW nx r' q R).mpr hrq⟩
  · have hDM : Dense_d M B.val R.val z.val (fun q => M.mem q D.val) p.val := fun q hqp => by
      let q' : (rt_model_l W nx).Domain := ⟨q, hW B.val B.property q hqp.1⟩
      obtain_dep ⟨r', hr'q, hr'D⟩ := hD q' ((rt_below_iff_l hW nx B R z q' p).mpr hqp)
      exact ⟨r'.val, (rt_below_iff_l hW nx B R z r' q').mp hr'q, hr'D⟩
    obtain_dep ⟨u, huG, huD⟩ := hG.meets p.val hp D.val hDM
    exact ⟨⟨u, hW D.val D.property u huD⟩, huG, huD⟩

section
variable {M : Structure.{u}}

private set_predicate rt_name_rel_native_d / rt_name_rel_m (W_t B_t t_t) in M satisfies rt_name_rel_shape_l :=
  ⟪lr_rel_anchor_sat_l[⟨(name_m (.bound 0) (.bound 1) : Formula 1 2), name_m_freeClosed _ _ rfl rfl⟩] (W_t, rowₛ[B_t, t_t])⟫

end

private theorem rt_name_rel_closed_l {d} {W_t B_t t_t : Term d}
    (hW : W_t.freeSupport = []) (hB : B_t.freeSupport = []) (ht : t_t.freeSupport = []) :
    (rt_name_rel_m W_t B_t t_t).FreeClosed := by
  dsimp only [rt_name_rel_m]
  exact lr_rel_closed_l (name_m (.bound 0) (.bound 1)) (name_m_freeClosed _ _ rfl rfl) W_t _ hW
    (fun ⟨k, _⟩ => by match k with | 0 => exact hB | 1 => exact ht)

section
variable {M : Structure.{u}}

private set_predicate rt_q_name_native_d / rt_q_name_m (x_t W_t B_t) in M satisfies rt_q_name_shape_l :=
  ⟪x_t ∈ W_t → name_sat_l(B_t, x_t) → rt_name_rel_shape_l(W_t, B_t, x_t)⟫

end

private theorem rt_q_name_closed_l {d} {x_t W_t B_t : Term d}
    (hx : x_t.freeSupport = []) (hW : W_t.freeSupport = []) (hB : B_t.freeSupport = []) :
    (rt_q_name_m x_t W_t B_t).FreeClosed :=
  ⟨nset_mem_closed _ _ hx hW, name_m_freeClosed _ _ hB hx, rt_name_rel_closed_l hW hB hx⟩

private theorem rt_name_rel_sat_l {M : Structure.{u}} {W : M.Domain} (hW : M.TransitiveSet W)
    (nx : Nonempty {x // M.mem x W}) (hNExt : Extensional (rt_model_l W nx))
    {d} (η : Env M d) (W_t B_t t_t : Term d)
    (hWt : W_t.eval η = W) {B t : M.Domain} (hBW : M.mem B W) (htW : M.mem t W)
    (hBt : B_t.eval η = B) (htt : t_t.eval η = t) :
    Formula.satisfies η (rt_name_rel_m W_t B_t t_t) ↔
      Name_d (rt_model_l W nx) ⟨B, hBW⟩ ⟨t, htW⟩ := by
  let N := rt_model_l W nx
  let ρN : Env N 2 := ⟨fun i => match i.1 with | 0 => ⟨B, hBW⟩ | _ => ⟨t, htW⟩, fun _ => ⟨B, hBW⟩⟩
  dsimp only [rt_name_rel_m]
  have hRel := sc_relative_sat_l (M := M) (C := W) hW nx (name_m (.bound 0) (.bound 1))
    (name_m_freeClosed _ _ rfl rfl) ρN η W_t (Surface.sp_cons B_t (Surface.sp_cons t_t (Surface.sp_nil_m d)))
    hWt (fun ⟨k, _⟩ => by match k with | 0 => exact hBt | 1 => exact htt)
  refine hRel.trans ?_
  rw [name_sat_l N hNExt ρN (.bound 0) (.bound 1)]
  rfl

/-- 在满足 `ZF` 的传递子模型 `rt_model_l W nx` 上，`Name_d` 对所有 `t ∈ W` 绝对。 -/
theorem rt_name_iff_l {M : Structure.{u}} (hZF : M.Models ZF) {W : M.Domain}
    (hW : M.TransitiveSet W) (nx : Nonempty {x // M.mem x W})
    (hWZF : (rt_model_l W nx).Models ZF) {B t : (rt_model_l W nx).Domain} :
    Name_d M B.val t.val ↔ Name_d (rt_model_l W nx) B t := by
  let N := rt_model_l W nx
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  constructor
  · intro htM
    let ρ : Env M 2 := (⟨fun _ => W, fun _ => W⟩ : Env M 1).push B.val
    let φ : UnarySchema 2 := {
      code := closedₛ[⟨rt_q_name_closed_l rfl rfl rfl,
        (Formula.forallMem_freeClosed _ _).mpr ⟨rfl, rt_q_name_closed_l rfl rfl rfl⟩,
        (Formula.forallMem_freeClosed _ _).mpr ⟨rfl,
          (Formula.forallMem_freeClosed _ _).mpr ⟨rfl, rt_q_name_closed_l rfl rfl rfl⟩⟩⟩] .conj (rt_q_name_m .newest (.bound 2) (.bound 1))
        (.conj (Formula.forallMem .newest (rt_q_name_m .newest (.bound 3) (.bound 2)))
          (Formula.forallMem .newest (Formula.forallMem .newest
            (rt_q_name_m .newest (.bound 4) (.bound 3))))) }
    have hQsat {d} (η : Env M d) (x_t W_t B_t : Term d) (hxW : W_t.eval η = W) (hxB : B_t.eval η = B.val) :
        Formula.satisfies η (rt_q_name_m x_t W_t B_t) ↔
          M.mem (x_t.eval η) W → Name_d M B.val (x_t.eval η) →
            ∃ hmem : M.mem (x_t.eval η) W, Name_d N B ⟨x_t.eval η, hmem⟩ := by
      simp only [rt_q_name_m, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff,
        name_sat_l M hZF.1, hxW, hxB]
      constructor
      · intro h hx hn
        refine ⟨hx, (rt_name_rel_sat_l hW nx hWZF.1 η W_t B_t x_t hxW B.property hx hxB rfl).mp (h hx hn)⟩
      · intro h hx hn
        exact (rt_name_rel_sat_l hW nx hWZF.1 η W_t B_t x_t hxW B.property hx hxB rfl).mpr (h hx hn).2
    have hφ x : φ.denote ρ x ↔
        (M.mem x W → Name_d M B.val x → ∃ h : M.mem x W, Name_d N B ⟨x, h⟩) ∧
        (∀ w, M.mem w x → M.mem w W → Name_d M B.val w → ∃ h : M.mem w W, Name_d N B ⟨w, h⟩) ∧
        (∀ w, M.mem w x → ∀ a, M.mem a w → M.mem a W → Name_d M B.val a → ∃ h : M.mem a W, Name_d N B ⟨a, h⟩) := by
      simp only [schema_eval, φ]
      rw [Formula.satisfies_conj_iff, Formula.satisfies_conj_iff,
        hQsat (ρ.push x) .newest (.bound 2) (.bound 1) rfl rfl]
      refine and_congr Iff.rfl (and_congr ?_ ?_)
      · rw [Formula.satisfies_forallMem_iff]
        refine forall_congr' fun w => imp_congr_right fun _ => ?_
        exact hQsat ((ρ.push x).push w) .newest (.bound 3) (.bound 2) rfl rfl
      · rw [Formula.satisfies_forallMem_iff]
        refine forall_congr' fun w => imp_congr_right fun _ => ?_
        rw [Formula.satisfies_forallMem_iff]
        refine forall_congr' fun a => imp_congr_right fun _ => ?_
        exact hQsat (((ρ.push x).push w).push a) .newest (.bound 4) (.bound 3) rfl rfl
    have hAll := ZF.mem_ind_l M hZF I φ ρ (fun x ih => (hφ x).mpr (by
      refine ⟨fun hxW hxName => ⟨hxW, ?_⟩,
        fun w hwx => ((hφ w).mp (ih w hwx)).1,
        fun w hwx a haw => ((hφ w).mp (ih w hwx)).2.1 a haw⟩
      let xN : N.Domain := ⟨x, hxW⟩
      obtain_dep ⟨S_M, hxSM, hSuppM⟩ := hxName
      let ρC : Env N 1 := ⟨fun _ => B, fun _ => B⟩
      let ψC : BinarySchema 1 := {
        code := closedₛ[⟨kpair_m_freeClosed _ _ _ rfl rfl rfl, nset_mem_closed _ _ rfl rfl,
          nset_mem_closed _ _ rfl rfl, supp_m_freeClosed _ _ rfl rfl⟩] .existsE (.existsE (.conj (kpair_m (.bound 3) (.bound 1) .newest)
          (.conj (.mem .newest (.bound 4)) (.conj (.mem (.bound 1) (.bound 2)) (supp_m (.bound 4) (.bound 2)))))) }
      have hψC pN S_p : ψC.denote ρC pN S_p ↔
          ∃ aN bN, KPair_d N pN aN bN ∧ N.mem bN B ∧ N.mem aN S_p ∧ Supp_d N B S_p := by
        simp only [schema_eval, ψC, ρC, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
          kpair_sat_l N hWZF.1, Formula.satisfies_mem_iff, supp_sat_l N hWZF.1,
          Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
          Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push, nset_eval_const]
      obtain ⟨C_N, hCN⟩ := ZF.collection_exists_d hWZF ψC ρC xN (fun pN hpN => by
        obtain_dep ⟨s, b, hKp, hsSM, hbB⟩ := hSuppM x hxSM pN.val hpN
        have hspW : M.mem s W ∧ M.mem b W := trans_kpair_l hW pN.property hKp
        obtain_dep ⟨u, hup, hsu⟩ := (kpair_union_l M hKp s).mpr (Or.inl rfl)
        obtain_dep ⟨hsW', hsN⟩ := ((hφ pN.val).mp (ih pN.val hpN)).2.2 u hup s hsu hspW.1 ⟨S_M, hsSM, hSuppM⟩
        obtain_dep ⟨S_p, hsSp, hSuppSp⟩ := hsN
        exact ⟨S_p, (hψC pN S_p).mpr ⟨⟨s, hsW'⟩, ⟨b, hspW.2⟩,
          (rt_kpair_iff_l hW nx pN ⟨s, hsW'⟩ ⟨b, hspW.2⟩).mpr hKp, hbB, hsSp, hSuppSp⟩⟩)
      let ψS : UnarySchema 1 := {
        code := closedₛ[supp_m_freeClosed _ _ rfl rfl] supp_m (.bound 1) .newest }
      obtain_dep ⟨C'_N, hC'N⟩ := ZF.separation_exists_d hWZF ψS ρC C_N
      have hC'spec S_p : N.mem S_p C'_N ↔ N.mem S_p C_N ∧ Supp_d N B S_p :=
        (hC'N S_p).trans (and_congr_right fun _ => by
          simp only [schema_eval, ψS, ρC]
          rw [supp_sat_l N hWZF.1 (ρC.push S_p) (.bound 1) .newest]
          rfl)
      obtain_dep ⟨U_N, hUN⟩ := KP.exists_union (ZF.modelsKP hWZF) C'_N
      obtain_dep ⟨S_fin, hSfin⟩ := KP.exists_insert (ZF.modelsKP hWZF) U_N xN
      refine ⟨S_fin, (hSfin xN).mpr (Or.inr rfl), fun u huFin q hqu => ?_⟩
      rcases (hSfin u).mp huFin with huU | rfl
      · obtain_dep ⟨S_p, hSpC', huSp⟩ := (hUN u).mp huU
        obtain_dep ⟨_, hSuppSp⟩ := (hC'spec S_p).mp hSpC'
        obtain_dep ⟨aN, bN, hKp, haSp, hbB⟩ := hSuppSp u huSp q hqu
        exact ⟨aN, bN, hKp, (hSfin aN).mpr (Or.inl ((hUN aN).mpr ⟨S_p, hSpC', haSp⟩)), hbB⟩
      · obtain_dep ⟨S_p, hSpC, hWit⟩ := hCN q hqu
        obtain_dep ⟨aN, bN, hKp, hbB, haSp, hSuppSp⟩ := (hψC q S_p).mp hWit
        exact ⟨aN, bN, hKp, (hSfin aN).mpr (Or.inl ((hUN aN).mpr ⟨S_p, (hC'spec S_p).mpr ⟨hSpC, hSuppSp⟩, haSp⟩)), hbB⟩)) t.val
    exact (((hφ t.val).mp hAll).1 t.property htM).2
  · rintro ⟨S_N, htSN, hSuppN⟩
    refine ⟨S_N.val, htSN, fun u huSN p hpu => ?_⟩
    have huW : M.mem u W := hW S_N.val S_N.property u huSN
    have hpW : M.mem p W := hW u huW p hpu
    obtain_dep ⟨aN, bN, hKp, haSN, hbB⟩ := hSuppN ⟨u, huW⟩ huSN ⟨p, hpW⟩ hpu
    exact ⟨aN.val, bN.val, (rt_kpair_iff_l hW nx ⟨p, hpW⟩ aN bN).mp hKp, haSN, hbB⟩

/-- 在满足 `ZF` 的传递子模型 `rt_model_l W nx` 上，`Check_d` 对所有 `b, x, t ∈ W` 绝对。 -/
theorem rt_check_iff_l {M : Structure.{u}} (hZF : M.Models ZF) {W : M.Domain}
    (hW : M.TransitiveSet W) (nx : Nonempty {x // M.mem x W})
    (hWZF : (rt_model_l W nx).Models ZF) {b x t : (rt_model_l W nx).Domain} :
    Check_d M b.val x.val t.val ↔ Check_d (rt_model_l W nx) b x t := by
  let N := rt_model_l W nx
  let IN := kpair_interpretation_l N hWZF.1 (KP.exists_pair (ZF.modelsKP hWZF))
  have down {b' x' t' : N.Domain} : Check_d N b' x' t' → Check_d M b'.val x'.val t'.val := by
    rintro ⟨F, ⟨hFKp, hFStep⟩, hxF⟩
    refine ⟨F.val, ⟨fun p hpF => ?_, fun u s hus => ?_⟩, (rt_entry_iff_l hW nx x' t' F).mp hxF⟩
    · have hpW := hW F.val F.property p hpF
      obtain_dep ⟨y, s, hKp⟩ := hFKp ⟨p, hpW⟩ hpF
      exact ⟨y.val, s.val, (rt_kpair_iff_l hW nx ⟨p, hpW⟩ y s).mp hKp⟩
    · have husW := trans_entry_l hW F.property hus
      obtain_dep ⟨hMem, hSpec⟩ := hFStep ⟨u, husW.1⟩ ⟨s, husW.2⟩
        ((rt_entry_iff_l hW nx ⟨u, husW.1⟩ ⟨s, husW.2⟩ F).mpr hus)
      refine ⟨fun y hyu => let yN : N.Domain := ⟨y, hW u husW.1 y hyu⟩
        let ⟨v, hv⟩ := hMem yN hyu; ⟨v.val, (rt_entry_iff_l hW nx yN v F).mp hv⟩,
        fun p => ⟨fun hp => ?_, ?_⟩⟩
      · have hpW := hW s husW.2 p hp
        obtain_dep ⟨yN, vN, hyu, hvF, hKp⟩ := (hSpec ⟨p, hpW⟩).mp hp
        exact ⟨yN.val, vN.val, hyu, (rt_entry_iff_l hW nx yN vN F).mp hvF,
          (rt_kpair_iff_l hW nx ⟨p, hpW⟩ vN b').mp hKp⟩
      · rintro ⟨y, v, hyu, hvF, hKp⟩
        let yN : N.Domain := ⟨y, hW u husW.1 y hyu⟩
        let vN : N.Domain := ⟨v, (trans_entry_l hW F.property hvF).2⟩
        obtain_dep ⟨pN, hCpN⟩ := IN.total vN b'
        have hKpN := (rt_kpair_iff_l hW nx pN vN b').mp ((nset_kpair_iff_l hWZF.1 IN pN vN b').mp hCpN)
        have hpEq := kpair_unique_l M hZF.1 hKp hKpN
        exact hpEq ▸ (hSpec pN).mpr ⟨yN, vN, hyu, (rt_entry_iff_l hW nx yN vN F).mpr hvF,
          (rt_kpair_iff_l hW nx pN vN b').mpr hKpN⟩
  refine ⟨fun h => ?_, down⟩
  obtain_dep ⟨B_b, hBb⟩ := KP.exists_singleton (ZF.modelsKP hWZF) b
  obtain_dep ⟨t', ht', _, _⟩ := zf_check_l N hWZF ((hBb b).mpr rfl) x
  have ht'M := down ht'
  have hEq : t = t' := Subtype.ext (check_unique_l M hZF.1 (check_ind_l M hZF) b.val x.val t.val t'.val h ht'M)
  exact hEq ▸ ht'

section
variable {M : Structure.{u}}

private set_predicate rt_eq_rel_native_d / rt_eq_rel_m (W_t B_t R_t z_t p_t s_t t_t) in M satisfies rt_eq_rel_shape_l :=
  ⟪lr_rel_anchor_sat_l[⟨(eq_force_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) :
    Formula 1 6), eq_force_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl⟩] (W_t, rowₛ[B_t, R_t, z_t, p_t, s_t, t_t])⟫

end

private theorem rt_eq_rel_closed_l {d} {W_t B_t R_t z_t p_t s_t t_t : Term d}
    (hW : W_t.freeSupport = []) (hB : B_t.freeSupport = []) (hR : R_t.freeSupport = [])
    (hz : z_t.freeSupport = []) (hp : p_t.freeSupport = []) (hs : s_t.freeSupport = [])
    (ht : t_t.freeSupport = []) : (rt_eq_rel_m W_t B_t R_t z_t p_t s_t t_t).FreeClosed := by
  dsimp only [rt_eq_rel_m]
  exact lr_rel_closed_l (eq_force_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5))
    (eq_force_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) W_t _ hW (fun ⟨k, _⟩ => by
      match k with
      | 0 => exact hB | 1 => exact hR | 2 => exact hz
      | 3 => exact hp | 4 => exact hs | 5 => exact ht)

section
variable {M : Structure.{u}}

private set_predicate rt_q_eq_native_d / rt_q_eq_m (x_t W_t B_t R_t z_t) in M satisfies rt_q_eq_shape_l :=
  ⟪x_t ∈ W_t → name_sat_l(B_t, x_t) → (∀ x0, x0 ∈ W_t → name_sat_l(B_t, x0) → (∀ x1, x1 ∈ B_t →
    eq_force_sat_l(B_t, R_t, z_t, x1, x_t, x0) → rt_eq_rel_shape_l(W_t, B_t, R_t, z_t, x1, x_t, x0)))⟫

end

private theorem rt_q_eq_closed_l {d} {x_t W_t B_t R_t z_t : Term d}
    (hx : x_t.freeSupport = []) (hW : W_t.freeSupport = []) (hB : B_t.freeSupport = [])
    (hR : R_t.freeSupport = []) (hz : z_t.freeSupport = []) :
    (rt_q_eq_m x_t W_t B_t R_t z_t).FreeClosed := by
  have hx1 : x_t.weaken.freeSupport = [] := by simp [hx]
  have hW1 : W_t.weaken.freeSupport = [] := by simp [hW]
  have hB1 : B_t.weaken.freeSupport = [] := by simp [hB]
  have hR1 : R_t.weaken.freeSupport = [] := by simp [hR]
  have hz1 : z_t.weaken.freeSupport = [] := by simp [hz]
  have hx2 : x_t.weaken.weaken.freeSupport = [] := by simp [hx1]
  have hW2 : W_t.weaken.weaken.freeSupport = [] := by simp [hW1]
  have hB2 : B_t.weaken.weaken.freeSupport = [] := by simp [hB1]
  have hR2 : R_t.weaken.weaken.freeSupport = [] := by simp [hR1]
  have hz2 : z_t.weaken.weaken.freeSupport = [] := by simp [hz1]
  exact ⟨nset_mem_closed _ _ hx hW, name_m_freeClosed _ _ hB hx,
    ⟨nset_mem_closed _ _ rfl hW1, name_m_freeClosed _ _ hB1 rfl,
      ⟨nset_mem_closed _ _ rfl hB2, eq_force_m_freeClosed _ _ _ _ _ _ hB2 hR2 hz2 rfl hx2 rfl,
        rt_eq_rel_closed_l hW2 hB2 hR2 hz2 rfl hx2 rfl⟩⟩⟩

private theorem rt_eq_rel_sat_l {M : Structure.{u}} {W : M.Domain} (hW : M.TransitiveSet W)
    (nx : Nonempty {x // M.mem x W}) (hNExt : Extensional (rt_model_l W nx))
    {d} (η : Env M d) (W_t B_t R_t z_t p_t s_t t_t : Term d)
    (hWt : W_t.eval η = W) {B R z p s t : M.Domain}
    (hBW : M.mem B W) (hRW : M.mem R W) (hzW : M.mem z W)
    (hpW : M.mem p W) (hsW : M.mem s W) (htW : M.mem t W)
    (hBt : B_t.eval η = B) (hRt : R_t.eval η = R) (hzt : z_t.eval η = z)
    (hpt : p_t.eval η = p) (hst : s_t.eval η = s) (htt : t_t.eval η = t) :
    Formula.satisfies η (rt_eq_rel_m W_t B_t R_t z_t p_t s_t t_t) ↔
      Eq_force_d (rt_model_l W nx) ⟨B, hBW⟩ ⟨R, hRW⟩ ⟨z, hzW⟩ ⟨p, hpW⟩ ⟨s, hsW⟩ ⟨t, htW⟩ := by
  let N := rt_model_l W nx
  let ρN : Env N 6 := ⟨fun i => match i.1 with
    | 0 => ⟨B, hBW⟩ | 1 => ⟨R, hRW⟩ | 2 => ⟨z, hzW⟩ | 3 => ⟨p, hpW⟩
    | 4 => ⟨s, hsW⟩ | _ => ⟨t, htW⟩, fun _ => ⟨B, hBW⟩⟩
  dsimp only [rt_eq_rel_m]
  have hRel := sc_relative_sat_l (M := M) (C := W) hW nx
    (eq_force_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5))
    (eq_force_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) ρN η W_t
    (Surface.sp_cons B_t (Surface.sp_cons R_t (Surface.sp_cons z_t (Surface.sp_cons p_t (Surface.sp_cons s_t (Surface.sp_cons t_t (Surface.sp_nil_m d)))))))
    hWt (fun ⟨k, _⟩ => by match k with
      | 0 => exact hBt | 1 => exact hRt | 2 => exact hzt
      | 3 => exact hpt | 4 => exact hst | 5 => exact htt)
  refine hRel.trans ?_
  rw [eq_force_sat_l N hNExt ρN (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)]
  rfl

/-- 在满足 `ZF` 的传递子模型 `rt_model_l W nx` 上，`Eq_force_d` 对 `B`-名称绝对。 -/
theorem rt_eq_force_iff_l {M : Structure.{u}} (hZF : M.Models ZF) {W : M.Domain}
    (hW : M.TransitiveSet W) (nx : Nonempty {x // M.mem x W})
    (hWZF : (rt_model_l W nx).Models ZF) {B R z p s t : (rt_model_l W nx).Domain}
    (hsM : Name_d M B.val s.val) (htM : Name_d M B.val t.val) :
    Eq_force_d M B.val R.val z.val p.val s.val t.val ↔ Eq_force_d (rt_model_l W nx) B R z p s t := by
  let N := rt_model_l W nx
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  have down : Eq_force_d N B R z p s t → Eq_force_d M B.val R.val z.val p.val s.val t.val := by
    rintro ⟨hpB, F_N, hBisimN, qN, hTqN, hqFN⟩
    have hRelIff (F' : N.Domain) (p' s' t' : N.Domain) :
        Rel_d N F' p' s' t' ↔ Rel_d M F'.val p'.val s'.val t'.val := by
      constructor
      · rintro ⟨q, ⟨a, ha, hq⟩, hqF⟩
        exact ⟨q.val, ⟨a.val, (rt_kpair_iff_l hW nx a s' t').mp ha,
          (rt_kpair_iff_l hW nx q p' a).mp hq⟩, hqF⟩
      · rintro ⟨q, ⟨a, ha, hq⟩, hqF⟩
        have hqW := hW F'.val F'.property q hqF
        have hpaW := trans_kpair_l hW hqW hq
        exact ⟨⟨q, hqW⟩, ⟨⟨a, hpaW.2⟩, (rt_kpair_iff_l hW nx ⟨a, hpaW.2⟩ s' t').mpr ha,
          (rt_kpair_iff_l hW nx ⟨q, hqW⟩ p' ⟨a, hpaW.2⟩).mpr hq⟩, hqF⟩
    have hMatchDown (k : Bool) {p' s' t' : N.Domain}
        (hM' : Match_d N k B R z F_N p' s' t') :
        Match_d M k B.val R.val z.val F_N.val p'.val s'.val t'.val := by
      intro a b hab q hqp hqb
      have habW := trans_entry_l hW s'.property hab
      have hqW := hW B.val B.property q hqp.1
      obtain_dep ⟨rN, dN, cN, hrq, hdc, hrc, hRel⟩ := hM' ⟨a, habW.1⟩ ⟨b, habW.2⟩
        ((rt_entry_iff_l hW nx ⟨a, habW.1⟩ ⟨b, habW.2⟩ s').mpr hab) ⟨q, hqW⟩
        ((rt_below_iff_l hW nx B R z ⟨q, hqW⟩ p').mpr hqp)
        ((rt_entry_iff_l hW nx ⟨q, hqW⟩ ⟨b, habW.2⟩ R).mpr hqb)
      refine_pack ⟨rN.val, dN.val, cN.val,
        (rt_below_iff_l hW nx B R z rN ⟨q, hqW⟩).mp hrq,
        (rt_entry_iff_l hW nx dN cN t').mp hdc,
        (rt_entry_iff_l hW nx rN cN R).mp hrc, ?_⟩
      cases k
      · exact (hRelIff F_N rN ⟨a, habW.1⟩ dN).mp hRel
      · exact (hRelIff F_N rN dN ⟨a, habW.1⟩).mp hRel
    refine ⟨hpB, F_N.val, ?_, (hRelIff F_N p s t).mp ⟨qN, hTqN, hqFN⟩⟩
    intro v a b hvab
    obtain_dep ⟨w, ⟨u, hu, hw⟩, hwF⟩ := hvab
    have hwW := hW F_N.val F_N.property w hwF
    have hvuW := trans_kpair_l hW hwW hw
    have habW := trans_kpair_l hW hvuW.2 hu
    have hBis := hBisimN ⟨v, hvuW.1⟩ ⟨a, habW.1⟩ ⟨b, habW.2⟩
      ((hRelIff F_N ⟨v, hvuW.1⟩ ⟨a, habW.1⟩ ⟨b, habW.2⟩).mpr ⟨w, ⟨u, hu, hw⟩, hwF⟩)
    exact ⟨hMatchDown false hBis.1, hMatchDown true hBis.2⟩
  refine ⟨fun hEq => ?_, down⟩
  let ρ : Env M 4 := ⟨fun i => match i.1 with | 0 => W | 1 => B.val | 2 => R.val | _ => z.val, fun _ => W⟩
  let φ : UnarySchema 4 := {
    code := closedₛ[⟨rt_q_eq_closed_l rfl rfl rfl rfl rfl,
      (Formula.forallMem_freeClosed _ _).mpr ⟨rfl, rt_q_eq_closed_l rfl rfl rfl rfl rfl⟩,
      (Formula.forallMem_freeClosed _ _).mpr ⟨rfl,
        (Formula.forallMem_freeClosed _ _).mpr ⟨rfl, rt_q_eq_closed_l rfl rfl rfl rfl rfl⟩⟩⟩] .conj (rt_q_eq_m .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4))
      (.conj (Formula.forallMem .newest (rt_q_eq_m .newest (.bound 2) (.bound 3) (.bound 4) (.bound 5)))
        (Formula.forallMem .newest (Formula.forallMem .newest
          (rt_q_eq_m .newest (.bound 3) (.bound 4) (.bound 5) (.bound 6))))) }
  have hQsat {d} (η : Env M d) (x_t W_t B_t R_t z_t : Term d)
      (hWt : W_t.eval η = W) (hBt : B_t.eval η = B.val)
      (hRt : R_t.eval η = R.val) (hzt : z_t.eval η = z.val) :
      Formula.satisfies η (rt_q_eq_m x_t W_t B_t R_t z_t) ↔
        M.mem (x_t.eval η) W → Name_d M B.val (x_t.eval η) →
          ∀ y, M.mem y W → Name_d M B.val y → ∀ q, M.mem q B.val →
            Eq_force_d M B.val R.val z.val q (x_t.eval η) y →
              ∃ (hxW : M.mem (x_t.eval η) W) (hyW : M.mem y W) (hqW : M.mem q W),
                Eq_force_d N B R z ⟨q, hqW⟩ ⟨x_t.eval η, hxW⟩ ⟨y, hyW⟩ := by
    simp only [rt_q_eq_m, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_forall_iff, name_sat_l M hZF.1, eq_force_sat_l M hZF.1,
      Definitional.Term.eval_weaken, Definitional.Term.eval_newest,
      hWt, hBt, hRt, hzt]
    constructor
    · intro h hxW hxN y hyW hyN q hqB hqEq
      have hqW := hW B.val B.property q hqB
      refine ⟨hxW, hyW, hqW, (rt_eq_rel_sat_l hW nx hWZF.1 ((η.push y).push q)
        W_t.weaken.weaken B_t.weaken.weaken R_t.weaken.weaken z_t.weaken.weaken
        .newest x_t.weaken.weaken (.bound 1) (by simp [hWt])
        B.property R.property z.property hqW hxW hyW
        (by simp [hBt]) (by simp [hRt]) (by simp [hzt]) rfl (by simp) rfl).mp
          (h hxW hxN y hyW hyN q hqB hqEq)⟩
    · intro h hxW hxN y hyW hyN q hqB hqEq
      obtain_dep ⟨_, _, hqW, hN⟩ := h hxW hxN y hyW hyN q hqB hqEq
      exact (rt_eq_rel_sat_l hW nx hWZF.1 ((η.push y).push q)
        W_t.weaken.weaken B_t.weaken.weaken R_t.weaken.weaken z_t.weaken.weaken
        .newest x_t.weaken.weaken (.bound 1) (by simp [hWt])
        B.property R.property z.property hqW hxW hyW
        (by simp [hBt]) (by simp [hRt]) (by simp [hzt]) rfl (by simp) rfl).mpr hN
  have hφ x : φ.denote ρ x ↔
      (M.mem x W → Name_d M B.val x → ∀ y, M.mem y W → Name_d M B.val y →
        ∀ q, M.mem q B.val → Eq_force_d M B.val R.val z.val q x y →
          ∃ hxW hyW hqW, Eq_force_d N B R z ⟨q, hqW⟩ ⟨x, hxW⟩ ⟨y, hyW⟩) ∧
      (∀ w, M.mem w x → M.mem w W → Name_d M B.val w → ∀ y, M.mem y W → Name_d M B.val y →
        ∀ q, M.mem q B.val → Eq_force_d M B.val R.val z.val q w y →
          ∃ hwW hyW hqW, Eq_force_d N B R z ⟨q, hqW⟩ ⟨w, hwW⟩ ⟨y, hyW⟩) ∧
      (∀ w, M.mem w x → ∀ a, M.mem a w → M.mem a W → Name_d M B.val a → ∀ y, M.mem y W → Name_d M B.val y →
        ∀ q, M.mem q B.val → Eq_force_d M B.val R.val z.val q a y →
          ∃ haW hyW hqW, Eq_force_d N B R z ⟨q, hqW⟩ ⟨a, haW⟩ ⟨y, hyW⟩) := by
    simp only [schema_eval, φ]
    rw [Formula.satisfies_conj_iff, Formula.satisfies_conj_iff,
      hQsat (ρ.push x) .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4) rfl rfl rfl rfl]
    refine and_congr Iff.rfl (and_congr ?_ ?_)
    · rw [Formula.satisfies_forallMem_iff]
      refine forall_congr' fun w => imp_congr_right fun _ => ?_
      exact hQsat ((ρ.push x).push w) .newest (.bound 2) (.bound 3) (.bound 4) (.bound 5) rfl rfl rfl rfl
    · rw [Formula.satisfies_forallMem_iff]
      refine forall_congr' fun w => imp_congr_right fun _ => ?_
      rw [Formula.satisfies_forallMem_iff]
      refine forall_congr' fun a => imp_congr_right fun _ => ?_
      exact hQsat (((ρ.push x).push w).push a) .newest (.bound 3) (.bound 4) (.bound 5) (.bound 6) rfl rfl rfl rfl
  have hAll := ZF.mem_ind_l M hZF I φ ρ (fun x ih => (hφ x).mpr (by
    refine ⟨fun hxW hxM y hyW hyM q hqB hqEq => ⟨hxW, hyW, hW B.val B.property q hqB, ?_⟩,
      fun w hwx => ((hφ w).mp (ih w hwx)).1,
      fun w hwx a haw => ((hφ w).mp (ih w hwx)).2.1 a haw⟩
    let xN : N.Domain := ⟨x, hxW⟩
    let yN : N.Domain := ⟨y, hyW⟩
    let qN : N.Domain := ⟨q, hW B.val B.property q hqB⟩
    have hxN := (rt_name_iff_l hZF hW nx hWZF (B := B) (t := xN)).mp hxM
    have hyN := (rt_name_iff_l hZF hW nx hWZF (B := B) (t := yN)).mp hyM
    obtain_dep ⟨_, hMF, hMT⟩ := (eq_force_unfold_l M hZF hxM hyM).mp hqEq
    refine (eq_force_unfold_l N hWZF hxN hyN).mpr ⟨hqB, ?_, ?_⟩
    · intro aN bN hab rN hrN hrbN
      have habM := (rt_entry_iff_l hW nx aN bN xN).mp hab
      have hrM := (rt_below_iff_l hW nx B R z rN qN).mp hrN
      have hrbM := (rt_entry_iff_l hW nx rN bN R).mp hrbN
      obtain_dep ⟨r', d', c', hr'r, hdc, hr'c, hrad⟩ := hMF aN.val bN.val habM rN.val hrM hrbM
      have hr'W := hW B.val B.property r' hr'r.1
      have hdcW := trans_entry_l hW hyW hdc
      have haName := (name_entry_l M hxM habM).1
      have hdName := (name_entry_l M hyM hdc).1
      obtain_dep ⟨w, hKw, hwx⟩ := habM
      obtain_dep ⟨u, huw, hau⟩ := (kpair_union_l M hKw aN.val).mpr (Or.inl rfl)
      obtain_dep ⟨_, _, _, hEqN⟩ := ((hφ w).mp (ih w hwx)).2.2 u huw aN.val hau
        aN.property haName d' hdcW.1 hdName r' hr'r.1 hrad
      exact_pack ⟨⟨r', hr'W⟩, ⟨d', hdcW.1⟩, ⟨c', hdcW.2⟩,
        (rt_below_iff_l hW nx B R z ⟨r', hr'W⟩ rN).mpr hr'r,
        (rt_entry_iff_l hW nx ⟨d', hdcW.1⟩ ⟨c', hdcW.2⟩ yN).mpr hdc,
        (rt_entry_iff_l hW nx ⟨r', hr'W⟩ ⟨c', hdcW.2⟩ R).mpr hr'c, hEqN⟩
    · intro dN cN hdc rN hrN hrcN
      have hdcM := (rt_entry_iff_l hW nx dN cN yN).mp hdc
      have hrM := (rt_below_iff_l hW nx B R z rN qN).mp hrN
      have hrcM := (rt_entry_iff_l hW nx rN cN R).mp hrcN
      obtain_dep ⟨r', a', b', hr'r, hab', hr'b, hrad⟩ := hMT dN.val cN.val hdcM rN.val hrM hrcM
      have hr'W := hW B.val B.property r' hr'r.1
      have habW := trans_entry_l hW hxW hab'
      have haName := (name_entry_l M hxM hab').1
      obtain_dep ⟨w, hKw, hwx⟩ := hab'
      obtain_dep ⟨u, huw, hau⟩ := (kpair_union_l M hKw a').mpr (Or.inl rfl)
      obtain_dep ⟨_, _, _, hEqN⟩ := ((hφ w).mp (ih w hwx)).2.2 u huw a' hau
        habW.1 haName dN.val dN.property (name_entry_l M hyM hdcM).1 r' hr'r.1 hrad
      exact_pack ⟨⟨r', hr'W⟩, ⟨a', habW.1⟩, ⟨b', habW.2⟩,
        (rt_below_iff_l hW nx B R z ⟨r', hr'W⟩ rN).mpr hr'r,
        (rt_entry_iff_l hW nx ⟨a', habW.1⟩ ⟨b', habW.2⟩ xN).mpr ⟨w, hKw, hwx⟩,
        (rt_entry_iff_l hW nx ⟨r', hr'W⟩ ⟨b', habW.2⟩ R).mpr hr'b, hEqN⟩)) s.val
  obtain_dep ⟨_, _, _, hN⟩ := ((hφ s.val).mp hAll).1 s.property hsM t.val t.property htM p.val hEq.1 hEq
  exact hN

/-- 在满足 `ZF` 的传递子模型 `rt_model_l W nx` 上，`Mem_force_d` 对 `B`-名称绝对。 -/
theorem rt_mem_force_iff_l {M : Structure.{u}} (hZF : M.Models ZF) {W : M.Domain}
    (hW : M.TransitiveSet W) (nx : Nonempty {x // M.mem x W})
    (hWZF : (rt_model_l W nx).Models ZF) {B R z p s t : (rt_model_l W nx).Domain}
    (hsM : Name_d M B.val s.val) (htM : Name_d M B.val t.val) :
    Mem_force_d M B.val R.val z.val p.val s.val t.val ↔ Mem_force_d (rt_model_l W nx) B R z p s t := by
  let N := rt_model_l W nx
  constructor
  · rintro ⟨hpB, hM⟩
    refine ⟨hpB, fun qN hqpN => ?_⟩
    obtain_dep ⟨r, a, b, hrq, hab, hrb, hrsa⟩ := hM qN.val ((rt_below_iff_l hW nx B R z qN p).mp hqpN)
    have hrW := hW B.val B.property r hrq.1
    have habW := trans_entry_l hW t.property hab
    have haM := (name_entry_l M htM hab).1
    exact_pack ⟨⟨r, hrW⟩, ⟨a, habW.1⟩, ⟨b, habW.2⟩,
      (rt_below_iff_l hW nx B R z ⟨r, hrW⟩ qN).mpr hrq,
      (rt_entry_iff_l hW nx ⟨a, habW.1⟩ ⟨b, habW.2⟩ t).mpr hab,
      (rt_entry_iff_l hW nx ⟨r, hrW⟩ ⟨b, habW.2⟩ R).mpr hrb,
      (rt_eq_force_iff_l hZF hW nx hWZF hsM haM).mp hrsa⟩
  · rintro ⟨hpB, hN⟩
    refine ⟨hpB, fun q hqp => ?_⟩
    have hqW := hW B.val B.property q hqp.1
    obtain_dep ⟨rN, aN, bN, hrqN, habN, hrbN, hrsaN⟩ := hN ⟨q, hqW⟩
      ((rt_below_iff_l hW nx B R z ⟨q, hqW⟩ p).mpr hqp)
    have habM := (rt_entry_iff_l hW nx aN bN t).mp habN
    have haM := (name_entry_l M htM habM).1
    exact_pack ⟨rN.val, aN.val, bN.val, (rt_below_iff_l hW nx B R z rN ⟨q, hqW⟩).mp hrqN, habM,
      (rt_entry_iff_l hW nx rN bN R).mp hrbN, (rt_eq_force_iff_l hZF hW nx hWZF hsM haM).mpr hrsaN⟩

/-- 传递 `ZF` 子模型 `rt_model_l W nx` 上受限制泛型扩张到母扩张 `M[G]` 的自然初等嵌入：
    精确保 `∈`、满入所有成员，且像恰好为 `Ng_mem_d M B R z G W`。 -/
theorem rt_extension_embed_l {M : Structure.{u}} (hZF : M.Models ZF)
    {B R z : M.Domain} (O : Cond_order_d M B R z) {G : M.Domain → Prop} (hG : Generic_d M B R z G)
    {W : M.Domain} (hW : M.TransitiveSet W) (nx : Nonempty {x // M.mem x W})
    (hWZF : (rt_model_l W nx).Models ZF) (hBW : M.mem B W) (hRW : M.mem R W) (hzW : M.mem z W) :
    let N := rt_model_l W nx
    let G_N : N.Domain → Prop := fun q => G q.val
    let B_N : N.Domain := ⟨B, hBW⟩
    let R_N : N.Domain := ⟨R, hRW⟩
    let z_N : N.Domain := ⟨z, hzW⟩
    let E_M := extension_l M hZF B R z G
    let E_N := extension_l N hWZF B_N R_N z_N G_N
    Cond_order_d N B_N R_N z_N ∧
    Generic_d N B_N R_N z_N G_N ∧
    ∃ ι : E_N.Domain → E_M.Domain,
      Function.Injective ι ∧
      (∀ x y : E_N.Domain, E_N.mem x y ↔ E_M.mem (ι x) (ι y)) ∧
      (∀ a : E_N.Domain, ∀ y : E_M.Domain, E_M.mem y (ι a) ↔ ∃ x : E_N.Domain, E_N.mem x a ∧ ι x = y) ∧
      (∀ y : E_M.Domain, (∃ x : E_N.Domain, ι x = y) ↔ Ng_mem_d M B R z G W y) ∧
      (∀ (t : N.Domain) (x_N : E_N.Domain) (x_M : E_M.Domain),
        Qval_d N B_N R_N z_N G_N t x_N → Qval_d M B R z G t.val x_M → ι x_N = x_M) ∧
      (∀ (t : N.Domain), Name_d M B t.val → ∀ (x_N : E_N.Domain),
        Qval_d N B_N R_N z_N G_N t x_N → Qval_d M B R z G t.val (ι x_N)) := by
  intro N G_N B_N R_N z_N E_M E_N
  have hON : Cond_order_d N B_N R_N z_N := rt_cond_order_l hW nx O
  have hGN : Generic_d N B_N R_N z_N G_N := rt_generic_l hW nx hG
  let ι : E_N.Domain → E_M.Domain :=
    Quot.lift (fun s => Quot.mk (Name_eq_d M B R z G)
      ⟨s.val.val, (rt_name_iff_l hZF hW nx hWZF).mpr s.property⟩) (by
      rintro s t ⟨p, hpG, hpEq⟩
      apply Quot.sound
      have hsM := (rt_name_iff_l hZF hW nx hWZF).mpr s.property
      have htM := (rt_name_iff_l hZF hW nx hWZF).mpr t.property
      exact ⟨p.val, hpG, (rt_eq_force_iff_l hZF hW nx hWZF hsM htM).mpr hpEq⟩)
  have hιQval (t : N.Domain) (htM : Name_d M B t.val) (xN : E_N.Domain)
      (hxN : Qval_d N B_N R_N z_N G_N t xN) : Qval_d M B R z G t.val (ι xN) := by
    obtain ⟨htN, rfl⟩ := hxN
    exact ⟨htM, rfl⟩
  have hιMatch (t : N.Domain) (xN : E_N.Domain) (xM : E_M.Domain)
      (hxN : Qval_d N B_N R_N z_N G_N t xN) (hxM : Qval_d M B R z G t.val xM) : ι xN = xM :=
    qval_unique_l (hιQval t hxM.1 xN hxN) hxM
  refine_pack ⟨hON, hGN, ι, ?_, ?_, ?_, ?_, hιMatch, hιQval⟩
  · intro x y hEq
    obtain_dep ⟨s, _, hsN⟩ := value_name_l (R := R_N) (z := z_N) (U := G_N) x
    obtain_dep ⟨t, _, htN⟩ := value_name_l (R := R_N) (z := z_N) (U := G_N) y
    have hsM := (rt_name_iff_l hZF hW nx hWZF).mpr hsN.1
    have htM := (rt_name_iff_l hZF hW nx hWZF).mpr htN.1
    obtain_dep ⟨p, hpG, hpEq⟩ := (qval_eq_l O hZF hG (hιQval s hsM _ hsN) (hιQval t htM _ htN)).mpr hEq
    have hpW := hW B hBW p hpEq.1
    exact (qval_eq_l hON hWZF hGN hsN htN).mp
      ⟨⟨p, hpW⟩, hpG, (rt_eq_force_iff_l hZF hW nx hWZF hsM htM).mp hpEq⟩
  · intro x y
    obtain_dep ⟨s, _, hsN⟩ := value_name_l (R := R_N) (z := z_N) (U := G_N) x
    obtain_dep ⟨t, _, htN⟩ := value_name_l (R := R_N) (z := z_N) (U := G_N) y
    have hsM := (rt_name_iff_l hZF hW nx hWZF).mpr hsN.1
    have htM := (rt_name_iff_l hZF hW nx hWZF).mpr htN.1
    refine (qval_mem_forcing_l hON hWZF hGN hsN htN).symm.trans ?_
    refine Iff.trans ?_ (qval_mem_forcing_l O hZF hG (hιQval s hsM _ hsN) (hιQval t htM _ htN))
    constructor
    · rintro ⟨p, hpG, hpMem⟩
      exact ⟨p.val, hpG, (rt_mem_force_iff_l hZF hW nx hWZF hsM htM).mpr hpMem⟩
    · rintro ⟨p, hpG, hpMem⟩
      exact ⟨⟨p, hW B hBW p hpMem.1⟩, hpG, (rt_mem_force_iff_l hZF hW nx hWZF hsM htM).mp hpMem⟩
  · intro a y
    constructor
    · intro hy
      obtain_dep ⟨t, _, htN⟩ := value_name_l (R := R_N) (z := z_N) (U := G_N) a
      have htM := (rt_name_iff_l hZF hW nx hWZF).mpr htN.1
      obtain_dep ⟨s, b, hsb, hbG, hsy⟩ := (qval_mem_l O hZF hG (hιQval t htM _ htN)).mp hy
      have hsbW := trans_entry_l hW t.property hsb
      have hsN := (rt_name_iff_l hZF hW nx hWZF (B := B_N) (t := ⟨s, hsbW.1⟩)).mp (name_entry_l M htM hsb).1
      obtain_dep ⟨xN, hxN⟩ := name_value_l (R := R_N) (z := z_N) (U := G_N) hsN
      have hxEq : ι xN = y := qval_unique_l (hιQval ⟨s, hsbW.1⟩ (name_entry_l M htM hsb).1 xN hxN) hsy
      exact ⟨xN, (qval_mem_l hON hWZF hGN htN).mpr
        ⟨⟨s, hsbW.1⟩, ⟨b, hsbW.2⟩, (rt_entry_iff_l hW nx ⟨s, hsbW.1⟩ ⟨b, hsbW.2⟩ t).mpr hsb, hbG, hxN⟩, hxEq⟩
    · rintro ⟨x, hxa, rfl⟩
      obtain_dep ⟨t, _, htN⟩ := value_name_l (R := R_N) (z := z_N) (U := G_N) a
      obtain_dep ⟨s, _, hsN⟩ := value_name_l (R := R_N) (z := z_N) (U := G_N) x
      have hsM := (rt_name_iff_l hZF hW nx hWZF).mpr hsN.1
      have htM := (rt_name_iff_l hZF hW nx hWZF).mpr htN.1
      obtain_dep ⟨pN, hpG, hpMem⟩ := (qval_mem_forcing_l hON hWZF hGN hsN htN).mpr hxa
      exact (qval_mem_forcing_l O hZF hG (hιQval s hsM _ hsN) (hιQval t htM _ htN)).mp
        ⟨pN.val, hpG, (rt_mem_force_iff_l hZF hW nx hWZF hsM htM).mpr hpMem⟩
  · intro y
    constructor
    · rintro ⟨x, rfl⟩
      obtain_dep ⟨t, _, htN⟩ := value_name_l (R := R_N) (z := z_N) (U := G_N) x
      exact ⟨t.val, t.property, hιQval t ((rt_name_iff_l hZF hW nx hWZF).mpr htN.1) _ htN⟩
    · rintro ⟨t, htW, htM⟩
      have htN := (rt_name_iff_l hZF hW nx hWZF (B := B_N) (t := ⟨t, htW⟩)).mp htM.1
      obtain_dep ⟨xN, hxN⟩ := name_value_l (R := R_N) (z := z_N) (U := G_N) htN
      exact ⟨xN, hιMatch ⟨t, htW⟩ xN y hxN htM⟩

end RtForcing

end YesMetaZFC.SetTheory.Pmax.Prep

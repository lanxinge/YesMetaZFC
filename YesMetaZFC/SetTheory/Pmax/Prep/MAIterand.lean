import YesMetaZFC.SetTheory.Card.FiniteFamilySpace
import YesMetaZFC.Model.Forcing.Truth.ClosedReading
import YesMetaZFC.SetTheory.Pmax.Prep.MASyntax
import YesMetaZFC.Model.Forcing.Iteration.Stage.SystemSuccessor
import YesMetaZFC.Model.Forcing.Reflection.Criterion
import YesMetaZFC.Model.Forcing.Check.SupportBound
import YesMetaZFC.SetTheory.PartialFunction
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # `P-MA` 预备强迫的规范检查表、决定条件池与安全后继步

在固定无限基数 `κ` 与 `η`（通常取 `ω₁` 与 `ω₂`）上，构造完全不依赖于后续迭代阶段的四项核心数据：
1. 空基点 `e` 处的检查名称表 `Check_table_d`（`κ ≃ C_chk`）与有序对检查名称表 `Check_pair_d`
   （`κ × κ ≃ P_chk`），以及载体名称 `A_κ = check_e(κ)`；
2. 预先固定的接地决定条件池 `B_dec = Fn(ω, η, C_chk)`，并证明 `B_dec ≈ η`（`b_dec_equinumerous_l`）；
3. 任意漂亮关系编码 `τ : κ × κ → 𝒫(B)` 在阶段 `(B, R)` 上的安全解码 `Ma_dec_rel_d` 与全定义决定步
   `Ma_step_rel_d`：当条件迫使所编码关系构成顶元为 `e` 的 ω-c.c. 预序时取该关系，否则迫使取
   不可区分预序 `check_e(κ × κ)`；
4. 通过可数反射无条件证明：`e ∈ B` 迫使 `(A_κ, T, e)` 同时满足 `preord_m`、`top_m` 与 `ccc_exists_m`。
-/

namespace YesMetaZFC.SetTheory.Pmax.Prep
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
universe u

section CheckTables

variable (M : Structure.{u})

/-- 空集的规范检查名称恰为空集自身，与基点选取无关。 -/
theoremₛ check_empty_l {M : Structure.{u}} (hZF : M.Models ZF) {b e : M.Domain}
    (he : ∀ x, ¬ M.mem x e) : Check_d M b e e := by
  have hI : Mem_ind_d M := check_ind_l M hZF
  letₛ B₀ := ⟪{b}⟫
  obtain_dep ⟨t, ht, _, _⟩ := zf_check_l M hZF ((hB₀ b).mpr rfl) e
  suffices t = e from this ▸ ht
  refine hZF.1.eq_of_same_members _ _ fun p => ⟨fun hp => ?_, fun hp => (he p hp).elim⟩
  obtain_dep ⟨y, _, hy, _⟩ := (check_mem_l M hZF.1 hI ht p).mp hp
  exact (he y hy).elim

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 空基点 `e` 上对 `κ` 中元素的规范检查名称表 `C_chk` 及其索引双射 `G_chk`。 -/
set_predicate Check_table_d[M] / check_table_m[𝒞] (e κ C_chk G_chk) in M using I :=
  ⟪(∀ s, s ∈ C_chk ↔ ∃ ξ, ξ ∈ κ ∧ check_sat_l(e, ξ, s)) ∧
    Formula.satisfies_isBijectionFromTo_iff(G_chk, κ, C_chk) ∧ ∀ ξ' s', Formula.satisfies_orderedPairMem_iff(ξ', s', G_chk) ↔ ξ' ∈ κ ∧
    check_sat_l(e, ξ', s')⟫

end

/-- 任意集合 `X` 的规范检查名称表与其索引双射在 `ZF` 中存在。 -/
theoremₛ check_image_exists_l {M} (hZF) (e X : M.Domain) :
    ∃ C_chk G_chk,
      Check_table_d M (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF)))
        e X C_chk G_chk := by
  let hP := KP.exists_pair (ZF.modelsKP hZF)
  let I := kpair_interpretation_l M hZF.1 hP
  have hI : Mem_ind_d M := check_ind_l M hZF
  letₛ B₀ := ⟪{e}⟫
  obtainₛ (via [zf_check_l M hZF ((hB₀ e).mpr rfl), check_unique_l M hZF.1 hI e])
    C_chk, specC, G_chk, hGFn, specG := ⟪ξ ∈ X ↦ s | Check_d(e, ξ, s)⟫ using I
  refine ⟨C_chk, G_chk, specC, ⟨⟨hGFn, fun ξ₁ ξ₂ s h1 h2 => ?_⟩, fun s hs => ?_⟩, specG⟩
  · balance [check_injective_l, ((specG ξ₁ s).mp h1).2, ((specG ξ₂ s).mp h2).2, hZF.1]
  · obtain_dep ⟨ξ, hξX, hξs⟩ := (specC s).mp hs
    exact ⟨ξ, hξX, (specG ξ s).mpr ⟨hξX, hξs⟩⟩

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 空基点 `e` 上 `κ × κ` 的有序对检查名称表。 -/
set_predicate Check_pair_d[M] / check_pair_m[𝒞] (e κ K_sq P_chk G_pair) in M using I :=
  ⟪Formula.satisfies_isCartesianProduct_iff(K_sq, κ, κ) ∧ Check_table_d(e, K_sq, P_chk, G_pair)⟫

end

theoremₛ check_pair_exists_l {M} (hZF) (e κ : M.Domain) :
    ∃ K_sq P_chk G_pair,
      Check_pair_d M (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF)))
        e κ K_sq P_chk G_pair := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  letₛ K_sq := ⟪κ × κ⟫ using I
  balance via [check_image_exists_l hZF e K_sq]

/-- 对任意空基点名表 `P_chk` 与包含 `e` 的条件集 `B`，任意关系 `T ⊆ P_chk × B` 皆为 `B`-名称。 -/
theoremₛ check_pair_name_pool_l {M} (hZF) {B e P_chk}
    (heB : M.mem e B) (hP : ∀ π, M.mem π P_chk → ∃ x, Check_d M e x π) :
    ∀ T, (∀ v, M.mem v T → ∃ π p, KPair_d M v π p ∧ M.mem π P_chk ∧ M.mem p B) →
      Name_d M B T := by
  letₛ C₀ := ⟪∀ π ∈ P_chk, ∃ S ∈ C₀, π ∈ S ∧ Supp_d(B, S)⟫
  case total =>
    intro π hπ
    balance [check_name_l, check_range_l] via [hP π hπ]
  letₛ 𝒞 := ⟪S ∈ C₀ | Supp_d(B, S)⟫ with spec𝒞
  intro T hT
  letₛ S_T := ⟪(⋃𝒞 as U) ∪ {T}⟫ with hST
  refine ⟨S_T, (hST T).mpr (Or.inr rfl), fun s hs v hv => ?_⟩
  rcases (hST s).mp hs with hsU | rfl
  · obtain_dep ⟨S, hS𝒞, hsS⟩ := (hU s).mp hsU
    obtain_dep ⟨π, p, hvp, hπS, hpB⟩ := ((spec𝒞 S).mp hS𝒞).2 s hsS v hv
    exact ⟨π, p, hvp, (hST π).mpr (Or.inl ((hU π).mpr ⟨S, hS𝒞, hπS⟩)), hpB⟩
  · obtain_dep ⟨π, p, hvp, hπP, hpB⟩ := hT v hv
    obtain_dep ⟨S, hSC₀, hπS, hSupp⟩ := hC₀ π hπP
    exact ⟨π, p, hvp, (hST π).mpr (Or.inl ((hU π).mpr ⟨S, (spec𝒞 S).mpr ⟨hSC₀, hSupp⟩, hπS⟩)), hpB⟩

end CheckTables

section DecidedPool

variable {M : Structure.{u}}

/-- 无限基数 `η` 上任意 `≤ η` 集合的有限子集族大小仍不超过 `η`。 -/
theoremₛ finite_subsets_card_le_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (hZF : M.Models ZF) {ω η X F} (hω : M.IsOmega ω)
    (hη : M.IsInfiniteCardinal I ω η) (hX : M.CardinalLessOrEqual I X η)
    (hF : ∀ S, M.mem S F → M.MemberSubset S X ∧ Finite_d I ω S) :
    M.CardinalLessOrEqual I F η := by
  obtain_dep ⟨B, hB, G, hG⟩ := ZF.finite_family_space_l I hZF hω hη hX
  letₛ J := ⟪F ↪ B⟫ using I via fun S hS => (hB S).mpr (hF S hS)
  balance [ZF.exists_compositionInjection]

/-- 预先固定的接地决定条件池：`B_dec = Fn(ω, η, C_chk)`。 -/
noncomputable def B_dec_d {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (ω η C_chk B_dec : M.Domain) : Prop :=
  ∀ p, M.mem p B_dec ↔ Fn_d I ω η C_chk p

theoremₛ b_dec_exists_l .. (I hZF)
    (ω η C_chk : M.Domain) : ∃ B_dec, B_dec_d I ω η C_chk B_dec := by balance [ZF.fn_set_l]

theoremₛ b_dec_equinumerous_l .. (I hZF) {ω η C_chk B_dec} (hω hη) (hC : M.CardinalLessOrEqual I C_chk η)
    (hCne : ∃ c, M.mem c C_chk) (hB : B_dec_d I ω η C_chk B_dec) :
    M.Equinumerous I B_dec η := by
  obtain ⟨c₀, hc₀⟩ := hCne
  letₛ P_sp := ⟪η × C_chk⟫ using I
  have hP_le : M.CardinalLessOrEqual I P_sp η :=
    ZF.infinite_product_l I hZF hω hη (ZF.exists_inclusionInjection hZF I (fun _ h => h)) hC hP_sp
  have hB_le : M.CardinalLessOrEqual I B_dec η := by
    refine finite_subsets_card_le_l I hZF hω hη hP_le fun p hp => ?_
    have hFn := (hB p).mp hp
    refine ⟨fun a ha => ?_, hFn.2⟩
    obtain_dep ⟨ξ, c, hxc⟩ := hFn.1.1.1 a ha
    have hbd := hFn.1.2 ξ c ⟨a, hxc, ha⟩
    exact (hP_sp a).mpr ⟨ξ, hbd.1, c, hbd.2, hxc⟩
  -- 下界：单元素部分函数 `ξ ↦ {(ξ, c₀)}` 给出 `η ↪ B_dec`
  letₛ e₀ := ⟪∅[M]⟫
  letₛ (point) K_inj := ⟪ξ ∈ η ↦ q ∈ B_dec |
      ∃ a ∈ q, (∀ z ∈ q, z = a) ∧ ⟨ξ, c₀⟩[_] ∈ q⟫ using I with hKFn, hK
  case value =>
    intro ξ hξ
    obtain_dep ⟨a, ha⟩ := I.total ξ c₀
    letₛ q := ⟪{a}⟫
    have hqFin : Finite_d I ω q := ZF.finite_insert_l I hZF hω (ZF.finite_empty_l I hZF hω he₀)
      fun z => (hq z).trans ⟨Or.inr, fun h => h.elim (fun h => (he₀ z h).elim) id⟩
    have hqFn : Fn_d I ω η C_chk q := by
      refine ⟨⟨⟨fun z hz => ⟨ξ, c₀, (hq z).mp hz ▸ ha⟩,
        fun x y₁ y₂ ⟨b₁, hb1, hbq1⟩ ⟨b₂, hb2, hbq2⟩ => ?_⟩, ?_⟩, hqFin⟩
      · have h1 := (hq b₁).mp hbq1; have h2 := (hq b₂).mp hbq2; subst b₁; subst b₂
        exact (I.injective hb1 hb2).2
      · intro x y ⟨b, hb, hbq⟩
        have := (hq b).mp hbq; subst b
        obtain ⟨rfl, rfl⟩ := I.injective hb ha
        exact ⟨hξ, hc₀⟩
    refine ⟨q, (hB q).mpr hqFn, ⟨a, (hq a).mpr rfl, fun z hz => (hq z).mp hz, ⟨a, ha, (hq a).mpr rfl⟩⟩, ?_⟩
    rintro q₂ ⟨a₂, ha₂q, hsing₂, ⟨a', ha', ha'q⟩⟩
    have := hsing₂ a' ha'q; subst a₂
    have := I.unique ha ha'; subst a'
    exact hZF.1.eq_of_same_members q q₂ fun z =>
      ⟨fun hz => ((hq z).mp hz).symm ▸ ha₂q, fun hz => (hq z).mpr (hsing₂ z hz)⟩
  have hη_le : M.CardinalLessOrEqual I η B_dec := by
    refine ⟨K_inj, hKFn, fun ξ₁ ξ₂ q h1 h2 => ?_⟩
    obtain_dep ⟨_, a₁, ha₁q, hsing₁, ⟨b₁, hb1, hb1q⟩⟩ := (hK ξ₁ q).mp h1
    obtain_dep ⟨_, a₂, ha₂q, hsing₂, ⟨b₂, hb2, hb2q⟩⟩ := (hK ξ₂ q).mp h2
    have := hsing₁ b₁ hb1q; subst b₁
    have := hsing₁ b₂ hb2q; subst b₂
    exact (I.injective hb1 hb2).1
  balance [ZF.equinumerous_of_cardinalLessOrEqual]

end DecidedPool

section StepRel

variable {M : Structure.{u}}

section
variable (I : kpair_convention_l.Interpretation M)

/-- 被迫构造同时实现顶元为 `t` 的 ω-c.c. 预序：`(A, T)` 是预序、`t` 为顶元且存在内部 ω 使 `(A, T)` 满足 CCC。 -/
set_predicate Ma_good_d / ma_good_m (A T t) in M using I :=
  ⟪preord_sat_l(A, T) ∧ top_sat_l(A, T, t) ∧ ccc_exists_sat_l(A, T)⟫

end

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 任务函数 `τ : (κ × κ) → 𝒫(B_dec)` 在条件集 `B` 处的截断关系名称解码。 -/
set_predicate Ma_dec_rel_d / ma_dec_rel_m[𝒞] (B G_pair τ T) in M using I :=
  ⟪∀ v, v ∈ T ↔ ∃ u π S p, KPair_d(v, π, p) ∧ Formula.satisfies_orderedPairMem_iff(u, π, G_pair) ∧ Formula.satisfies_orderedPairMem_iff(u, S, τ) ∧ p ∈ S ∧ p ∈ B⟫

end

theoremₛ ma_dec_rel_unique_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (hE : Extensional M)
    {B G_pair τ T₁ T₂} (h1 : Ma_dec_rel_d I B G_pair τ T₁) (h2 : Ma_dec_rel_d I B G_pair τ T₂) :
    T₁ = T₂ :=
  hE.eq_of_same_members T₁ T₂ fun v => (h1 v).trans (h2 v).symm

theoremₛ ma_dec_rel_exists_l (hZF : M.Models ZF) {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (B G_pair τ : M.Domain) : ∃ T, Ma_dec_rel_d I B G_pair τ T := by
  let IK := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  let φCol : BinarySchema 0 := {
    code := closedₛ .disj (.existsE (𝒞.code (.bound 2) .newest (.bound 1)))
      (.conj (.neg (.existsE (.existsE (𝒞.code (.bound 3) (.bound 1) .newest))))
        (Formula.extensionalEq .newest (.bound 1))) }
  let ρ0 : Env M 0 := ⟨Fin.elim0, fun _ => B⟩
  have hCol_iff w π : φCol.denote ρ0 w π ↔
      (∃ u, I.Codes w u π) ∨ ((¬ ∃ u π', I.Codes w u π') ∧ π = w) := by
    simp only [schema_eval, φCol, Formula.satisfies_disj_iff, Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
      I.satisfies_code_iff, Definitional.Term.eval_newest, Term.eval_bound_one_push,
      Term.eval_bound_two_push, Term.eval_bound_three_push]
    rfl
  letₛ Ran := ⟪∀ w ∈ G_pair, ∃ π ∈ Ran, hCol_iff(w, π)⟫
  case total =>
    intro w _
    classical
    by_cases h : ∃ u π, I.Codes w u π
    · obtain_dep ⟨u, π, huπ⟩ := h; exact ⟨π, Or.inl ⟨u, huπ⟩⟩
    · exact ⟨w, Or.inr ⟨h, rfl⟩⟩
  letₛ Prod := ⟪Ran × B⟫ using IK
  letₛ T := ⟪v ∈ Prod |
    ∃ u π S p, KPair_d(v, π, p) ∧ ⟨u, π⟩[_] ∈ G_pair ∧ ⟨u, S⟩[_] ∈ τ ∧ p ∈ S ∧ p ∈ B⟫ using I
  refine ⟨T, fun v => (hT v).trans ⟨And.right, fun h => ⟨?_, h⟩⟩⟩
  obtain_dep ⟨u, π, S, p, hvp, ⟨w, hw, hwG⟩, _, _, hpB⟩ := h
  obtain_dep ⟨π', hπ'Ran, hwCol⟩ := hRan w hwG
  have hπRan : M.mem π Ran := by
    rcases hwCol with ⟨u', hu'⟩ | ⟨hno, _⟩
    · exact (I.injective hw hu').2 ▸ hπ'Ran
    · exact (hno ⟨u, π, hw⟩).elim
  exact (hProd v).mpr ⟨π, hπRan, p, hpB, hvp⟩

section
variable {M : Structure.{u}}

private set_predicate Ma_step_body_d / ma_step_body_m (B R e A_κ T_dec T_triv v) in M satisfies ma_step_body_shape_l :=
  ⟪∃ π p, kpair_sat_l(v, π, p) ∧ p ∈ B ∧ ((∃ q, entry_sat_l(π, q, T_dec) ∧ entry_sat_l(p, q, R)) ∧
    force_closed_read_l[⟨(ma_good_m (.bound 1) (.bound 2) .newest : Formula 1 3), ma_good_m_freeClosed _ _ _ rfl rfl rfl⟩] (consₛ(e, consₛ(A_κ,
    constₛ(1, T_dec))), B, R, B, p, T_dec) ∨ (∃ s, entry_sat_l(π, s, T_triv) ∧ entry_sat_l(p, s, R)) ∧
    force_closed_read_l[⟨(.neg (ma_good_m (.bound 1) (.bound 2) .newest : Formula 1 3) : Formula 1 3), ma_good_m_freeClosed _ _ _ rfl rfl rfl⟩]
    (consₛ(e, consₛ(A_κ, constₛ(1, T_dec))), B, R, B, p, T_dec))⟫

end

private theoremₛ ma_step_body_sat_l (hE : Extensional M) {n} (ρ : Env M n)
    (B R e A_κ T_dec T_triv v : Term n) :
    Formula.satisfies ρ (ma_step_body_m B R e A_κ T_dec T_triv v) ↔
      ∃ π p, KPair_d M (v.eval ρ) π p ∧ M.mem p (B.eval ρ) ∧
        (((∃ q, Entry_d M π q (T_dec.eval ρ) ∧ Entry_d M p q (R.eval ρ)) ∧
            Forces_d M (B.eval ρ) (R.eval ρ) (B.eval ρ) (ma_good_m (.bound 1) (.bound 2) .newest)
              (top_env_l (A_κ.eval ρ) (T_dec.eval ρ) (e.eval ρ)) p) ∨
         ((∃ q, Entry_d M π q (T_triv.eval ρ) ∧ Entry_d M p q (R.eval ρ)) ∧
            Forces_d M (B.eval ρ) (R.eval ρ) (B.eval ρ) (.neg (ma_good_m (.bound 1) (.bound 2) .newest))
              (top_env_l (A_κ.eval ρ) (T_dec.eval ρ) (e.eval ρ)) p)) := by
  have env_eq (A T t : M.Domain) :
      (⟨Surface.sp_cons t (Surface.sp_cons A (fun _ => T)), fun _ => T⟩ : Env M 3) = top_env_l A T t := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))), rfl⟩
  simp only [ma_step_body_shape_l hE, Ma_step_body_d, env_eq]

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 安全的 MA 迭代步关系名称：若条件迫使解码关系 `T_dec` 是顶元为 `e` 的 ω-c.c. 预序，取 `T_dec`；
否则（即迫使失败）回退至不可区分预序名称 `T_triv`。 -/
set_predicate Ma_step_rel_d / ma_step_rel_m[𝒞] (B R e A_κ G_pair T_triv τ T) in M using I :=
  ⟪∃ T_dec, ma_dec_rel_sat_l(B, G_pair, τ, T_dec) ∧ ∀ v, v ∈ T ↔
    ma_step_body_sat_l(B, R, e, A_κ, T_dec, T_triv, v)⟫

end


theoremₛ ma_step_rel_unique_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (hE : Extensional M)
    {B R e A_κ G_pair T_triv τ T₁ T₂}
    (h1 : Ma_step_rel_d I B R e A_κ G_pair T_triv τ T₁)
    (h2 : Ma_step_rel_d I B R e A_κ G_pair T_triv τ T₂) : T₁ = T₂ := by
  obtain_dep ⟨D₁, hD1, hv1⟩ := h1
  obtain_dep ⟨D₂, hD2, hv2⟩ := h2
  have heq := ma_dec_rel_unique_l I hE hD1 hD2
  subst D₂
  exact hE.eq_of_same_members T₁ T₂ fun v => (hv1 v).trans (hv2 v).symm

theoremₛ ma_step_rel_exists_l (hZF : M.Models ZF) {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (B R e A_κ G_pair T_triv τ : M.Domain) :
    ∃ T, Ma_step_rel_d I B R e A_κ G_pair T_triv τ T := by
  let hKP := ZF.modelsKP hZF
  let IK := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  obtain_dep ⟨T_dec, hDec⟩ := ma_dec_rel_exists_l hZF I B G_pair τ
  obtain ⟨D₁, hD₁⟩ := coord_exists_l M hZF T_dec
  obtain ⟨D₂, hD₂⟩ := coord_exists_l M hZF T_triv
  letₛ T := ⟪v ∈ (((⋃({D₁, D₂} as P₂) as D_π) × B) as Prod) |
    ma_step_body_sat_l(B, R, e, A_κ, T_dec, T_triv, v)⟫ using IK
  refine ⟨T, T_dec, hDec, fun v => (hT v).trans ?_⟩
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain_dep ⟨π, p, hvp, hpB, hbr⟩ := h
  have hπDom : M.mem π D_π := by
    rcases hbr with ⟨⟨q, hπq, _⟩, _⟩ | ⟨⟨q, hπq, _⟩, _⟩
    · exact (hD_π π).mpr ⟨D₁, (hP₂ D₁).mpr (Or.inl rfl), (hD₁ π).mpr ⟨q, hπq⟩⟩
    · exact (hD_π π).mpr ⟨D₂, (hP₂ D₂).mpr (Or.inr rfl), (hD₂ π).mpr ⟨q, hπq⟩⟩
  exact (hProd v).mpr ⟨π, hπDom, p, hpB, hvp⟩

end StepRel

section ForcingValidation

variable {M : Structure.{u}}

theoremₛ ma_dec_rel_name_l (hZF : M.Models ZF) {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {e κ K_sq P_chk G_pair B τ T_dec : M.Domain}
    (heB : M.mem e B) (hPair : Check_pair_d M I e κ K_sq P_chk G_pair)
    (hDec : Ma_dec_rel_d I B G_pair τ T_dec) : Name_d M B T_dec := by
  apply check_pair_name_pool_l hZF heB (fun π hπ => let ⟨u, _, hC⟩ := (hPair.2.1 π).mp hπ; ⟨u, hC⟩)
  intro v hv
  obtain_dep ⟨u, π, S, p, hvp, huπ, _, _, hpB⟩ := (hDec v).mp hv
  exact ⟨π, p, hvp, (hPair.2.1 π).mpr ⟨u, ((hPair.2.2.2 u π).mp huπ).1, ((hPair.2.2.2 u π).mp huπ).2⟩, hpB⟩

theoremₛ ma_step_rel_name_l (hZF) .. (I)
    {e κ K_sq P_chk G_pair T_triv A_κ B R τ T}
    (heB hPair)
    (hTriv : Check_d M e K_sq T_triv)
    (hStep : Ma_step_rel_d I B R e A_κ G_pair T_triv τ T) : Name_d M B T := by
  have hI : Mem_ind_d M := check_ind_l M hZF
  have hP := KP.exists_pair (ZF.modelsKP hZF)
  apply check_pair_name_pool_l hZF heB (fun π hπ => let ⟨u, _, hC⟩ := (hPair.2.1 π).mp hπ; ⟨u, hC⟩)
  intro v hv
  obtain_dep ⟨T_dec, hDec, hvT⟩ := hStep
  obtain_dep ⟨π, p, hvp, hpB, hbr⟩ := (hvT v).mp hv
  have hπP : M.mem π P_chk := by
    rcases hbr with ⟨⟨q, ⟨w, hwp, hwD⟩, _⟩, _⟩ | ⟨⟨q, ⟨w, hwp, hwT⟩, _⟩, _⟩
    · obtain_dep ⟨u, π', S, p', hwp', huπ, _, _, _⟩ := (hDec w).mp hwD
      obtain ⟨rfl, _⟩ := kpair_injective_l M hwp hwp'
      exact (hPair.2.1 π).mpr ⟨u, ((hPair.2.2.2 u π).mp huπ).1, ((hPair.2.2.2 u π).mp huπ).2⟩
    · balance via [(check_entry_l M hZF.1 hI hP hTriv π q).mp ⟨w, hwp, hwT⟩, hPair.2.1]
  exact ⟨π, p, hvp, hπP, hpB⟩

theoremₛ ma_step_rel_val_eq_l {B R : M.Domain} (O : Cond_order_d M B R B) (hZF)
    {𝒞 : OrderedPairConvention} (I)
    {e A_κ G_pair T_triv τ T T_dec : M.Domain}
    (hA : Name_d M B A_κ) (hDecName : Name_d M B T_dec) (heName : Name_d M B e)
    (hDec)
    (hStep : ∀ v, M.mem v T ↔ ∃ π p, KPair_d M v π p ∧ M.mem p B ∧
      (((∃ q, Entry_d M π q T_dec ∧ Entry_d M p q R) ∧
          Forces_d M B R B (ma_good_m (.bound 1) (.bound 2) .newest) (top_env_l A_κ T_dec e) p) ∨
       ((∃ q, Entry_d M π q T_triv ∧ Entry_d M p q R) ∧
          Forces_d M B R B (.neg (ma_good_m (.bound 1) (.bound 2) .newest)) (top_env_l A_κ T_dec e) p)))
    {U : M.Domain → Prop} (hU : Generic_d M B R B U)
    {V_dec V_step : (extension_l M hZF B R B U).Domain}
    (hVd : Qval_d M B R B U T_dec V_dec) (hVs : Qval_d M B R B U T V_step)
    {p₀} (hp₀ : U p₀)
    (hF : Forces_d M B R B (ma_good_m (.bound 1) (.bound 2) .newest) (top_env_l A_κ T_dec e) p₀) :
    V_step = V_dec := by
  have hG : (ma_good_m (.bound 1) (.bound 2) (.newest : Term 3)).FreeClosed :=
    ma_good_m_freeClosed _ _ _ rfl rfl rfl
  have hEnvNames : ∀ t : Term 3, Name_d M B (t.eval (top_env_l A_κ T_dec e)) := fun t => by
    cases t with
    | free _ => exact hDecName
    | bound i => exact Fin.cases heName (Fin.cases hA (fun _ => hDecName)) i
  have hReg := forces_regular_l O hZF (ma_good_m (.bound 1) (.bound 2) .newest)
    (top_env_l A_κ T_dec e) hEnvNames
  let ξ : Env (extension_l M hZF B R B U) 3 :=
    qenv_l hZF (top_env_l A_κ T_dec e) hEnvNames
  have hξ : Env_val_d hZF (top_env_l A_κ T_dec e) ξ := by balance [qenv_val_l]
  have hSat : Formula.satisfies ξ (ma_good_m (.bound 1) (.bound 2) .newest) :=
    (forcing_truth_l O hZF hU _ hG _ ξ hξ).mp ⟨p₀, hp₀, hF⟩
  apply (extension_ext_l O hZF hU).eq_of_same_members
  intro x
  constructor
  · intro hx
    obtain_dep ⟨π, p, ⟨v, hvp, hvT⟩, hpU, hπx⟩ := (qval_mem_l O hZF hU hVs).mp hx
    obtain_dep ⟨π', p', hvp', _, hbr⟩ := (hStep v).mp hvT
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hvp hvp'
    rcases hbr with ⟨⟨q, hπq, hpq⟩, _⟩ | ⟨_, hneg⟩
    · obtain_dep ⟨w, hw, hwD⟩ := hπq
      obtain_dep ⟨_, _, _, q', hwq, _, _, _, hqB⟩ := (hDec w).mp hwD
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hw hwq
      exact (qval_mem_l O hZF hU hVd).mpr ⟨π, q, ⟨w, hw, hwD⟩, by balance [hU.upward] , hπx⟩
    · have hFalse := (Formula.satisfies_neg_iff ξ _).mp
        ((forcing_truth_l O hZF hU (.neg (ma_good_m (.bound 1) (.bound 2) .newest))
          (by simpa only [Definitional.Formula.FreeClosed] using hG)
          _ ξ hξ).mp ⟨p, hpU, hneg⟩)
      exact False.elim (hFalse hSat)
  · intro hx
    obtain_dep ⟨π, q, hπq, hqU, hπx⟩ := (qval_mem_l O hZF hU hVd).mp hx
    obtain_dep ⟨p, hpU, hpq, hpp₀⟩ := hU.directed q p₀ hqU hp₀
    have hp' := hU.proper p hpU
    have hF_p : Forces_d M B R B (ma_good_m (.bound 1) (.bound 2) .newest) (top_env_l A_κ T_dec e) p :=
      hReg.1 p₀ p (hU.proper p₀ hp₀).1 ⟨hp'.1, hp'.2, hpp₀⟩ hF
    obtain_dep ⟨v, hvp⟩ := (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))).total π p
    have hvT : M.mem v T := (hStep v).mpr ⟨π, p, hvp, hp'.1, Or.inl ⟨⟨q, hπq, hpq⟩, hF_p⟩⟩
    exact (qval_mem_l O hZF hU hVs).mpr ⟨π, p, ⟨v, hvp, hvT⟩, hpU, hπx⟩

theoremₛ ma_step_rel_val_triv_l {B R : M.Domain} (O hZF)
    {e K_sq A_κ T_triv T T_dec : M.Domain}
    (heB hA hDecName heName hTriv hStep)
    {U : M.Domain → Prop} (hU)
    {V_triv V_step : (extension_l M hZF B R B U).Domain}
    (hVt : Qval_d M B R B U T_triv V_triv) (hVs)
    {p₀} (hp₀)
    (hFneg : Forces_d M B R B (.neg (ma_good_m (.bound 1) (.bound 2) .newest)) (top_env_l A_κ T_dec e) p₀) :
    V_step = V_triv := by
  have hG : (ma_good_m (.bound 1) (.bound 2) (.newest : Term 3)).FreeClosed :=
    ma_good_m_freeClosed _ _ _ rfl rfl rfl
  have hEnvNames : ∀ t : Term 3, Name_d M B (t.eval (top_env_l A_κ T_dec e)) := fun t => by
    cases t with
    | free _ => exact hDecName
    | bound i => exact Fin.cases heName (Fin.cases hA (fun _ => hDecName)) i
  have hReg := forces_regular_l O hZF (.neg (ma_good_m (.bound 1) (.bound 2) .newest))
    (top_env_l A_κ T_dec e) hEnvNames
  let ξ : Env (extension_l M hZF B R B U) 3 :=
    qenv_l hZF (top_env_l A_κ T_dec e) hEnvNames
  have hξ : Env_val_d hZF (top_env_l A_κ T_dec e) ξ := by balance [qenv_val_l]
  have hNotSat : ¬ Formula.satisfies ξ (ma_good_m (.bound 1) (.bound 2) .newest) :=
    (Formula.satisfies_neg_iff ξ _).mp
      ((forcing_truth_l O hZF hU (.neg (ma_good_m (.bound 1) (.bound 2) .newest))
        (by simpa only [Definitional.Formula.FreeClosed] using hG)
        _ ξ hξ).mp ⟨p₀, hp₀, hFneg⟩)
  have hI : Mem_ind_d M := check_ind_l M hZF
  have hP := KP.exists_pair (ZF.modelsKP hZF)
  apply (extension_ext_l O hZF hU).eq_of_same_members
  intro x
  constructor
  · intro hx
    obtain_dep ⟨π, p, ⟨v, hvp, hvT⟩, hpU, hπx⟩ := (qval_mem_l O hZF hU hVs).mp hx
    obtain_dep ⟨π', p', hvp', _, hbr⟩ := (hStep v).mp hvT
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hvp hvp'
    rcases hbr with ⟨_, hpos⟩ | ⟨⟨q, hπq, hpq⟩, _⟩
    · exact False.elim (hNotSat ((forcing_truth_l O hZF hU _ hG _ ξ hξ).mp ⟨p, hpU, hpos⟩))
    · obtain_dep ⟨hqe, _, _, _⟩ := (check_entry_l M hZF.1 hI hP hTriv π q).mp hπq
      subst q
      exact (qval_mem_l O hZF hU hVt).mpr ⟨π, e, hπq, by balance [hU.upward] , hπx⟩
  · intro hx
    obtain_dep ⟨π, q, hπq, hqU, hπx⟩ := (qval_mem_l O hZF hU hVt).mp hx
    obtain_dep ⟨p, hpU, hpq, hpp₀⟩ := hU.directed q p₀ hqU hp₀
    have hp' := hU.proper p hpU
    have hFn_p : Forces_d M B R B (.neg (ma_good_m (.bound 1) (.bound 2) .newest)) (top_env_l A_κ T_dec e) p :=
      hReg.1 p₀ p (hU.proper p₀ hp₀).1 ⟨hp'.1, hp'.2, hpp₀⟩ hFneg
    obtain_dep ⟨v, hvp⟩ := (kpair_interpretation_l M hZF.1 hP).total π p
    have hvT : M.mem v T := (hStep v).mpr ⟨π, p, hvp, hp'.1, Or.inr ⟨⟨q, hπq, hpq⟩, hFn_p⟩⟩
    exact (qval_mem_l O hZF hU hVs).mpr ⟨π, p, ⟨v, hvp, hvT⟩, hpU, hπx⟩

theoremₛ ma_step_rel_forces_l {B R} (O hZF)
    {e κ K_sq P_chk G_pair T_triv A_κ τ T}
    (he : ∀ x, ¬ M.mem x e) (heB) (heκ : M.mem e κ)
    (hA : Check_d M e κ A_κ)
    (hPair : Check_pair_d M (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF)))
      e κ K_sq P_chk G_pair)
    (hTriv)
    (hStep : Ma_step_rel_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF)))
      B R e A_κ G_pair T_triv τ T) :
    Forces_d M B R B (ma_good_m (.bound 1) (.bound 2) .newest) (top_env_l A_κ T e) e ∧
    Forces_d M B R B (preord_m (.bound 0) (.bound 1)) (ord_env_l M A_κ T) e ∧
    Forces_d M B R B (top_m (.bound 1) (.bound 2) .newest) (top_env_l A_κ T e) e ∧
    Forces_d M B R B (ccc_exists_m (.bound 0) (.bound 1)) (ord_env_l M A_κ T) e := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  have heName : Name_d M B e := by balance [check_name_l, check_range_l, check_empty_l]
  have hAName : Name_d M B A_κ := by balance [check_name_l, check_range_l]
  have hTName : Name_d M B T := by balance [ma_step_rel_name_l]
  have hhne : e ≠ B := fun h => KP.mem_irrefl_d (ZF.modelsKP hZF) B (h ▸ heB)
  have hG : (ma_good_m (.bound 1) (.bound 2) (.newest : Term 3)).FreeClosed :=
    ma_good_m_freeClosed _ _ _ rfl rfl rfl
  let ρ : Env M 11 :=
    ((((((((((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push T).push τ).push T_triv).push G_pair).push P_chk).push K_sq).push A_κ).push κ).push e
  let e_args : Fin 3 → Term 11 := Fin.cases (.bound 0) (Fin.cases (.bound 2) (fun _ => .bound 8))
  let α : Formula 1 11 :=
    .conj (Formula.isEmpty (.bound 0))
      (.conj (.mem (.bound 0) (.bound 10))
        (.conj (.mem (.bound 0) (.bound 1))
          (.conj (check_m (.bound 0) (.bound 1) (.bound 2))
            (.conj (check_pair_m kpair_convention_l (.bound 0) (.bound 1) (.bound 3) (.bound 4) (.bound 5))
              (.conj (check_m (.bound 0) (.bound 3) (.bound 6))
                (ma_step_rel_m kpair_convention_l (.bound 10) (.bound 9) (.bound 0) (.bound 2)
                  (.bound 5) (.bound 6) (.bound 7) (.bound 8)))))))
  have hα : α.FreeClosed := by
    simp only [α, Definitional.Formula.FreeClosed]
    exact_pack ⟨Formula.isEmpty_freeClosed _ rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, check_m_freeClosed _ _ _ rfl rfl rfl,
      by balance [check_pair_m_freeClosed, Eq.refl] ,
      check_m_freeClosed _ _ _ rfl rfl rfl,
      by balance [ma_step_rel_m_freeClosed, Eq.refl]⟩
  have raw (K : Structure.{u}) (hK : K.Models ZF) (η : Env K 11) :
      Formula.satisfies η α ↔
        (∀ x, ¬ K.mem x (η.bound 0)) ∧ K.mem (η.bound 0) (η.bound 10) ∧ K.mem (η.bound 0) (η.bound 1) ∧
        Check_d K (η.bound 0) (η.bound 1) (η.bound 2) ∧
        Check_pair_d K (kpair_interpretation_l K hK.1 (KP.exists_pair (ZF.modelsKP hK)))
          (η.bound 0) (η.bound 1) (η.bound 3) (η.bound 4) (η.bound 5) ∧
        Check_d K (η.bound 0) (η.bound 3) (η.bound 6) ∧
        Ma_step_rel_d (kpair_interpretation_l K hK.1 (KP.exists_pair (ZF.modelsKP hK)))
          (η.bound 10) (η.bound 9) (η.bound 0) (η.bound 2)
          (η.bound 5) (η.bound 6) (η.bound 7) (η.bound 8) := by
    let J_K := kpair_interpretation_l K hK.1 (KP.exists_pair (ZF.modelsKP hK))
    simp only [α, Formula.satisfies_conj_iff, Formula.satisfies_isEmpty_iff, Formula.satisfies_mem_iff,
      check_sat_l K hK.1, check_pair_sat_l K J_K hK.1, ma_step_rel_sat_l J_K hK.1]
    rfl
  have names : ∀ i : Fin 3, Name_d M B ((e_args i).eval ρ) :=
    Fin.cases heName (Fin.cases hAName (fun _ => hTName))
  have hMain : Forces_d M B R B (ma_good_m (.bound 1) (.bound 2) .newest) (top_env_l A_κ T e) e := by
    have hf := forces_of_generics_l (ma_good_m (.bound 1) (.bound 2) .newest) hG α hα e_args
      (.bound 10) (.bound 9) (.bound 10) (.bound 0)
      (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) rfl rfl rfl rfl
      (fun K hK η O' _ _ _ hRaw U hU heU ξ hξ => ?_) hZF ρ O names heB hhne
      ((raw M hZF ρ).mpr ⟨he, heB, heκ, hA, hPair, hTriv, hStep⟩)
    · exact (forces_env_l hZF.1 (ma_good_m (.bound 1) (.bound 2) .newest) hG
        ⟨fun i => (e_args i).eval ρ, ρ.free⟩ (top_env_l A_κ T e)
        (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) e).mp hf
    · let J_K := kpair_interpretation_l K hK.1 (KP.exists_pair (ZF.modelsKP hK))
      obtain_dep ⟨he', heB', heκ', hA', hPair', hTriv', hStep'⟩ := (raw K hK η).mp hRaw
      let E := extension_l K hK ((Term.bound 10).eval η) ((Term.bound 9).eval η) ((Term.bound 10).eval η) U
      have hEZF : E.Models ZF := preserves_zf_l O' hK hU
      have hEext : Extensional E := extension_ext_l O' hK hU
      have hKP_E := ZF.modelsKP hEZF
      let J_E := kpair_interpretation_l E hEext (KP.exists_pair hKP_E)
      obtain_dep ⟨j, hj_val, hj_mem, hj_inj⟩ := check_map_l O' hK hU heU
      have hEv0 : ξ.bound 0 = j (η.bound 0) := by balance [qval_unique_l, hξ, hj_val, check_empty_l]
      have hEv1 : ξ.bound 1 = j (η.bound 1) := by balance [qval_unique_l, (hξ 1), hj_val]
      have hVs : Qval_d K (η.bound 10) (η.bound 9) (η.bound 10) U (η.bound 8) (ξ.bound 2) := hξ 2
      obtain_dep ⟨T_dec, hDec', hvStep⟩ := hStep'
      have heName' : Name_d K (η.bound 10) (η.bound 0) :=
        check_name_l K (check_range_l K hK) heB' (check_empty_l hK he')
      have hAName' : Name_d K (η.bound 10) (η.bound 2) := by balance [check_name_l, check_range_l]
      have hDecName : Name_d K (η.bound 10) T_dec := by balance [ma_dec_rel_name_l]
      have hEnvNames' : ∀ t : Term 3,
          Name_d K (η.bound 10) (t.eval (top_env_l (η.bound 2) T_dec (η.bound 0))) := fun t => by
        cases t with
        | free _ => exact hDecName
        | bound i => exact Fin.cases heName' (Fin.cases hAName' (fun _ => hDecName)) i
      let ξ_dec : Env E 3 := qenv_l hK (top_env_l (η.bound 2) T_dec (η.bound 0)) hEnvNames'
      have hξ_dec : Env_val_d hK (top_env_l (η.bound 2) T_dec (η.bound 0)) ξ_dec := by
        balance [qenv_val_l]
      have hVd : Qval_d K (η.bound 10) (η.bound 9) (η.bound 10) U T_dec (ξ_dec.bound 2) :=
        hξ_dec (.bound 2)
      have hDecEv0 : ξ_dec.bound 0 = j (η.bound 0) :=
        qval_unique_l (hξ_dec (.bound 0)) (hj_val (η.bound 0) (η.bound 0) (check_empty_l hK he'))
      have hDecEv1 : ξ_dec.bound 1 = j (η.bound 1) := by
        balance [qval_unique_l, (hξ_dec (.bound 1)), hj_val, η.bound]
      classical
      by_cases hGood : Formula.satisfies ξ_dec (ma_good_m (.bound 1) (.bound 2) .newest)
      · obtain_dep ⟨p₀, hp₀, hFp₀⟩ :=
          (forcing_truth_l O' hK hU (ma_good_m (.bound 1) (.bound 2) .newest) hG
            (top_env_l (η.bound 2) T_dec (η.bound 0)) ξ_dec hξ_dec).mpr hGood
        have hEqV : ξ.bound 2 = ξ_dec.bound 2 := by balance [ma_step_rel_val_eq_l]
        apply (ma_good_sat_l J_E hEext ξ (.bound 1) (.bound 2) .newest).mpr
        change Preord_d E (ξ.bound 1) (ξ.bound 2) ∧
          (E.mem (ξ.bound 0) (ξ.bound 1) ∧ ∀ y, E.mem y (ξ.bound 1) → Entry_d E y (ξ.bound 0) (ξ.bound 2)) ∧
          ∃ ω_E, E.IsOmega ω_E ∧ Ccc_d E J_E ω_E (ξ.bound 1) (ξ.bound 2) (ξ.bound 1)
        rw [hEv0, hEv1, hEqV, ← hDecEv0, ← hDecEv1]
        balance [Iff.mp, ma_good_sat_l]
      · have hNegSat : Formula.satisfies ξ_dec (.neg (ma_good_m (.bound 1) (.bound 2) .newest)) :=
          (Formula.satisfies_neg_iff ξ_dec _).mpr hGood
        obtain_dep ⟨p₀, hp₀, hFnp₀⟩ :=
          (forcing_truth_l O' hK hU (.neg (ma_good_m (.bound 1) (.bound 2) .newest))
            (by simpa only [Definitional.Formula.FreeClosed] using hG)
            (top_env_l (η.bound 2) T_dec (η.bound 0)) ξ_dec hξ_dec).mpr hNegSat
        have hVt : Qval_d K (η.bound 10) (η.bound 9) (η.bound 10) U (η.bound 6) (j (η.bound 3)) := by
          balance [hj_val]
        have hEqV : ξ.bound 2 = j (η.bound 3) := by balance [ma_step_rel_val_triv_l O' hK heB']
        have hProdE : E.IsCartesianProduct J_E (j (η.bound 3)) (j (η.bound 1)) (j (η.bound 1)) :=
          image_product_l j hj_inj hj_mem hPair'.1
        have hEntryK {x y : E.Domain} (hx : E.mem x (j (η.bound 1))) (hy : E.mem y (j (η.bound 1))) :
            Entry_d E x y (j (η.bound 3)) := by
          obtain_dep ⟨v, hvC⟩ := J_E.total x y
          have hvK : KPair_d E v x y := by
            let δ : Env E 3 := ((⟨fun _ => v, fun _ => v⟩ : Env E 1).push x).push y
            balance [Iff.mp, kpair_sat_l,
              ((J_E.satisfies_code_iff δ (.bound 2) (.bound 1) .newest).mpr hvC)]
          exact ⟨v, hvK, (hProdE v).mpr ⟨x, hx, y, hy, hvK⟩⟩
        apply (ma_good_sat_l J_E hEext ξ (.bound 1) (.bound 2) .newest).mpr
        change Preord_d E (ξ.bound 1) (ξ.bound 2) ∧
          (E.mem (ξ.bound 0) (ξ.bound 1) ∧ ∀ y, E.mem y (ξ.bound 1) → Entry_d E y (ξ.bound 0) (ξ.bound 2)) ∧
          ∃ ω_E, E.IsOmega ω_E ∧ Ccc_d E J_E ω_E (ξ.bound 1) (ξ.bound 2) (ξ.bound 1)
        rw [hEv0, hEv1, hEqV]
        refine ⟨⟨fun x hx => hEntryK hx hx, fun x _ z hx _ hz _ _ => hEntryK hx hz⟩,
          ⟨by balance [Iff.mpr, image_member_l] ,
            fun y hy => hEntryK hy ((image_member_l j hj_inj hj_mem).mpr heκ')⟩, ?_⟩
        letₛ ω_E := ⟪ωₛ[E]⟫ with hωE
        refine ⟨ω_E, hωE, fun A hAnti => ?_⟩
        have hSubsing : ∀ p q, E.mem p A → E.mem q A → p = q := fun p q hpA hqA => by
          obtain_dep ⟨hpK, hpNe⟩ := hAnti.1 p hpA
          exact hAnti.2 p q hpA hqA ⟨p, ⟨hpK, hpNe, hEntryK hpK hpK⟩, hEntryK hpK (hAnti.1 q hqA).1⟩
        by_cases hAne : ∃ a, E.mem a A
        · obtain_dep ⟨a, haA⟩ := hAne
          exact letₛ e₀ := ⟪∅[E]⟫ in
            ZF.finite_countable_l J_E hEZF hωE <|
              ZF.finite_insert_l J_E hEZF hωE (ZF.finite_empty_l J_E hEZF hωE he₀)
                fun x => ⟨fun hx => Or.inr (hSubsing x a hx haA), fun h => h.elim (fun h => (he₀ x h).elim) (· ▸ haA)⟩
        · exact ZF.exists_inclusionInjection hEZF J_E fun x hx => (hAne ⟨x, hx⟩).elim
  have hAllNames : ∀ t : Term 3, Name_d M B (t.eval (top_env_l A_κ T e)) := fun t => by
    cases t with
    | free _ => exact hTName
    | bound i => exact Fin.cases heName (Fin.cases hAName (fun _ => hTName)) i
  have h12 := (forces_conj_l (preord_m (.bound 1) (.bound 2))
    (.conj (top_m (.bound 1) (.bound 2) .newest) (ccc_exists_m (.bound 1) (.bound 2)))
    (top_env_l A_κ T e) e).mp hMain
  have h23 := (forces_conj_l (top_m (.bound 1) (.bound 2) .newest)
    (ccc_exists_m (.bound 1) (.bound 2)) (top_env_l A_κ T e) e).mp h12.2
  let j_shift : Fin 2 → Term 3 := Fin.cases (.bound 1) (fun _ => .bound 2)
  have hj_cl : ∀ i : Fin 2, (j_shift i).freeSupport = [] := Fin.cases rfl (fun _ => rfl)
  have shift_force (φ₃ : Formula 1 3) (hφ₃ : φ₃.FreeClosed) (ψ : Formula 1 2) (hψ : ψ.FreeClosed)
      (hValid : ∀ (K : Structure.{u}) (hK : K.Models ZF) (η : Env K 3),
        Formula.satisfies η (.imp φ₃ (ψ.bind j_shift)))
      (hF₃ : Forces_d M B R B φ₃ (top_env_l A_κ T e) e) :
      Forces_d M B R B ψ (ord_env_l M A_κ T) e := by
    let χ : Formula 1 3 := ψ.bind j_shift
    have hχ : χ.FreeClosed := (Definitional.Formula.freeClosed_bind_iff_of_closed _ hj_cl _).mpr hψ
    have hImp := forces_zf_valid_l O hZF (.imp φ₃ χ) ⟨hφ₃, hχ⟩ hValid
      (top_env_l A_κ T e) (fun i => hAllNames (.bound i)) heB hhne
    have hc := forces_mp_l hZF.1 (forces_regular_l O hZF _ _ hAllNames).1
      (forces_regular_l O hZF χ _ hAllNames) heB hhne hImp hF₃
    exact (forces_env_l hZF.1 ψ hψ _ (ord_env_l M A_κ T)
      (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) e).mp
      ((forces_bind_l hZF.1 ψ j_shift (top_env_l A_κ T e) e).mp hc)
  have hPre_ord := shift_force (preord_m (.bound 1) (.bound 2)) (preord_m_freeClosed _ _ rfl rfl)
    (preord_m (.bound 0) (.bound 1)) (preord_m_freeClosed _ _ rfl rfl) (fun K hK η => by
      apply (Formula.satisfies_imp_iff _ _ _).mpr
      intro hpre
      apply (Formula.satisfies_bind _ _ _).mpr
      exact (preord_sat_l hK.1 _ _ _).mpr ((preord_sat_l hK.1 η (.bound 1) (.bound 2)).mp hpre)) h12.1
  have hCcc_ord := shift_force (ccc_exists_m (.bound 1) (.bound 2)) (ccc_exists_m_freeClosed _ _ rfl rfl)
    (ccc_exists_m (.bound 0) (.bound 1)) (ccc_exists_m_freeClosed _ _ rfl rfl) (fun K hK η => by
      let J_K := kpair_interpretation_l K hK.1 (KP.exists_pair (ZF.modelsKP hK))
      apply (Formula.satisfies_imp_iff _ _ _).mpr
      intro hc
      apply (Formula.satisfies_bind _ _ _).mpr
      balance [Iff.mpr, ccc_exists_sat_l, hK.1, ((ccc_exists_sat_l J_K hK.1 η (.bound 1) (.bound 2)).mp hc)]) h23.2
  balance via [h23]

end ForcingValidation

end YesMetaZFC.SetTheory.Pmax.Prep

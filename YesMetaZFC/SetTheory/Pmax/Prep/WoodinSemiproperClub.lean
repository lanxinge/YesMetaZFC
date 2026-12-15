import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperArray
import YesMetaZFC.SetTheory.Pmax.Prep.SemiproperStationary
import YesMetaZFC.Model.Forcing.Closed.Master
import YesMetaZFC.Model.Forcing.Closed.Syntax
import YesMetaZFC.Model.Forcing.Closed.Extension
import YesMetaZFC.Model.Forcing.Extension.Generic
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Correspondence
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Atomic
import YesMetaZFC.Model.Forcing.Ground.Ordinals
import YesMetaZFC.Model.SetTheory.ProjectReflection
import YesMetaZFC.SetTheory.Ideal.CountableClubTrace
import YesMetaZFC.SetTheory.InaccessibleEnumeration
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinBudget
import YesMetaZFC.SetTheory.HereditaryClosure
import YesMetaZFC.SetTheory.CumulativeUnion

/-! # 可数闭平稳提升与双射转换

为 §7.3 武丁反射预算准备通用集合论与力迫基础设施：
1. `countable_extension_l`：在可数 ZFC 模型中由任意非零条件产生真实泛型、扩张模型及可数枚举；
2. `cc_club_inter_l` 与 `closed_preserves_cc_stationary_l`：双 `Cc_club_d` 取交及 `ω`-闭力迫对内部 `Cc`-平稳性的保持；
3. `bij_cc_to_oc_stationary_l` 与 `bij_hull_trace_eq_l`：沿 `κ ↔ H` 双射将 `Cc`-平稳集转化为 `Oc_stationary_d κ` 集。
-/

namespace YesMetaZFC.SetTheory.Pmax.Prep
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
universe u

section Helpers

private noncomputable def club_env4_d {M : Structure.{u}} (x0 x1 x2 x3 : M.Domain) : Env M 4 :=
  ⟨Fin.cases x0 (Fin.cases x1 (Fin.cases x2 (fun _ => x3))), fun _ => x0⟩

private noncomputable def club_env12_d {M : Structure.{u}}
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : M.Domain) : Env M 12 :=
  ⟨fun i => match i.1 with
    | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5
    | 6 => x6 | 7 => x7 | 8 => x8 | 9 => x9 | 10 => x10 | _ => x11, fun _ => x0⟩

private theoremₛ club_env4_val_l {M : Structure.{u}} (hZF : M.Models ZF)
    {B R z : M.Domain} {U : M.Domain → Prop}
    {a0 a1 a2 a3 : M.Domain}
    {b0 b1 b2 b3 : (extension_l M hZF B R z U).Domain}
    (h0 : Qval_d M B R z U a0 b0) (h1 : Qval_d M B R z U a1 b1)
    (h2 : Qval_d M B R z U a2 b2) (h3 : Qval_d M B R z U a3 b3) :
    Env_val_d (R := R) (z := z) (U := U) hZF
      (club_env4_d a0 a1 a2 a3) (club_env4_d b0 b1 b2 b3) := fun t => by
  cases t with
  | free _ => exact h0
  | bound i => exact Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (fun _ => h3))) i

/-- 传递载体内唯一确定的 `UnarySchema` 见证必落入可数初等子结构 `N`。 -/
private theoremₛ club_mem_of_unique_schema_l {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation M) (hZF : M.Models ZF) {ω c d X R N S : M.Domain}
    (hω : M.IsOmega ω) (hs : Ssub_d I c d X R N S) (he : Selem_d I ω c d)
    {n : Nat} (ψ : UnarySchema n)
    (ρ : Env (smdl_structure_l I (R := R) hs.source.2.1) n)
    (η : Env (smdl_structure_l I (R := S) hs.target.2.1) n)
    (hρη : ∀ i, (ρ.bound i).val = (η.bound i).val)
    {y₀ : M.Domain} (hy₀X : M.mem y₀ X)
    (hy₀Sat : ψ.denote ρ ⟨y₀, hy₀X⟩)
    (hUniq : ∀ y' : {y // M.mem y X}, ψ.denote ρ y' → y'.val = y₀) :
    M.mem y₀ N := by
  obtain ⟨y', hy'⟩ := selem_witness_l I hZF hω hs he ψ ρ η hρη ⟨⟨y₀, hy₀X⟩, hy₀Sat⟩
  exact (hUniq ⟨y'.val, hs.subset y'.val y'.property⟩ hy') ▸ y'.property

/-- 在 `H_d I χ H` 中，任意两个元素之并仍属于 `H`。 -/
private theoremₛ club_h_union_pair_mem_l .. (hZFC : M.Models ZFC)
    {ω χ H A B U} (hω) (hχ : M.IsRegularCardinal
      (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) χ)
    (hωχ : M.mem ω χ)
    (hH : H_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) χ H)
    (hA : M.mem A H) (hB : M.mem B H)
    (hU : ∀ u, M.mem u U ↔ M.mem u A ∨ M.mem u B) : M.mem U H := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP hZF))
  letₛ P := ⟪{A, B}⟫
  have hPH := ZFC.h_pair_l hZFC hω hχ hωχ hH hP hA hB
  obtain_dep ⟨T, ν, hT, hν, hTc⟩ := (hH P).mp hPH
  have hTH : M.mem T H := (hH T).mpr (ZF.hmem_of_subset_l I hZF hχ.isLimitOrdinal hT.1 (fun _ h => h) hν hTc)
  refine ZF.h_subsets_l I hZF hχ.isLimitOrdinal hH hTH U fun u hu => ?_
  rcases (hU u).mp hu with huA | huB
  · balance [hT.1, (hT.1 P hT.2.1 A ((hP A).mpr (Or.inl rfl)))]
  · balance [hT.1, (hT.1 P hT.2.1 B ((hP B).mpr (Or.inr rfl)))]

section
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Club_step_d / club_step_m (S₂ S₁ C₁ C₂) bound in M :=
  ⟪S₂ ∈ C₂ ∧ ∃ T ∈ C₁, S₁ ⊆ T ∧ T ⊆ S₂⟫

private set_predicate Club_mid_d / club_mid_m[𝒞] (T i g) bound in M using I :=
  ⟪∃ U V j, Formula.satisfies_isSuccessor_iff(j, i) ∧
    Formula.satisfies_orderedPairMem_iff(i, U, g) ∧
    Formula.satisfies_orderedPairMem_iff(j, V, g) ∧ U ⊆ T ∧ T ⊆ V⟫

end

section
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M) (hE : Extensional M)

private set_predicate Club_mstr_wit_d / club_mstr_wit_m (q D B R z r) bound in M using hE :=
  ⟪q ∈ D ∧ below_sat_l(B, R, z, q, r)⟫

private set_predicate Club_da_d / club_da_m
    (D A_sub G_rel Pow_W B R z p₀) bound in M using hE :=
  ⟪∀ r, r ∈ D ↔ r ∈ B ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(r, z) ∧
    ((∃ A' ∈ Pow_W, A_sub ⊆ A' ∧ entry_sat_l(r, A', G_rel)) ∨
      ¬ ∃ w ∈ B, below_sat_l(B, R, z, w, r) ∧ below_sat_l(B, R, z, w, p₀))⟫

private set_predicate Club_da_wit_d / club_da_wit_m
    (A' s A_sub Pow_W G_rel) bound in M using hE :=
  ⟪A' ∈ Pow_W ∧ A_sub ⊆ A' ∧ entry_sat_l(s, A', G_rel)⟫

private set_predicate Club_union_wit_d / club_union_wit_m (U A₁ A₂) bound in M :=
  ⟪A₁ ⊆ U ∧ A₂ ⊆ U ∧ ∀ x ∈ U, x ∈ A₁ ∨ x ∈ A₂⟫

private set_predicate Club_singleton_wit_d / club_singleton_wit_m (s x) bound in M using hE :=
  ⟪x ∈ s ∧ ∀ u ∈ s, Formula.satisfies_extensionalEq_iff_eq(u, x)⟫

private set_predicate Club_cc_disj_d / club_cc_disj_m (ω W C S_cc) in M using I, hE :=
  ⟪cc_club_native_sat_l(ω, W, C) ∧ ¬ ∃ X, X ∈ C ∧ X ∈ S_cc⟫

private theoremₛ club_cc_native_iff_l {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation M) {ω W C : M.Domain} :
    cc_club_native_d I ω W C ↔ Cc_club_d I ω W C :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.members, h.unbounded, h.closed⟩⟩

private theoremₛ club_cc_disj_iff_l {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)
    (hE : Extensional M) (ρ : Env M 4) :
    Formula.satisfies ρ (club_cc_disj_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ↔
      Cc_club_d I (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) ∧
        ¬ ∃ X, M.mem X (ρ.bound 2) ∧ M.mem X (ρ.bound 3) := by
  simp only [club_cc_disj_m, Formula.satisfies_conj_iff, cc_club_sat_l I hE,
    Formula.satisfies_neg_iff, Formula.satisfies_exists_iff, Formula.satisfies_mem_iff]
  rfl

private set_predicate Club_bad_d / club_bad_m
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11) bound in M using I, hE :=
  ⟪cond_order_sat_l(v0, v1, v2) ∧ Formula.satisfies_isOmega_iff(v3) ∧ closed_formula_l(v0, v1, v2, v3) ∧
    (∀ X ∈ v5, X ⊆ v4 ∧ Formula.satisfies_cardinalLessOrEqual_iff(X, v3)) ∧
    (∀ C, cc_club_native_sat_l(v3, v4, C) → ∃ X ∈ C, X ∈ v5) ∧
    v6 ∈ v0 ∧ below_sat_l(v0, v1, v2, v7, v6) ∧ name_sat_l(v0, v8) ∧
    check_sat_l(v6, v3, v9) ∧ check_sat_l(v6, v4, v10) ∧ check_sat_l(v6, v5, v11) ∧
    force_closed_read_l[⟨club_cc_disj_m (.bound 0) (.bound 1) (.bound 2) (.bound 3),
      club_cc_disj_m_freeClosed _ _ _ _ rfl rfl rfl rfl⟩]
      (consₛ(v9, consₛ(v10, consₛ(v8, constₛ(1, v11)))), v0, v1, v2, v7, v9)⟫

private set_predicate Bij_inv_d / bij_inv_m (ξ x α f) bound in M using I :=
  ⟪ξ ∈ α ∧ Formula.satisfies_orderedPairMem_iff(ξ, x, f)⟫

private set_predicate Bij_surj_d / bij_surj_m (ξ x f) bound in M using I :=
  ⟪Formula.satisfies_orderedPairMem_iff(ξ, x, f)⟫

private set_predicate Bij_idx_d / bij_idx_m (α i g C f) bound in M using I :=
  ⟪∃ U, Formula.satisfies_orderedPairMem_iff(i, U, g) ∧ α ∈ C ∧
    ∀ x, x ∈ U ↔ ∃ ξ ∈ α, Formula.satisfies_orderedPairMem_iff(ξ, x, f)⟫

end

end Helpers

section CountableExt

/-- 在外部可数 ZFC 模型中，从任意非零条件出发同时构造泛型滤子、满足 ZFC 的扩张模型、
    扩张载体的自然数满射枚举，以及基于该条件的地模型规范嵌入。 -/
theoremₛ countable_extension_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {B R z p : M.Domain} (O : Cond_order_d M B R z)
    (enumM : Nat → M.Domain) (hEnumM : Function.Surjective enumM)
    (hpB : M.mem p B) (hpz : p ≠ z) :
    let hZF := ZFC.models_zf_l hZFC
    ∃ (U : M.Domain → Prop), Generic_d M B R z U ∧
      U p ∧ (extension_l M hZF B R z U).Models ZFC ∧
      (∃ enumE : Nat → (extension_l M hZF B R z U).Domain, Function.Surjective enumE) ∧
      ∃ e : M.Domain → (extension_l M hZF B R z U).Domain,
        (∀ a t, Check_d M p a t → Qval_d M B R z U t (e a)) ∧
        (∀ a y, (extension_l M hZF B R z U).mem y (e a) ↔ ∃ c, M.mem c a ∧ e c = y) ∧
        Function.Injective e := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  obtain_dep ⟨U, hU, hpU⟩ := internal_generic_l O enumM hEnumM hpB hpz
  let E := extension_l M hZF B R z U
  have hEZFC : E.Models ZFC := preserves_zfc_l O hZFC hU
  obtain_dep ⟨e, hv, he, hi⟩ := check_map_l O hZF hU hpU
  have htot : ∀ n : Nat, ∃ y : E.Domain,
      (∃ w : E.Domain, Qval_d M B R z U (enumM n) w) → Qval_d M B R z U (enumM n) y := fun n => by
    by_cases h : ∃ w : E.Domain, Qval_d M B R z U (enumM n) w
    · obtain_dep ⟨w, hw⟩ := h
      exact ⟨w, fun _ => hw⟩
    · exact ⟨e p, fun h' => absurd h' h⟩
  obtain_dep ⟨enumE, henumE⟩ := Classical.axiomOfChoice htot
  refine_pack ⟨U, hU, hpU, hEZFC, ⟨enumE, fun x => ?_⟩, e, hv, he, hi⟩
  obtain_dep ⟨t, _, htx⟩ := value_name_l (R := R) (z := z) (U := U) x
  obtain ⟨n, rfl⟩ := hEnumM t
  exact ⟨n, qval_unique_l (henumE n ⟨x, htx⟩) htx⟩

end CountableExt

section CcClubInter

/-- 同一个基集 `X` 上任意两个内部可数子集 `Cc_club_d` 之交仍构成 `Cc_club_d`。 -/
theoremₛ cc_club_inter_l {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (hZFC : M.Models ZFC) {ω X C₁ C₂ : M.Domain} (hω : M.IsOmega ω)
    (hC₁ : Cc_club_d I ω X C₁) (hC₂ : Cc_club_d I ω X C₂) :
    ∃ C, Cc_club_d I ω X C ∧ ∀ N, M.mem N C ↔ M.mem N C₁ ∧ M.mem N C₂ := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  letₛ C := ⟪N ∈ C₁ | N ∈ C₂⟫
  refine ⟨C, ⟨fun N hN => hC₁.members N ((hC N).mp hN).1, fun A hAX hA => ?_, ?_⟩, hC⟩
  · let ρStep : Env M 2 := ((⟨Fin.elim0, fun _ => C₁⟩ : Env M 0).push C₂).push C₁
    let φStep : BinarySchema 2 := { code := closedₛ club_step_m }
    have hStep S₁ S₂ : φStep.denote ρStep S₁ S₂ ↔ Club_step_d S₂ S₁ C₁ C₂ :=
      readₛ club_step_sat_l ((ρStep.push S₁).push S₂)
    obtain_dep ⟨F, hF, hf⟩ := ZFC.uniformize_formula_l I hZFC φStep ρStep (X := C₂) (Y := C₂) (fun S₁ hS₁ => by
      obtain_dep ⟨T, hTC₁, hST⟩ := hC₁.unbounded S₁ (hC₂.members S₁ hS₁).1 (hC₂.members S₁ hS₁).2
      obtain_dep ⟨S₂, hS₂C₂, hTS₂⟩ := hC₂.unbounded T (hC₁.members T hTC₁).1 (hC₁.members T hTC₁).2
      exact ⟨S₂, hS₂C₂, (hStep S₁ S₂).mpr ⟨hS₂C₂, T, hTC₁, hST, hTS₂⟩⟩)
    obtain_dep ⟨T₀, hT₀, hAT₀⟩ := hC₁.unbounded A hAX hA
    obtain_dep ⟨Z₀, hZ₀, hT₀Z₀⟩ := hC₂.unbounded T₀ (hC₁.members T₀ hT₀).1 (hC₁.members T₀ hT₀).2
    obtain_dep ⟨g, hg, hg0, hgSucc⟩ := ZFC.iterate_l I hZF hω hF hZ₀
    let ρMid : Env M 1 := (⟨Fin.elim0, fun _ => g⟩ : Env M 0).push g
    let φMid : BinarySchema 1 := { code := closedₛ (club_mid_m 𝒞) }
    have hMid i T : φMid.denote ρMid i T ↔ Club_mid_d I T i g :=
      readₛ club_mid_sat_l I ((ρMid.push i).push T)
    obtain_dep ⟨s, hs, hsSpec⟩ := ZFC.uniformize_formula_l I hZFC φMid ρMid (X := ω) (Y := C₁) (fun i hi => by
      obtain_dep ⟨U, _, hiU⟩ := hg.2.2 i hi
      obtain_dep ⟨j, hji, hjω⟩ := hω.1.2 i hi
      obtain_dep ⟨V, _, hjV⟩ := hg.2.2 j hjω
      obtain_dep ⟨_, T, hTC₁, hUT, hTV⟩ := (hStep U V).mp (hf U V (hgSucc i j U V hji hiU hjV))
      exact ⟨T, hTC₁, (hMid i T).mpr ⟨U, V, j, hji, hiU, hjV, hUT, hTV⟩⟩)
    have hg_inc : Cc_increasing_d I g := ZF.cc_increasing_of_successor_l I hZF hω hg (fun i j U V hji hiU hjV => by
      obtain_dep ⟨_, T, _, hUT, hTV⟩ := (hStep U V).mp (hf U V (hgSucc i j U V hji hiU hjV))
      exact fun x hx => hTV x (hUT x hx))
    have hs_inc : Cc_increasing_d I s := fun i j T₁ T₂ hij hiT hjT => by
      have hiω := hs.input_mem_of_pairMember hiT
      have hjω := hs.input_mem_of_pairMember hjT
      have hjOrd := hω.members_areOrdinals hKP j hjω
      obtain_dep ⟨_, V₁, k, hki, _, hkV₁, _, hT₁V₁⟩ := (hMid i T₁).mp (hsSpec i T₁ hiT)
      obtain_dep ⟨U₂, _, _, _, hjU₂, _, hU₂T₂, _⟩ := (hMid j T₂).mp (hsSpec j T₂ hjT)
      obtain_dep ⟨k', hk'i, hk'ω⟩ := hω.1.2 i hiω
      have hkω : M.mem k ω := (hZF.1.eq_of_same_members k k' fun x => (hki x).trans (hk'i x).symm) ▸ hk'ω
      have hV₁U₂ : M.MemberSubset V₁ U₂ := by
        rcases KP.ordinal_trichotomy_l hKP hjOrd (hω.members_areOrdinals hKP k hkω) with rfl | hjk | hkj
        · exact fun x hx => (hg.1.2 j U₂ V₁ hjU₂ hkV₁) ▸ hx
        · exfalso
          rcases (hki j).mp hjk with hji | hSameji
          · balance [KP.mem_irrefl_d, hjOrd.transitive]
          · exact KP.mem_irrefl_d hKP i (hZF.1.eq_of_same_members j i hSameji ▸ hij)
        · exact hg_inc k j V₁ U₂ hkj hkV₁ hjU₂
      exact fun x hx => hU₂T₂ x (hV₁U₂ x (hT₁V₁ x hx))
    letₛ N := ⟪⋃ (ranₛ(g) as Rg)⟫
    have hu_g : Cc_union_d I g N := fun x => (hN x).trans
      ⟨fun ⟨U, hU, hx⟩ => (hRg U).mp hU |>.elim fun i hi => ⟨i, U, hi, hx⟩,
        fun ⟨i, U, hi, hx⟩ => ⟨U, (hRg U).mpr ⟨i, hi⟩, hx⟩⟩
    have hu_s : Cc_union_d I s N := fun x => (hu_g x).trans ⟨
      fun ⟨i, U, hiU, hx⟩ =>
        let ⟨T, _, hiT⟩ := hs.2.2 i (hg.input_mem_of_pairMember hiU)
        let ⟨U', _, _, _, hiU', _, hU'T, _⟩ := (hMid i T).mp (hsSpec i T hiT)
        ⟨i, T, hiT, hU'T x ((hg.1.2 i U U' hiU hiU') ▸ hx)⟩,
      fun ⟨i, T, hiT, hx⟩ =>
        let ⟨_, V, j, _, _, hjV, _, hTV⟩ := (hMid i T).mp (hsSpec i T hiT)
        ⟨j, V, hjV, hTV x hx⟩⟩
    obtain_dep ⟨e, he, _⟩ := hω.1.1
    refine ⟨N, (hC N).mpr ⟨(by balance [hC₁.closed]), (by balance [hC₂.closed])⟩,
      fun x hx => (hu_g x).mpr ⟨e, Z₀, hg0 e he, hT₀Z₀ x (hAT₀ x hx)⟩⟩
  · intro f N hf hi hu
    refine (hC N).mpr ⟨hC₁.closed f N (hf.mono_target_l I fun A hA => ((hC A).mp hA).1) hi hu,
      hC₂.closed f N (hf.mono_target_l I fun A hA => ((hC A).mp hA).2) hi hu⟩

end CcClubInter

section ClosedPreservesCcStationary

/-- 可数模型情形：`ω`-闭力迫中不存在被 `p₀` 强迫为 `Cc_club_d` 却与地模型 `Cc`-平稳集不交的名称 `τ_C`。 -/
private theoremₛ closed_preserves_cc_stationary_countable_l {M : Structure.{u}}
    (hZFC : M.Models ZFC) (enumM : Nat → M.Domain) (hEnumM : Function.Surjective enumM)
    {B R z ω W S_cc b p₀ τ_C c_ω c_W c_S : M.Domain}
    (O : Cond_order_d M B R z)
    (hω : M.IsOmega ω)
    (hc : Closed_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) B R z ω)
    (hSsub : ∀ X, M.mem X S_cc → M.MemberSubset X W ∧
      M.CardinalLessOrEqual (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) X ω)
    (hSstat : ∀ C, Cc_club_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω W C →
      ∃ X, M.mem X C ∧ M.mem X S_cc)
    (hb : M.mem b B) (hp₀b : Below_d M B R z p₀ b)
    (hτC : Name_d M B τ_C) (hcω : Check_d M b ω c_ω) (hcW : Check_d M b W c_W) (hcS : Check_d M b S_cc c_S)
    (hForce : Forces_d M B R z
      (club_cc_disj_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
      (club_env4_d c_ω c_W τ_C c_S) p₀) : False := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP hZF))
  letₛ Pow_W := ⟪𝒫(W)⟫
  letₛ BxP := ⟪B × Pow_W⟫ using I
  letₛ G_rel := ⟪u ∈ BxP | ∃ r A', kpair0_sat_l(u, r, A') ∧
    Below_d(B, R, z, r, p₀) ∧ Formula.satisfies_cardinalLessOrEqual_iff(A', ω) ∧
      ∃ c, Check_d(b, A', c) ∧ Mem_force_d(B, R, z, r, c, τ_C)⟫ using I
  have hGspec r A' : M.PairMember I r A' G_rel ↔
      M.mem r B ∧ M.mem A' Pow_W ∧ Below_d M B R z r p₀ ∧ M.CardinalLessOrEqual I A' ω ∧
      ∃ c_A', Check_d M b A' c_A' ∧ Mem_force_d M B R z r c_A' τ_C := by
    constructor
    · rintro ⟨u, hKu, huG⟩
      have hK := (prep_kpair_iff_l hZF.1 I u r A').mp hKu
      obtain_dep ⟨r₁, hr₁B, A₁, hA₁P, hK₁_code⟩ := (hBxP u).mp ((hG_rel u).mp huG).1
      have hk1 := kpair_injective_l M hK ((prep_kpair_iff_l hZF.1 I u r₁ A₁).mp hK₁_code)
      obtain_dep ⟨r₂, A₂, hK₂, hBp₀, hCnt, cA, hcA, hMemF⟩ := ((hG_rel u).mp huG).2
      have hk2 := kpair_injective_l M hK hK₂
      exact_pack ⟨hk1.1 ▸ hr₁B, hk1.2 ▸ hA₁P, hk2.1 ▸ hBp₀, hk2.2 ▸ hCnt,
        cA, hk2.2 ▸ hcA, hk2.1 ▸ hMemF⟩
    · rintro ⟨hrB, hAP, hBp₀, hCnt, cA, hcA, hMemF⟩
      obtain_dep ⟨u, hKu⟩ := I.total r A'
      have hK := (prep_kpair_iff_l hZF.1 I u r A').mp hKu
      refine ⟨u, hKu, (hG_rel u).mpr ⟨(hBxP u).mpr ⟨r, hrB, A', hAP, hK⟩, r, A', hK, hBp₀, hCnt, cA, hcA, hMemF⟩⟩
  letₛ e_empty := ⟪∅[M]⟫
  letₛ Se := ⟪e_empty ∪ {e_empty}⟫
  letₛ S0 := ⟪Se ∪ {B}⟫
  letₛ S1 := ⟪S0 ∪ {R}⟫
  letₛ S2 := ⟪S1 ∪ {z}⟫
  letₛ S3 := ⟪S2 ∪ {b}⟫
  letₛ S4 := ⟪S3 ∪ {p₀}⟫
  letₛ S5 := ⟪S4 ∪ {ω}⟫
  letₛ S6 := ⟪S5 ∪ {W}⟫
  letₛ S7 := ⟪S6 ∪ {Pow_W}⟫
  letₛ A_seed := ⟪S7 ∪ {G_rel}⟫
  obtain_dep ⟨χ, H, hχ, hωχ, hH, hSeedH⟩ := ZFC.h_cover_l I hZFC hω A_seed
  have hHtr : M.TransitiveSet H := ZF.h_transitive_l I hZF hH
  have hSeedSubH : M.MemberSubset A_seed H := fun x hx => hHtr A_seed hSeedH x hx
  have hASeedCnt : M.CardinalLessOrEqual I A_seed ω :=
    ZF.countable_insert_l I hZF hω (ZF.countable_insert_l I hZF hω
      (ZF.countable_insert_l I hZF hω (ZF.countable_insert_l I hZF hω
        (ZF.countable_insert_l I hZF hω (ZF.countable_insert_l I hZF hω
          (ZF.countable_insert_l I hZF hω (ZF.countable_insert_l I hZF hω
            (ZF.countable_insert_l I hZF hω (ZF.countable_insert_l I hZF hω
              (ZF.exists_inclusionInjection hZF I fun x hx => False.elim (he_empty x hx))
              hSe) hS0) hS1) hS2) hS3) hS4) hS5) hS6) hS7) hA_seed
  have hSubS67 : M.MemberSubset S6 A_seed := fun x hx => (hA_seed x).mpr (Or.inl ((hS7 x).mpr (Or.inl hx)))
  have hSubS46 : M.MemberSubset S4 A_seed := fun x hx => hSubS67 x ((hS6 x).mpr (Or.inl ((hS5 x).mpr (Or.inl hx))))
  have hSubS24 : M.MemberSubset S2 A_seed := fun x hx => hSubS46 x ((hS4 x).mpr (Or.inl ((hS3 x).mpr (Or.inl hx))))
  have hSubS02 : M.MemberSubset S0 A_seed := fun x hx => hSubS24 x ((hS2 x).mpr (Or.inl ((hS1 x).mpr (Or.inl hx))))
  have hBH : M.mem B H := hSeedSubH _ (hSubS02 B ((hS0 B).mpr (Or.inr rfl)))
  have hWsubH : M.MemberSubset W H := fun x hx => hHtr W (hSeedSubH _ (hSubS67 W ((hS6 W).mpr (Or.inr rfl)))) x hx
  obtain_dep ⟨c_H, R_H, hSmdl, hRH⟩ := smdl_membership_l I hZF ⟨B, hBH⟩
  have hSmem : Smem_d I c_H H R_H := ⟨hSmdl, hRH⟩
  obtain_dep ⟨C_M, hCM, hTrace⟩ := selem_trace_club_l I hZFC hω hSmdl hSeedSubH hASeedCnt hWsubH
  obtain_dep ⟨X, hXCM, hXS⟩ := hSstat C_M hCM
  obtain_dep ⟨N, d, S_N, hSub, hElem, hSeedN, hNCnt, hXeq⟩ := hTrace X hXCM
  have heEmptyN : M.mem e_empty N := hSeedN e_empty (hSubS02 e_empty ((hS0 e_empty).mpr (Or.inl ((hSe e_empty).mpr (Or.inr rfl)))))
  have hBN : M.mem B N := hSeedN B (hSubS02 B ((hS0 B).mpr (Or.inr rfl)))
  have hRN : M.mem R N := hSeedN R (hSubS24 R ((hS2 R).mpr (Or.inl ((hS1 R).mpr (Or.inr rfl)))))
  have hzN : M.mem z N := hSeedN z (hSubS24 z ((hS2 z).mpr (Or.inr rfl)))
  have hp₀N : M.mem p₀ N := hSeedN p₀ (hSubS46 p₀ ((hS4 p₀).mpr (Or.inr rfl)))
  have hPowN : M.mem Pow_W N := hSeedN Pow_W ((hA_seed Pow_W).mpr (Or.inl ((hS7 Pow_W).mpr (Or.inr rfl))))
  have hGN : M.mem G_rel N := hSeedN G_rel ((hA_seed G_rel).mpr (Or.inr rfl))
  let L_H := smdl_structure_l I (R := R_H) hSmem.1.2.1
  let L_N := smdl_structure_l I (R := S_N) hSub.target.2.1
  have hExtH : Extensional L_H := smem_ext_l I hSmem.1 hSmem.2 hHtr hZF.1
  have hmstrCond : ∀ D r, M.mem D N → M.mem r N → Dense_set_d M B R z D →
      M.mem r B → r ≠ z → ∃ q, M.mem q N ∧ M.mem q D ∧ Below_d M B R z q r := by
    intro D r hDN hrN hD hrB hrz
    obtain_dep ⟨q, hqr, hqD⟩ := hD.2 r hrB hrz
    have hDH := hSub.subset D hDN
    have hqH := hHtr D hDH q hqD
    let ρH : Env L_H 5 := (((((⟨Fin.elim0, fun _ => ⟨D, hDH⟩⟩ : Env L_H 0).push
      ⟨r, hSub.subset r hrN⟩).push ⟨z, hSub.subset z hzN⟩).push
      ⟨R, hSub.subset R hRN⟩).push ⟨B, hBH⟩).push ⟨D, hDH⟩
    let ρN_st : Env L_N 5 := (((((⟨Fin.elim0, fun _ => ⟨D, hDN⟩⟩ : Env L_N 0).push
      ⟨r, hrN⟩).push ⟨z, hzN⟩).push ⟨R, hRN⟩).push ⟨B, hBN⟩).push ⟨D, hDN⟩
    let ψBelow : UnarySchema 5 := { code := closedₛ club_mstr_wit_m }
    have hSat (x : L_H.Domain) : ψBelow.denote ρH x ↔ M.mem x.val D ∧ Below_d M B R z x.val r := by
      have hR : ψBelow.denote ρH x ↔
          Club_mstr_wit_d x ⟨D, hDH⟩ ⟨B, hBH⟩ ⟨R, hSub.subset R hRN⟩ ⟨z, hSub.subset z hzN⟩ ⟨r, hSub.subset r hrN⟩ :=
        readₛ club_mstr_wit_sat_l hExtH (ρH.push x)
      exact hR.trans (and_congr (smem_member_l I hSmem.1 hSmem.2 x ⟨D, hDH⟩)
        (smem_below_l I hSmem.1 hSmem.2 hHtr ⟨B, hBH⟩ ⟨R, hSub.subset R hRN⟩
          ⟨z, hSub.subset z hzN⟩ x ⟨r, hSub.subset r hrN⟩))
    obtain ⟨q', hq'⟩ := selem_witness_l I hZF hω hSub hElem ψBelow ρH ρN_st
      (fun ⟨k, _⟩ => by match k with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl)
      ⟨⟨q, hqH⟩, (hSat ⟨q, hqH⟩).mpr ⟨hqD, hqr⟩⟩
    exact ⟨q'.val, q'.property, (hSat ⟨q'.val, hSub.subset q'.val q'.property⟩).mp hq'⟩
  obtain_dep ⟨q, hqp₀, hmstr⟩ := closed_mstr_l ⟨O.refl, O.trans⟩ hZFC hω hc hNCnt hp₀N hp₀b.1 hp₀b.2.1 hmstrCond
  obtain_dep ⟨U', hU', hqU', _⟩ :=
    countable_extension_l hZFC O enumM hEnumM hmstr.1 hmstr.2.1
  have hp₀U' : U' p₀ := hU'.upward q p₀ hqU' hp₀b.1 hqp₀.2.2
  have hbU' : U' b := hU'.upward p₀ b hp₀U' hb hp₀b.2.2
  obtain_dep ⟨hE'ZFC, e', hv', he', hi', hE'ω, _, _, _, hCntEq', _, _, _⟩ :=
    closed_extension_l O hZFC hU' hω hc hbU'
  let E' := extension_l M hZF B R z U'
  let J' := kpair_interpretation_l E' (extension_ext_l O hZF hU') (internal_pair_l O hZF hU')
  have hE'ZF := ZFC.models_zf_l hE'ZFC
  obtain_dep ⟨C_E', hC_E'val⟩ := name_value_l (R := R) (z := z) (U := U') hτC
  have hρForce := club_env4_val_l hZF (hv' ω c_ω hcω) (hv' W c_W hcW) hC_E'val (hv' S_cc c_S hcS)
  let ψClub : Formula 1 4 := club_cc_disj_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have hψClub : ψClub.FreeClosed := club_cc_disj_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  obtain_dep ⟨hCE', hNoMeet'⟩ := (club_cc_disj_iff_l J' hE'ZF.1 _).mp
    ((forcing_truth_l O hZF hU' ψClub hψClub _ _ hρForce).mp ⟨p₀, hp₀U', hForce⟩)
  have hClaim : ∀ A_sub, M.mem A_sub N → M.MemberSubset A_sub X →
      M.CardinalLessOrEqual I A_sub ω →
      ∃ A', M.mem A' N ∧ M.MemberSubset A_sub A' ∧ M.MemberSubset A' X ∧ E'.mem (e' A') C_E' := by
    intro A_sub hAsubN hAsubX hAsubCnt
    letₛ D_A := ⟪r ∈ B |
      r ≠ z ∧ ((∃ A' ∈ Pow_W, A_sub ⊆ A' ∧ ⟨r, A'⟩[_] ∈ G_rel) ∨ ¬ ∃ w,
        Below_d(B, R, z, w, r) ∧ Below_d(B, R, z, w, p₀))⟫ using I
    have hDA_dense : Dense_set_d M B R z D_A := by
      refine ⟨fun r hr => ⟨((hD_A r).mp hr).1, ((hD_A r).mp hr).2.1⟩, fun r hrB hrz => ?_⟩
      by_cases hCompat : ∃ w, Below_d M B R z w r ∧ Below_d M B R z w p₀
      · obtain_dep ⟨w, hwr, hwp₀⟩ := hCompat
        obtain_dep ⟨Uw, hUw, hwUw, _⟩ :=
          countable_extension_l hZFC O enumM hEnumM hwr.1 hwr.2.1
        have hp₀Uw : Uw p₀ := hUw.upward w p₀ hwUw hp₀b.1 hwp₀.2.2
        have hbUw : Uw b := hUw.upward p₀ b hp₀Uw hb hp₀b.2.2
        obtain_dep ⟨hEwZFC, ew, hvw, hew, hiw, _, _, _, hCntBack, hCntEq, _, _, _⟩ :=
          closed_extension_l O hZFC hUw hω hc hbUw
        let Ew := extension_l M hZF B R z Uw
        let Jw := kpair_interpretation_l Ew (extension_ext_l O hZF hUw) (internal_pair_l O hZF hUw)
        have hEwZF := ZFC.models_zf_l hEwZFC
        obtain_dep ⟨Cw, hCwval⟩ := name_value_l (R := R) (z := z) (U := Uw) hτC
        have hρw := club_env4_val_l hZF (hvw ω c_ω hcω) (hvw W c_W hcW) hCwval (hvw S_cc c_S hcS)
        have hCEw : Cc_club_d Jw (ew ω) (ew W) Cw :=
          ((club_cc_disj_iff_l Jw hEwZF.1 _).mp
            ((forcing_truth_l O hZF hUw ψClub hψClub _ _ hρw).mp ⟨p₀, hp₀Uw, hForce⟩)).1
        have hAsubW : M.MemberSubset A_sub W := fun x hx => ((hXeq x).mp (hAsubX x hx)).2
        have hAwSub : Ew.MemberSubset (ew A_sub) (ew W) := fun y hy => by
          obtain ⟨x, hx, rfl⟩ := (hew A_sub y).mp hy
          exact (hew W (ew x)).mpr ⟨x, hAsubW x hx, rfl⟩
        obtain_dep ⟨Yw, hYwC, hAwYw⟩ := hCEw.unbounded (ew A_sub) hAwSub ((hCntEq A_sub).mpr hAsubCnt)
        obtain_dep ⟨A', hA'W, hA'Cnt, rfl⟩ := hCntBack W Yw (hCEw.members Yw hYwC).1 (hCEw.members Yw hYwC).2
        have hAsubA' : M.MemberSubset A_sub A' := fun x hx =>
          (image_member_l ew hiw hew).mp (hAwYw (ew x) ((hew A_sub (ew x)).mpr ⟨x, hx, rfl⟩))
        obtain_dep ⟨c_A', hc_A', _, _⟩ := zf_check_l M hZF hb A'
        obtain_dep ⟨r₁, hr₁Uw, hr₁Mem⟩ := (qval_mem_forcing_l O hZF hUw (hvw A' c_A' hc_A') hCwval).mpr hYwC
        obtain_dep ⟨w', hw'Uw, hw'w, hw'r₁⟩ := hUw.directed w r₁ hwUw hr₁Uw
        have hw'B := (hUw.proper w' hw'Uw).1
        have hw'z := (hUw.proper w' hw'Uw).2
        have hw'Mem : Mem_force_d M B R z w' c_A' τ_C :=
          ⟨hw'B, fun q' hq' => hr₁Mem.2 q' (below_trans_l O hr₁Mem.1 hq' ⟨hw'B, hw'z, hw'r₁⟩)⟩
        exact ⟨w', below_trans_l O hrB ⟨hw'B, hw'z, hw'w⟩ hwr,
          (hD_A w').mpr ⟨hw'B, hw'z, Or.inl ⟨A', (hPow_W A').mpr hA'W, hAsubA',
            (hGspec w' A').mpr ⟨hw'B, (hPow_W A').mpr hA'W,
              below_trans_l O hp₀b.1 ⟨hw'B, hw'z, hw'w⟩ hwp₀, hA'Cnt, c_A', hc_A', hw'Mem⟩⟩⟩⟩
      · exact ⟨r, below_refl_l O hrB hrz, (hD_A r).mpr ⟨hrB, hrz, Or.inr hCompat⟩⟩
    have hDAH : M.mem D_A H := ZF.h_subsets_l I hZF hχ.isLimitOrdinal hH hBH D_A fun r hr => ((hD_A r).mp hr).1
    have hDAN : M.mem D_A N := by
      let ρH : Env L_H 7 := (((((((⟨Fin.elim0, fun _ => ⟨D_A, hDAH⟩⟩ : Env L_H 0).push
        ⟨p₀, hSub.subset p₀ hp₀N⟩).push ⟨z, hSub.subset z hzN⟩).push
        ⟨R, hSub.subset R hRN⟩).push ⟨B, hBH⟩).push ⟨Pow_W, hSub.subset Pow_W hPowN⟩).push
        ⟨G_rel, hSub.subset G_rel hGN⟩).push ⟨A_sub, hSub.subset A_sub hAsubN⟩
      let ρN_st : Env L_N 7 := (((((((⟨Fin.elim0, fun _ => ⟨B, hBN⟩⟩ : Env L_N 0).push
        ⟨p₀, hp₀N⟩).push ⟨z, hzN⟩).push ⟨R, hRN⟩).push ⟨B, hBN⟩).push
        ⟨Pow_W, hPowN⟩).push ⟨G_rel, hGN⟩).push ⟨A_sub, hAsubN⟩
      let φDA : UnarySchema 7 := { code := closedₛ club_da_m }
      have hAtom (rH : L_H.Domain) :
          (L_H.mem rH ⟨B, hBH⟩ ∧ rH ≠ ⟨z, hSub.subset z hzN⟩ ∧
            ((∃ A' : L_H.Domain, L_H.mem A' ⟨Pow_W, hSub.subset Pow_W hPowN⟩ ∧
                L_H.MemberSubset ⟨A_sub, hSub.subset A_sub hAsubN⟩ A' ∧
                Entry_d L_H rH A' ⟨G_rel, hSub.subset G_rel hGN⟩) ∨
              ¬ ∃ w : L_H.Domain, L_H.mem w ⟨B, hBH⟩ ∧
                Below_d L_H ⟨B, hBH⟩ ⟨R, hSub.subset R hRN⟩ ⟨z, hSub.subset z hzN⟩ w rH ∧
                Below_d L_H ⟨B, hBH⟩ ⟨R, hSub.subset R hRN⟩ ⟨z, hSub.subset z hzN⟩ w ⟨p₀, hSub.subset p₀ hp₀N⟩)) ↔
          (M.mem rH.val B ∧ rH.val ≠ z ∧
            ((∃ A', M.mem A' Pow_W ∧ M.MemberSubset A_sub A' ∧ M.PairMember I rH.val A' G_rel) ∨
              ¬ ∃ w, Below_d M B R z w rH.val ∧ Below_d M B R z w p₀)) := by
        refine and_congr (smem_member_l I hSmem.1 hSmem.2 rH ⟨B, hBH⟩)
          (and_congr (not_congr Subtype.ext_iff) (or_congr ?_ (not_congr ?_)))
        · constructor
          · rintro ⟨A', hA'P, hSubAA', hEnt⟩
            exact ⟨A'.val, (smem_member_l I hSmem.1 hSmem.2 A' ⟨Pow_W, hSub.subset Pow_W hPowN⟩).mp hA'P,
              fun x hx => (smem_subset_l I hSmem.1 hSmem.2 hHtr ⟨A_sub, hSub.subset A_sub hAsubN⟩ A').mp hSubAA' x hx,
              (prep_pm_iff_l hZF.1 I G_rel rH.val A'.val).mpr
                ((smem_entry_l I hSmem.1 hSmem.2 hHtr rH A' ⟨G_rel, hSub.subset G_rel hGN⟩).mp hEnt)⟩
          · rintro ⟨A', hA'P, hSubAA', hPair⟩
            let A'H : L_H.Domain := ⟨A', hHtr Pow_W (hSub.subset Pow_W hPowN) A' hA'P⟩
            exact ⟨A'H, (smem_member_l I hSmem.1 hSmem.2 A'H ⟨Pow_W, hSub.subset Pow_W hPowN⟩).mpr hA'P,
              (smem_subset_l I hSmem.1 hSmem.2 hHtr ⟨A_sub, hSub.subset A_sub hAsubN⟩ A'H).mpr hSubAA',
              (smem_entry_l I hSmem.1 hSmem.2 hHtr rH A'H ⟨G_rel, hSub.subset G_rel hGN⟩).mpr
                ((prep_pm_iff_l hZF.1 I G_rel rH.val A').mp hPair)⟩
        · constructor
          · rintro ⟨w, _, hwr, hwp₀⟩
            exact ⟨w.val,
              (smem_below_l I hSmem.1 hSmem.2 hHtr ⟨B, hBH⟩ ⟨R, hSub.subset R hRN⟩ ⟨z, hSub.subset z hzN⟩ w rH).mp hwr,
              (smem_below_l I hSmem.1 hSmem.2 hHtr ⟨B, hBH⟩ ⟨R, hSub.subset R hRN⟩ ⟨z, hSub.subset z hzN⟩ w ⟨p₀, hSub.subset p₀ hp₀N⟩).mp hwp₀⟩
          · rintro ⟨w, hwr, hwp₀⟩
            let wH : L_H.Domain := ⟨w, hHtr B hBH w hwr.1⟩
            exact ⟨wH, (smem_member_l I hSmem.1 hSmem.2 wH ⟨B, hBH⟩).mpr hwr.1,
              (smem_below_l I hSmem.1 hSmem.2 hHtr ⟨B, hBH⟩ ⟨R, hSub.subset R hRN⟩ ⟨z, hSub.subset z hzN⟩ wH rH).mpr hwr,
              (smem_below_l I hSmem.1 hSmem.2 hHtr ⟨B, hBH⟩ ⟨R, hSub.subset R hRN⟩ ⟨z, hSub.subset z hzN⟩ wH ⟨p₀, hSub.subset p₀ hp₀N⟩).mpr hwp₀⟩
      have hDA_bridge (D' : L_H.Domain) : φDA.denote ρH D' ↔
          ∀ r, M.mem r D'.val ↔ M.mem r B ∧ r ≠ z ∧
            ((∃ A', M.mem A' Pow_W ∧ M.MemberSubset A_sub A' ∧ M.PairMember I r A' G_rel) ∨
              ¬ ∃ w, Below_d M B R z w r ∧ Below_d M B R z w p₀) := by
        have hR : φDA.denote ρH D' ↔ Club_da_d D' ⟨A_sub, hSub.subset A_sub hAsubN⟩
            ⟨G_rel, hSub.subset G_rel hGN⟩ ⟨Pow_W, hSub.subset Pow_W hPowN⟩
            ⟨B, hBH⟩ ⟨R, hSub.subset R hRN⟩ ⟨z, hSub.subset z hzN⟩ ⟨p₀, hSub.subset p₀ hp₀N⟩ :=
          readₛ club_da_sat_l hExtH (ρH.push D')
        refine hR.trans ⟨fun h r => ⟨fun hr => ?_, fun hr => ?_⟩, fun h rH => ?_⟩
        · let rH : L_H.Domain := ⟨r, hHtr D'.val D'.property r hr⟩
          exact (hAtom rH).mp ((h rH).mp ((smem_member_l I hSmem.1 hSmem.2 rH D').mpr hr))
        · let rH : L_H.Domain := ⟨r, hHtr B hBH r hr.1⟩
          exact (smem_member_l I hSmem.1 hSmem.2 rH D').mp ((h rH).mpr ((hAtom rH).mpr hr))
        · exact (smem_member_l I hSmem.1 hSmem.2 rH D').trans ((h rH.val).trans (hAtom rH).symm)
      exact club_mem_of_unique_schema_l I hZF hω hSub hElem φDA ρH ρN_st
        (fun ⟨k, _⟩ => by
          match k with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl)
        hDAH ((hDA_bridge ⟨D_A, hDAH⟩).mpr hD_A)
        (fun D' hSat => hZF.1.eq_of_same_members D'.val D_A fun r =>
          ((hDA_bridge D').mp hSat r).trans (hD_A r).symm)
    obtain_dep ⟨s, hsN, hsDA, hsU'⟩ := mstr_generic_l hZF hU' hqU' hmstr hDAN hDA_dense
    obtain_dep ⟨_, _, hsMid⟩ := (hD_A s).mp hsDA
    have hsCompat : ∃ w, Below_d M B R z w s ∧ Below_d M B R z w p₀ := by
      obtain_dep ⟨w, hwU', hws, hwp₀⟩ := hU'.directed s p₀ hsU' hp₀U'
      exact ⟨w, ⟨(hU'.proper w hwU').1, (hU'.proper w hwU').2, hws⟩,
        ⟨(hU'.proper w hwU').1, (hU'.proper w hwU').2, hwp₀⟩⟩
    rcases hsMid with ⟨A'₀, hA'₀P, hSubA'₀, hPair₀⟩ | hAbs
    · let ρH' : Env L_H 4 := ((((⟨Fin.elim0, fun _ => ⟨s, hSub.subset s hsN⟩⟩ : Env L_H 0).push
        ⟨G_rel, hSub.subset G_rel hGN⟩).push ⟨Pow_W, hSub.subset Pow_W hPowN⟩).push
        ⟨A_sub, hSub.subset A_sub hAsubN⟩).push ⟨s, hSub.subset s hsN⟩
      let ρN' : Env L_N 4 := ((((⟨Fin.elim0, fun _ => ⟨s, hsN⟩⟩ : Env L_N 0).push
        ⟨G_rel, hGN⟩).push ⟨Pow_W, hPowN⟩).push ⟨A_sub, hAsubN⟩).push ⟨s, hsN⟩
      let φA' : UnarySchema 4 := { code := closedₛ club_da_wit_m }
      have hA'Sat (A' : L_H.Domain) : φA'.denote ρH' A' ↔
          M.mem A'.val Pow_W ∧ M.MemberSubset A_sub A'.val ∧ M.PairMember I s A'.val G_rel := by
        have hR : φA'.denote ρH' A' ↔ Club_da_wit_d A' ⟨s, hSub.subset s hsN⟩
            ⟨A_sub, hSub.subset A_sub hAsubN⟩ ⟨Pow_W, hSub.subset Pow_W hPowN⟩ ⟨G_rel, hSub.subset G_rel hGN⟩ :=
          readₛ club_da_wit_sat_l hExtH (ρH'.push A')
        exact hR.trans (and_congr (smem_member_l I hSmem.1 hSmem.2 A' ⟨Pow_W, hSub.subset Pow_W hPowN⟩)
          (and_congr (smem_subset_l I hSmem.1 hSmem.2 hHtr ⟨A_sub, hSub.subset A_sub hAsubN⟩ A')
            ((smem_entry_l I hSmem.1 hSmem.2 hHtr ⟨s, hSub.subset s hsN⟩ A' ⟨G_rel, hSub.subset G_rel hGN⟩).trans
              (prep_pm_iff_l hZF.1 I G_rel s A'.val).symm)))
      let A'₀H : L_H.Domain := ⟨A'₀, hHtr Pow_W (hSub.subset Pow_W hPowN) A'₀ hA'₀P⟩
      obtain ⟨A'_N, hA'NSat⟩ := selem_witness_l I hZF hω hSub hElem φA' ρH' ρN'
        (fun ⟨k, _⟩ => by match k with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl)
        ⟨A'₀H, (hA'Sat A'₀H).mpr ⟨hA'₀P, hSubA'₀, hPair₀⟩⟩
      obtain_dep ⟨hA'Pow, hA'Sub, hA'Pair⟩ := (hA'Sat ⟨A'_N.val, hSub.subset A'_N.val A'_N.property⟩).mp hA'NSat
      obtain_dep ⟨_, _, _, hA'Cnt, c_A', hc_A', hMemF⟩ := (hGspec s A'_N.val).mp hA'Pair
      have hA'W : M.MemberSubset A'_N.val W := (hPow_W A'_N.val).mp hA'Pow
      have hA'SubN : M.MemberSubset A'_N.val N := selem_countable_subset_l I
        (fun x y => hSmem.2 x y) hZFC hω hχ hωχ hH hSub hElem
        (hSeedN ω (hSubS67 ω ((hS6 ω).mpr (Or.inl ((hS5 ω).mpr (Or.inr rfl))))))
        A'_N.property hA'Cnt
      exact ⟨A'_N.val, A'_N.property, hA'Sub, fun x hx => (hXeq x).mpr ⟨hA'SubN x hx, hA'W x hx⟩,
        (qval_mem_forcing_l O hZF hU' (hv' A'_N.val c_A' hc_A') hC_E'val).mp ⟨s, hsU', hMemF⟩⟩
    · exact False.elim (hAbs hsCompat)
  letₛ 𝒜 := ⟪Z ∈ (e' N) | Z ∈ C_E' ∧ Z ⊆ ⌜e' X⌝ₛ⟫
  have h𝒜Sub : E'.MemberSubset 𝒜 C_E' := fun Z hZ => ((h𝒜 Z).mp hZ).2.1
  have h𝒜Cnt : E'.CardinalLessOrEqual J' 𝒜 (e' ω) := by
    letₛ f_inc := ⟪𝒜 ↪ (e' N)⟫ using J' via (fun Z hZ => ((h𝒜 Z).mp hZ).1)
    balance [ZF.exists_compositionInjection] via [(hCntEq' N).mpr hNCnt]
  have h𝒜Ne : ∃ a, E'.mem a 𝒜 := by
    letₛ e_inj := ⟪e_empty ↪ ω⟫ using I via (fun x hx => False.elim (he_empty x hx))
    obtain_dep ⟨A', hA'N, _, hA'X, hA'CE⟩ := hClaim e_empty heEmptyN (fun x hx => False.elim (he_empty x hx)) ⟨e_inj, he_inj⟩
    refine ⟨e' A', (h𝒜 _).mpr ⟨(he' N (e' A')).mpr ⟨A', hA'N, rfl⟩, hA'CE, fun y hy => ?_⟩⟩
    obtain ⟨x, hx, rfl⟩ := (he' A' y).mp hy
    exact (he' X (e' x)).mpr ⟨x, hA'X x hx, rfl⟩
  have h𝒜Dir : ∀ a b, E'.mem a 𝒜 → E'.mem b 𝒜 →
      ∃ c, E'.mem c 𝒜 ∧ E'.MemberSubset a c ∧ E'.MemberSubset b c := by
    intro a b ha hb_mem
    obtain ⟨A₁, hA₁N, rfl⟩ := (he' N a).mp ((h𝒜 a).mp ha).1
    obtain ⟨A₂, hA₂N, rfl⟩ := (he' N b).mp ((h𝒜 b).mp hb_mem).1
    have hA₁X : M.MemberSubset A₁ X := fun x hx =>
      (image_member_l e' hi' he').mp (((h𝒜 (e' A₁)).mp ha).2.2 (e' x) ((he' A₁ (e' x)).mpr ⟨x, hx, rfl⟩))
    have hA₂X : M.MemberSubset A₂ X := fun x hx =>
      (image_member_l e' hi' he').mp (((h𝒜 (e' A₂)).mp hb_mem).2.2 (e' x) ((he' A₂ (e' x)).mpr ⟨x, hx, rfl⟩))
    letₛ U_ab := ⟪A₁ ∪ A₂⟫
    have hU_H := club_h_union_pair_mem_l hZFC hω hχ hωχ hH
      (hSub.subset A₁ hA₁N) (hSub.subset A₂ hA₂N) hU_ab
    let ρU : Env L_H 2 := ((⟨Fin.elim0, fun _ => ⟨A₁, hSub.subset A₁ hA₁N⟩⟩ : Env L_H 0).push
      ⟨A₂, hSub.subset A₂ hA₂N⟩).push ⟨A₁, hSub.subset A₁ hA₁N⟩
    let ρUN : Env L_N 2 := ((⟨Fin.elim0, fun _ => ⟨A₁, hA₁N⟩⟩ : Env L_N 0).push
      ⟨A₂, hA₂N⟩).push ⟨A₁, hA₁N⟩
    let φU : UnarySchema 2 := { code := closedₛ club_union_wit_m }
    have hUSat (U' : L_H.Domain) : φU.denote ρU U' ↔
        M.MemberSubset A₁ U'.val ∧ M.MemberSubset A₂ U'.val ∧
          ∀ x, M.mem x U'.val → M.mem x A₁ ∨ M.mem x A₂ := by
      have hR : φU.denote ρU U' ↔ Club_union_wit_d U' ⟨A₁, hSub.subset A₁ hA₁N⟩ ⟨A₂, hSub.subset A₂ hA₂N⟩ :=
        readₛ club_union_wit_sat_l ((ρU.push U'))
      refine hR.trans (and_congr (smem_subset_l I hSmem.1 hSmem.2 hHtr ⟨A₁, hSub.subset A₁ hA₁N⟩ U')
        (and_congr (smem_subset_l I hSmem.1 hSmem.2 hHtr ⟨A₂, hSub.subset A₂ hA₂N⟩ U')
          ⟨fun h x hx => let xH : L_H.Domain := ⟨x, hHtr U'.val U'.property x hx⟩
              (h xH ((smem_member_l I hSmem.1 hSmem.2 xH U').mpr hx)).imp
                (smem_member_l I hSmem.1 hSmem.2 xH ⟨A₁, hSub.subset A₁ hA₁N⟩).mp
                (smem_member_l I hSmem.1 hSmem.2 xH ⟨A₂, hSub.subset A₂ hA₂N⟩).mp,
            fun h xH hx => (h xH.val ((smem_member_l I hSmem.1 hSmem.2 xH U').mp hx)).imp
              (smem_member_l I hSmem.1 hSmem.2 xH ⟨A₁, hSub.subset A₁ hA₁N⟩).mpr
              (smem_member_l I hSmem.1 hSmem.2 xH ⟨A₂, hSub.subset A₂ hA₂N⟩).mpr⟩))
    have hUN : M.mem U_ab N := club_mem_of_unique_schema_l I hZF hω hSub hElem φU ρU ρUN
      (fun ⟨k, _⟩ => by match k with | 0 => rfl | 1 => rfl) hU_H
      ((hUSat ⟨U_ab, hU_H⟩).mpr ⟨fun x hx => (hU_ab x).mpr (Or.inl hx),
        fun x hx => (hU_ab x).mpr (Or.inr hx), fun x hx => (hU_ab x).mp hx⟩)
      (fun U' hSat => let ⟨h1, h2, h3⟩ := (hUSat U').mp hSat
        hZF.1.eq_of_same_members U'.val U_ab fun x => ⟨fun hx => (hU_ab x).mpr (h3 x hx),
          fun hx => ((hU_ab x).mp hx).elim (h1 x) (h2 x)⟩)
    obtain_dep ⟨fX, hfX⟩ := (hSsub X hXS).2
    letₛ i₁ := ⟪A₁ ↪ X⟫ using I via hA₁X
    letₛ i₂ := ⟪A₂ ↪ X⟫ using I via hA₂X
    have hA₁Cnt : M.CardinalLessOrEqual I A₁ ω := by balance [ZF.exists_compositionInjection]
    have hA₂Cnt : M.CardinalLessOrEqual I A₂ ω := by balance [ZF.exists_compositionInjection]
    have hUCnt : M.CardinalLessOrEqual I U_ab ω := by balance [ZF.countable_union_two_l]
    obtain_dep ⟨A', hA'N, hUA', hA'X, hA'CE⟩ :=
      hClaim U_ab hUN (fun x hx => ((hU_ab x).mp hx).elim (hA₁X x) (hA₂X x)) hUCnt
    refine ⟨e' A', (h𝒜 _).mpr ⟨(he' N (e' A')).mpr ⟨A', hA'N, rfl⟩, hA'CE, fun y hy => ?_⟩,
      fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := (he' A' y).mp hy; exact (he' X (e' x)).mpr ⟨x, hA'X x hx, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := (he' A₁ y).mp hy
      exact (he' A' (e' x)).mpr ⟨x, hUA' x ((hU_ab x).mpr (Or.inl hx)), rfl⟩
    · obtain ⟨x, hx, rfl⟩ := (he' A₂ y).mp hy
      exact (he' A' (e' x)).mpr ⟨x, hUA' x ((hU_ab x).mpr (Or.inr hx)), rfl⟩
  have hUnion : E'.IsUnionOf (e' X) 𝒜 := fun y => by
    constructor
    · intro hy
      obtain ⟨x, hxX, rfl⟩ := (he' X y).mp hy
      have hxN : M.mem x N := ((hXeq x).mp hxX).1
      letₛ sx := ⟪{x}⟫
      have hsxPair : Pair_d M sx x x := fun u => (hsx u).trans ⟨Or.inl, fun e => e.elim id id⟩
      have hsxH : M.mem sx H := by balance [ZFC.h_pair_l, hSub.subset]
      let ρSx : Env L_H 1 := (⟨Fin.elim0, fun _ => ⟨x, hSub.subset x hxN⟩⟩ : Env L_H 0).push ⟨x, hSub.subset x hxN⟩
      let ρSxN : Env L_N 1 := (⟨Fin.elim0, fun _ => ⟨x, hxN⟩⟩ : Env L_N 0).push ⟨x, hxN⟩
      let φSx : UnarySchema 1 := { code := closedₛ club_singleton_wit_m }
      have hSxSat (s' : L_H.Domain) : φSx.denote ρSx s' ↔
          M.mem x s'.val ∧ ∀ u, M.mem u s'.val → u = x := by
        have hR : φSx.denote ρSx s' ↔ Club_singleton_wit_d s' ⟨x, hSub.subset x hxN⟩ :=
          readₛ club_singleton_wit_sat_l hExtH (ρSx.push s')
        refine hR.trans (and_congr (smem_member_l I hSmem.1 hSmem.2 ⟨x, hSub.subset x hxN⟩ s')
          ⟨fun h u hu => let uH : L_H.Domain := ⟨u, hHtr s'.val s'.property u hu⟩
              congrArg Subtype.val (h uH ((smem_member_l I hSmem.1 hSmem.2 uH s').mpr hu)),
            fun h uH hu => Subtype.ext (h uH.val ((smem_member_l I hSmem.1 hSmem.2 uH s').mp hu))⟩)
      have hsxN : M.mem sx N := club_mem_of_unique_schema_l I hZF hω hSub hElem φSx ρSx ρSxN
        (fun i => Fin.cases rfl (fun j => j.elim0) i) hsxH ((hSxSat ⟨sx, hsxH⟩).mpr ⟨(hsx x).mpr rfl, fun u hu => (hsx u).mp hu⟩)
        (fun s' hSat => let ⟨h1, h2⟩ := (hSxSat s').mp hSat
          hZF.1.eq_of_same_members s'.val sx fun u => ⟨fun hu => (hsx u).mpr (h2 u hu), fun hu => ((hsx u).mp hu) ▸ h1⟩)
      have hsxX : M.MemberSubset sx X := fun u hu => ((hsx u).mp hu) ▸ hxX
      obtain_dep ⟨fX, hfX⟩ := (hSsub X hXS).2
      letₛ isx := ⟪sx ↪ X⟫ using I via hsxX
      have hsxCnt : M.CardinalLessOrEqual I sx ω := by balance [ZF.exists_compositionInjection]
      obtain_dep ⟨A', hA'N, hsxA', hA'X, hA'CE⟩ := hClaim sx hsxN hsxX hsxCnt
      refine ⟨e' A', (h𝒜 _).mpr ⟨(he' N (e' A')).mpr ⟨A', hA'N, rfl⟩, hA'CE, fun w hw => ?_⟩,
        (he' A' (e' x)).mpr ⟨x, hsxA' x ((hsx x).mpr rfl), rfl⟩⟩
      obtain ⟨u, hu, rfl⟩ := (he' A' w).mp hw
      exact (he' X (e' u)).mpr ⟨u, hA'X u hu, rfl⟩
    · rintro ⟨Z, hZ, hyZ⟩
      exact ((h𝒜 Z).mp hZ).2.2 y hyZ
  have heXC := ZFC.cc_club_directed_l J' hE'ZFC hE'ω hCE' h𝒜Sub h𝒜Cnt h𝒜Ne h𝒜Dir hUnion
  exact hNoMeet' ⟨e' X, heXC, (he' S_cc (e' X)).mpr ⟨X, hXS, rfl⟩⟩

/-- 在任意 ZFC 模型中，`ω`-闭力迫保持地模型内部可数子集族的平稳性。 -/
theoremₛ closed_preserves_cc_stationary_l .. {B R z}
    (O hZFC) {U}
    (hU : Generic_d M B R z U) {ω W b S_cc}
    (hω hc)
    (hb : U b)
    (e : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B R z U).Domain)
    (_hi : Function.Injective e)
    (_he : ∀ a y, (extension_l M (ZFC.models_zf_l hZFC) B R z U).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (hv : ∀ a s, Check_d M b a s → Qval_d M B R z U s (e a))
    (hSsub hSstat)
    {C_E}
    (hCE : Cc_club_d (kpair_interpretation_l (extension_l M (ZFC.models_zf_l hZFC) B R z U)
      (extension_ext_l O (ZFC.models_zf_l hZFC) hU) (internal_pair_l O (ZFC.models_zf_l hZFC) hU))
      (e ω) (e W) C_E) :
    ∃ X_E, (extension_l M (ZFC.models_zf_l hZFC) B R z U).mem X_E C_E ∧
      (extension_l M (ZFC.models_zf_l hZFC) B R z U).mem X_E (e S_cc) := by
  classical
  apply Classical.byContradiction
  intro hNoMeet
  let hZF := ZFC.models_zf_l hZFC
  let E := extension_l M hZF B R z U
  let J := kpair_interpretation_l E (extension_ext_l O hZF hU) (internal_pair_l O hZF hU)
  have hEZFC := preserves_zfc_l O hZFC hU
  have hEZF := ZFC.models_zf_l hEZFC
  have hbB : M.mem b B := (hU.proper b hb).1
  obtain_dep ⟨τ_C, hτC_name, hτC_val⟩ := value_name_l (R := R) (z := z) (U := U) C_E
  obtain_dep ⟨c_ω, hcω, hcω_name, _⟩ := zf_check_l M hZF hbB ω
  obtain_dep ⟨c_W, hcW, hcW_name, _⟩ := zf_check_l M hZF hbB W
  obtain_dep ⟨c_S, hcS, hcS_name, _⟩ := zf_check_l M hZF hbB S_cc
  let ψIn : Formula 1 4 := club_cc_disj_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have hψInClosed : ψIn.FreeClosed := club_cc_disj_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  let ρIn : Env M 4 := club_env4_d c_ω c_W τ_C c_S
  let ηIn : Env E 4 := club_env4_d (e ω) (e W) C_E (e S_cc)
  have hρInName : ∀ t : Term 4, Name_d M B (t.eval ρIn) := fun t => by
    cases t with
    | free _ => exact hcω_name
    | bound i => exact Fin.cases hcω_name (Fin.cases hcW_name (Fin.cases hτC_name (fun _ => hcS_name))) i
  have hρInVal := club_env4_val_l hZF (hv ω c_ω hcω) (hv W c_W hcW) hτC_val (hv S_cc c_S hcS)
  have hηSat : Formula.satisfies ηIn ψIn :=
    (club_cc_disj_iff_l J hEZF.1 _).mpr ⟨hCE, hNoMeet⟩
  obtain_dep ⟨q_bad, hq_badU, hq_badFor⟩ := (forcing_truth_l O hZF hU ψIn hψInClosed ρIn ηIn hρInVal).mpr hηSat
  obtain_dep ⟨p₀, hp₀U, hp₀q, hp₀b⟩ := hU.directed q_bad b hq_badU hb
  have hp₀B := (hU.proper p₀ hp₀U).1
  have hp₀z := (hU.proper p₀ hp₀U).2
  have hp₀Force : Forces_d M B R z ψIn ρIn p₀ :=
    (forces_regular_l O hZF ψIn ρIn hρInName).1 q_bad p₀ (hU.proper q_bad hq_badU).1 ⟨hp₀B, hp₀z, hp₀q⟩ hq_badFor
  let ρ : Env M 12 := club_env12_d B R z ω W S_cc b p₀ τ_C c_ω c_W c_S
  have hFreeEq (K : Structure.{u}) (hK : K.Models ZFC) (η : Env K 12) :
      Forces_d K (η.bound 0) (η.bound 1) (η.bound 2) ψIn
        ⟨Surface.sp_cons (η.bound 9) (Surface.sp_cons (η.bound 10)
          (Surface.sp_cons (η.bound 8) (fun _ : Fin 1 => η.bound 11))), fun _ => η.bound 9⟩
        (η.bound 7) ↔
      Forces_d K (η.bound 0) (η.bound 1) (η.bound 2) ψIn
        (club_env4_d (η.bound 9) (η.bound 10) (η.bound 8) (η.bound 11)) (η.bound 7) :=
    forces_env_l (B := η.bound 0) (R := η.bound 1) (z := η.bound 2) hK.1 ψIn hψInClosed
      _ _ (fun i => Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) i) _
  have hFalse : Formula.satisfies ρ (.neg .truth) := by
    apply FirstOrderSemantics.countable_consequence_l (Γ := ZFC) club_bad_m (.neg .truth)
      club_bad_m_freeClosed (by simp only [Definitional.Formula.FreeClosed])
      (fun K hK enumK hEnumK η hη => by
        let I_K := kpair_interpretation_l K hK.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hK)))
        obtain_dep ⟨OK, hωK, hcK, hSubK, hStatK, hbBK, hp₀bK, hτK, hcωK, hcWK, hcSK, hForceK⟩ :=
          (club_bad_sat_l I_K hK.1 η).mp hη
        exact (Formula.satisfies_neg_iff _ _).mpr fun _ =>
          closed_preserves_cc_stationary_countable_l hK enumK hEnumK OK hωK hcK hSubK
            (fun C hC => hStatK C ((club_cc_native_iff_l I_K).mpr hC))
            hbBK hp₀bK hτK hcωK hcWK hcSK ((hFreeEq K hK η).mp hForceK))
      hZFC ρ ((club_bad_sat_l (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP hZF)))
        hZFC.1 ρ).mpr ⟨O, hω, hc, hSsub, fun C hC => hSstat C ((club_cc_native_iff_l _).mp hC),
          hbB, ⟨hp₀B, hp₀z, hp₀b⟩, hτC_name, hcω, hcW, hcS, (hFreeEq M hZFC ρ).mpr hp₀Force⟩)
  exact (Formula.satisfies_neg_iff _ _).mp hFalse ((Formula.satisfies_truth_iff _).mpr trivial)

end ClosedPreservesCcStationary

section BijCcToOc

/-- 给定双向满射 `f : κ ↔ H`，将 `H` 上的 `Cc`-平稳集转化为 `κ` 上的序数平稳集 `Oc_stationary_d κ`。 -/
theoremₛ bij_cc_to_oc_stationary_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω κ H f S_cc : M.Domain}
    (hω : M.IsOmega ω)
    (hκ : M.IsHartogsNumber (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) κ ω)
    (hf : M.IsSetBijectionFromTo (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) f κ H)
    (_hSsub : ∀ Z, M.mem Z S_cc → M.MemberSubset Z H ∧
      M.CardinalLessOrEqual (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) Z ω)
    (hSstat : ∀ K, Cc_club_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω H K →
      ∃ Z, M.mem Z K ∧ M.mem Z S_cc) :
    ∃ T, Ideal.Oc_stationary_d κ T ∧
      ∀ α, M.mem α T ↔ M.mem α κ ∧ ∃ Z, M.mem Z S_cc ∧
        ∀ x, M.mem x Z ↔ ∃ ξ, M.mem ξ α ∧
          M.PairMember (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ξ x f := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  have hωκ : M.mem ω κ := (hκ.2 ω (hω.isOrdinal hKP)).mpr (ZF.exists_inclusionInjection hZF I fun _ h => h)
  have hωInf : M.IsInfiniteCardinal I ω ω :=
    ⟨ZF.omega_cardinal_l I hZF hω, ZF.exists_inclusionInjection hZF I fun _ h => h⟩
  have hκReg : M.IsRegularCardinal I κ := by balance [ZFC.hartogs_regular_l]
  letₛ T := ⟪α ∈ κ | ∃ Z ∈ S_cc, ∀ x, x ∈ Z ↔ ∃ ξ ∈ α, ⟨ξ, x⟩[_] ∈ f⟫ using I
  refine ⟨T, ⟨fun α hα => ((hT α).mp hα).1, fun C hC => ?_⟩, hT⟩
  letₛ K_C := ⟪Z ∈ 𝒫(H) | ∃ α ∈ C, ∀ x, x ∈ Z ↔ ∃ ξ ∈ α, ⟨ξ, x⟩[_] ∈ f⟫ using I
  have hImExists α (_ : M.mem α κ) : ∃ Z, M.MemberSubset Z H ∧
      ∀ x, M.mem x Z ↔ ∃ ξ, M.mem ξ α ∧ M.PairMember I ξ x f := by
    letₛ Z₀ := ⟪x ∈ H | ∃ ξ ∈ α, ⟨ξ, x⟩[_] ∈ f⟫ using I
    exact ⟨Z₀, fun x hx => ((hZ₀ x).mp hx).1, fun x => (hZ₀ x).trans
      ⟨And.right, fun ⟨ξ, hξ, hpf⟩ => ⟨hf.1.1.output_mem_of_pairMember hpf, ξ, hξ, hpf⟩⟩⟩
  have hKC_club : Cc_club_d I ω H K_C := by
    refine ⟨fun Z hZ => ?_, fun A hAH hAc => ?_, fun g N hg _ hu => ?_⟩
    · obtain_dep ⟨hZH, α, hαC, hZeq⟩ := (hK_C Z).mp hZ
      have hακ := hC.1.1 α hαC
      obtain ⟨gα, hgα⟩ := (hκ.2 α (hκ.1.mem hακ)).mp hακ
      let ρInv : Env M 2 := ((⟨Fin.elim0, fun _ => α⟩ : Env M 0).push f).push α
      let φInv : BinarySchema 2 := { code := closedₛ bij_inv_m }
      have hInvSpec x ξ : φInv.denote ρInv x ξ ↔ Bij_inv_d I ξ x α f :=
        readₛ bij_inv_sat_l I ((ρInv.push x).push ξ)
      obtain_dep ⟨gZ, hgZ, hgZspec⟩ := ZFC.uniformize_formula_l I hZFC φInv ρInv (X := Z) (Y := α) (fun x hx => by
        obtain_dep ⟨ξ, hξ, hfx⟩ := (hZeq x).mp hx
        exact ⟨ξ, hξ, (hInvSpec x ξ).mpr ⟨hξ, hfx⟩⟩)
      have hInj : M.IsSetInjectionFromTo I gZ Z α := ⟨hgZ, fun x₁ x₂ ξ hx₁ hx₂ => by
        have h1 := (hInvSpec x₁ ξ).mp (hgZspec x₁ ξ hx₁)
        have h2 := (hInvSpec x₂ ξ).mp (hgZspec x₂ ξ hx₂)
        balance [hf.1.1.1.2, h1.2, h2.2]⟩
      exact ⟨hZH, by balance [ZF.exists_compositionInjection]⟩
    · letₛ B_A := ⟪ξ ∈ κ | ∃ x ∈ A, ⟨ξ, x⟩[_] ∈ f⟫ using I
      let ρSurj : Env M 1 := (⟨Fin.elim0, fun _ => f⟩ : Env M 0).push f
      let φSurj : BinarySchema 1 := { code := closedₛ bij_surj_m }
      have hSurjSpec x ξ : φSurj.denote ρSurj x ξ ↔ Bij_surj_d I ξ x f :=
        readₛ bij_surj_sat_l I ((ρSurj.push x).push ξ)
      obtain_dep ⟨hAB, hhAB, hhSpec⟩ := ZFC.uniformize_formula_l I hZFC φSurj ρSurj (X := A) (Y := B_A) (fun x hx => by
        obtain_dep ⟨ξ, hξκ, hξx⟩ := hf.2 x (hAH x hx)
        exact ⟨ξ, (hB_A ξ).mpr ⟨hξκ, x, hx, hξx⟩, (hSurjSpec x ξ).mpr hξx⟩)
      have hhSurj : M.IsSetSurjectiveOnto I hAB A B_A := fun ξ hξ => by
        obtain_dep ⟨_, x, hxA, hfx⟩ := (hB_A ξ).mp hξ
        obtain_dep ⟨ξ', _, hxξ'⟩ := hhAB.2.2 x hxA
        exact ⟨x, hxA, (hf.1.2 ξ ξ' x hfx ((hSurjSpec x ξ').mp (hhSpec x ξ' hxξ'))) ▸ hxξ'⟩
      obtain_dep ⟨fCnt, hfCnt⟩ := hAc
      have hBACnt : M.CardinalLessOrEqual I B_A ω := by
        balance [ZF.exists_compositionInjection] via [ZFC.surjection_bound_l I hZFC hhAB hhSurj]
      obtain_dep ⟨β₀, hβ₀κ, hBound⟩ := (ZF.small_subset_bounded_l I hZF hκReg
        (fun ξ hξ => ((hB_A ξ).mp hξ).1) hωκ hBACnt).exists_bound
      obtain_dep ⟨β, hβκ, hβ₀β⟩ := hκReg.isLimitOrdinal.2.2 β₀ hβ₀κ
      obtain_dep ⟨α, hαC, hβα⟩ := hC.2 β hβκ
      have hακ := hC.1.1 α hαC
      obtain_dep ⟨Z, hZH, hZeq⟩ := hImExists α hακ
      refine ⟨Z, (hK_C Z).mpr ⟨hZH, α, hαC, hZeq⟩, fun x hxA => (hZeq x).mpr ?_⟩
      obtain_dep ⟨ξ, hξκ, hξx⟩ := hf.2 x (hAH x hxA)
      have hξBA := (hB_A ξ).mpr ⟨hξκ, x, hxA, hξx⟩
      have hξβ : M.mem ξ β := (hBound ξ hξBA).elim (fun e => e ▸ hβ₀β)
        (fun hlt => (hκ.1.mem hβκ).transitive β₀ hβ₀β ξ hlt)
      exact ⟨ξ, (hκ.1.mem hακ).transitive β hβα ξ hξβ, hξx⟩
    · let ρIdx : Env M 3 := (((⟨Fin.elim0, fun _ => f⟩ : Env M 0).push f).push C).push g
      let φIdx : BinarySchema 3 := { code := closedₛ bij_idx_m }
      have hIdx i α : φIdx.denote ρIdx i α ↔ Bij_idx_d I α i g C f :=
        readₛ bij_idx_sat_l I ((ρIdx.push i).push α)
      obtain_dep ⟨hseq, hhseq, hhSpec⟩ := ZFC.uniformize_formula_l I hZFC φIdx ρIdx (X := ω) (Y := C) (fun i hi => by
        obtain_dep ⟨U, hUKC, hiU⟩ := hg.2.2 i hi
        obtain_dep ⟨_, α, hαC, hUeq⟩ := (hK_C U).mp hUKC
        exact ⟨α, hαC, (hIdx i α).mpr ⟨U, hiU, hαC, hUeq⟩⟩)
      letₛ A_ord := ⟪ranₛ(hseq)⟫
      have hAC : M.MemberSubset A_ord C := fun α hα =>
        let ⟨_, hiα⟩ := (hA_ord α).mp hα
        ((hIdx _ α).mp (hhSpec _ α hiα)).choose_spec.2.1
      have hAκ : M.MemberSubset A_ord κ := fun α hα => hC.1.1 α (hAC α hα)
      have hNeqZ {α₀ Z₀ : M.Domain}
          (hZ₀eq : ∀ x, M.mem x Z₀ ↔ ∃ ξ, M.mem ξ α₀ ∧ M.PairMember I ξ x f)
          (hAllLe : ∀ α, M.mem α A_ord → ∀ ξ, M.mem ξ α → M.mem ξ α₀)
          (hAllCov : ∀ ξ, M.mem ξ α₀ → ∃ α, M.mem α A_ord ∧ M.mem ξ α) : N = Z₀ :=
        hZF.1.eq_of_same_members N Z₀ fun x => ⟨fun hx => by
          obtain_dep ⟨i, U, hiU, hxU⟩ := (hu x).mp hx
          obtain_dep ⟨α, _, hiα⟩ := hhseq.2.2 i (hg.input_mem_of_pairMember hiU)
          obtain_dep ⟨U', hiU', _, hU'eq⟩ := (hIdx i α).mp (hhSpec i α hiα)
          have rflU := hg.1.2 i U U' hiU hiU'
          subst U'
          obtain_dep ⟨ξ, hξα, hfx⟩ := (hU'eq x).mp hxU
          exact (hZ₀eq x).mpr ⟨ξ, hAllLe α ((hA_ord α).mpr ⟨i, hiα⟩) ξ hξα, hfx⟩,
          fun hx => by
            obtain_dep ⟨ξ, hξα₀, hfx⟩ := (hZ₀eq x).mp hx
            obtain_dep ⟨α, hαA, hξα⟩ := hAllCov ξ hξα₀
            obtain ⟨i, hiα⟩ := (hA_ord α).mp hαA
            obtain_dep ⟨U, hiU, _, hUeq⟩ := (hIdx i α).mp (hhSpec i α hiα)
            exact (hu x).mpr ⟨i, U, hiU, (hUeq x).mpr ⟨ξ, hξα, hfx⟩⟩⟩
      by_cases hMax : ∃ α₀, M.mem α₀ A_ord ∧ ∀ α, M.mem α A_ord → M.mem α α₀ ∨ α = α₀
      · obtain_dep ⟨α₀, hα₀A, hα₀Max⟩ := hMax
        obtain_dep ⟨Z₀, hZ₀H, hZ₀eq⟩ := hImExists α₀ (hAκ α₀ hα₀A)
        have hNZ₀ := hNeqZ hZ₀eq
          (fun α hαA ξ hξα => (hα₀Max α hαA).elim
            (fun h => (hκ.1.mem (hAκ α₀ hα₀A)).transitive α h ξ hξα) (fun e => e ▸ hξα))
          (fun ξ hξα₀ => ⟨α₀, hα₀A, hξα₀⟩)
        exact hNZ₀ ▸ (hK_C Z₀).mpr ⟨hZ₀H, α₀, hAC α₀ hα₀A, hZ₀eq⟩
      · have hNoMax : ∀ α, M.mem α A_ord → ∃ β, M.mem β A_ord ∧ M.mem α β := fun α hα => by
          apply Classical.byContradiction
          intro hNo
          apply hMax
          refine ⟨α, hα, fun β hβ => ?_⟩
          rcases KP.ordinal_trichotomy_l hKP (hκ.1.mem (hAκ β hβ)) (hκ.1.mem (hAκ α hα)) with rfl | hlt | hgt
          · exact Or.inr rfl
          · exact Or.inl hlt
          · exact False.elim (hNo ⟨β, hβ, hgt⟩)
        letₛ α_sup := ⟪⋃A_ord⟫
        have hAsupCnt : M.CardinalLessOrEqual I A_ord ω := ZFC.surjection_bound_l I hZFC
          ⟨hhseq.1, hhseq.2.1, fun i hi => (hhseq.2.2 i hi).imp fun α h => ⟨(hA_ord α).mpr ⟨i, h.2⟩, h.2⟩⟩
          fun α hα => ((hA_ord α).mp hα).imp fun i hi => ⟨hhseq.input_mem_of_pairMember hi, hi⟩
        obtain_dep ⟨b_sup, hbκ, hbSup⟩ := (ZF.small_subset_bounded_l I hZF hκReg hAκ hωκ hAsupCnt).exists_bound
        have hSupSubκ : M.MemberSubset α_sup κ := fun ξ hξ => by
          balance [hκ.1.transitive, hAκ] via [(hα_sup ξ).mp hξ]
        have hSupOrd : M.IsOrdinal α_sup :=
          KP.ordinal_of_transitive_l hKP (fun x hx y hy => by
            obtain_dep ⟨α, hαA, hxα⟩ := (hα_sup x).mp hx
            exact (hα_sup y).mpr ⟨α, hαA, (hκ.1.mem (hAκ α hαA)).transitive x hxα y hy⟩)
            (fun x hx => hκ.1.mem (hSupSubκ x hx))
        have hSupκ : M.mem α_sup κ := by
          obtain_dep ⟨b', hb'κ, hbb'⟩ := hκReg.isLimitOrdinal.2.2 b_sup hbκ
          have hsubB' : M.MemberSubset α_sup b' := fun ξ hξ => by
            obtain_dep ⟨α, hαA, hξα⟩ := (hα_sup ξ).mp hξ
            have hαb' : M.mem α b' := (hbSup α hαA).elim (fun e => e ▸ hbb')
              (fun hlt => (hκ.1.mem hb'κ).transitive b_sup hbb' α hlt)
            exact (hκ.1.mem hb'κ).transitive α hαb' ξ hξα
          balance [ordinal_down_l, hκ.1]
        have hAcc : Ideal.Oc_acc_d C α_sup := by
          obtain_dep ⟨e₀, _, he₀ω⟩ := hω.1.1
          obtain_dep ⟨α₀, _, he₀α₀⟩ := hhseq.2.2 e₀ he₀ω
          obtain_dep ⟨β₀, hβ₀A, hα₀β₀⟩ := hNoMax α₀ ((hA_ord α₀).mpr ⟨e₀, he₀α₀⟩)
          refine ⟨⟨α₀, (hα_sup α₀).mpr ⟨β₀, hβ₀A, hα₀β₀⟩, hAC α₀ ((hA_ord α₀).mpr ⟨e₀, he₀α₀⟩)⟩, fun γ hγ => ?_⟩
          obtain_dep ⟨α, hαA, hγα⟩ := (hα_sup γ).mp hγ
          obtain_dep ⟨β, hβA, hαβ⟩ := hNoMax α hαA
          exact ⟨α, (hα_sup α).mpr ⟨β, hβA, hαβ⟩, hγα, hAC α hαA⟩
        have hSupC : M.mem α_sup C := by balance [hC.1.2]
        obtain_dep ⟨Z_sup, hZ_supH, hZ_supEq⟩ := hImExists α_sup hSupκ
        have hNSup := hNeqZ hZ_supEq
          (fun α hαA ξ hξα => let ⟨β, hβA, hαβ⟩ := hNoMax α hαA
            (hα_sup ξ).mpr ⟨β, hβA, (hκ.1.mem (hAκ β hβA)).transitive α hαβ ξ hξα⟩)
          (fun ξ hξsup => (hα_sup ξ).mp hξsup)
        exact hNSup ▸ (hK_C Z_sup).mpr ⟨hZ_supH, α_sup, hSupC, hZ_supEq⟩
  obtain_dep ⟨Z, hZK, hZS⟩ := hSstat K_C hKC_club
  obtain_dep ⟨_, α, hαC, hZeq⟩ := (hK_C Z).mp hZK
  exact ⟨α, (hT α).mpr ⟨hC.1.1 α hαC, Z, hZS, hZeq⟩, hαC⟩

/-- 迹保留双射特征：若 `f : κ ↔ H` 满足对 `κ` 中元素的轨迹等价和像配对保持，
    则壳 `Z ∩ H` 恰好等于 `f` 在迹序数集 `b ⊆ κ` 上的像。 -/
theoremₛ bij_hull_trace_eq_l {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {κ H f Z b : M.Domain}
    (hf : M.IsSetBijectionFromTo I f κ H)
    (hbκ : M.MemberSubset b κ)
    (hbZ : ∀ ξ, M.mem ξ κ → (M.mem ξ b ↔ M.mem ξ Z))
    (hZpair : ∀ ξ x, M.mem ξ κ → M.mem x H → M.PairMember I ξ x f → (M.mem ξ Z ↔ M.mem x Z)) :
    ∀ x, (M.mem x Z ∧ M.mem x H) ↔ ∃ ξ, M.mem ξ b ∧ M.PairMember I ξ x f := by
  intro x
  constructor
  · rintro ⟨hxZ, hxH⟩
    obtain_dep ⟨ξ, hξκ, hfx⟩ := hf.2 x hxH
    exact ⟨ξ, (by balance [Iff.mpr, hbZ, hZpair]), hfx⟩
  · rintro ⟨ξ, hξb, hfx⟩
    have hξκ := hbκ ξ hξb
    have hxH := hf.1.1.output_mem_of_pairMember hfx
    exact ⟨(by balance [Iff.mp, hZpair, hbZ]), hxH⟩

end BijCcToOc

end YesMetaZFC.SetTheory.Pmax.Prep

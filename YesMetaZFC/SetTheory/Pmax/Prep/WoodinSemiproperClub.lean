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

private theorem club_eval_bound_eight_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 8)) {value : M.Domain} :
    Definitional.Term.eval (ρ.push value) (.bound 8) = Definitional.Term.eval ρ (.bound 7) := rfl

private theorem club_eval_bound_nine_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 9)) {value : M.Domain} :
    Definitional.Term.eval (ρ.push value) (.bound 9) = Definitional.Term.eval ρ (.bound 8) := rfl

private theorem club_eval_bound_ten_push {M : Structure.{u}} {d : Nat} (ρ : Env M (d + 10)) {value : M.Domain} :
    Definitional.Term.eval (ρ.push value) (.bound 10) = Definitional.Term.eval ρ (.bound 9) := rfl

private noncomputable def club_term4_d {n} (t0 t1 t2 t3 : Term n) (i : Fin 4) : Term n :=
  match i.1 with
  | 0 => t0 | 1 => t1 | 2 => t2 | _ => t3

private noncomputable def club_env4_d {M : Structure.{u}} (x0 x1 x2 x3 : M.Domain) : Env M 4 :=
  ⟨fun i => match i.1 with
    | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3, fun _ => x0⟩

private noncomputable def club_env12_d {M : Structure.{u}} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : M.Domain) : Env M 12 :=
  ⟨fun i => match i.1 with
    | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5
    | 6 => x6 | 7 => x7 | 8 => x8 | 9 => x9 | 10 => x10 | _ => x11, fun _ => x0⟩

private theorem club_extEq_freeClosed_l {d} (a b : Term d)
    (ha : a.freeSupport = []) (hb : b.freeSupport = []) :
    (Definitional.Project.Formula.extensionalEq a b).FreeClosed :=
  (Definitional.Project.Formula.extensionalEq_freeClosed_iff a b).mpr ⟨ha, hb⟩

/-- 任何 `KPair_d` 关系在基础解释下均与 `PairMember` 相容。 -/
private theorem club_pm_iff_l {M : Structure.{u}} (hE : Extensional M)
    (I : kpair_convention_l.Interpretation M) (a b f : M.Domain) :
    M.PairMember I a b f ↔ Rd_entry_d a b f :=
  Iff.intro (fun ⟨q, hq, hqf⟩ => ⟨q, (arr_kpair_iff_l hE I q a b).mp hq, hqf⟩)
    (fun ⟨q, hq, hqf⟩ => ⟨q, (arr_kpair_iff_l hE I q a b).mpr hq, hqf⟩)

/-- 传递模型 `(H, R_H)` 内自由闭 `Δ₀` 公式的存在见证向可数初等子结构 `N` 反映。 -/
private theorem club_reflect_delta_l {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation M) (hZF : M.Models ZF) {ω c d X R N S : M.Domain}
    (hω : M.IsOmega ω) (hm : Smem_d I c X R) (hs : Ssub_d I c d X R N S)
    (he : Selem_d I ω c d) (hXtr : M.TransitiveSet X)
    {n : Nat} (φ : Formula 1 (n + 1)) (hφ : φ.FreeClosed) (hd : φ.IsDelta0)
    (ρN : Fin n → M.Domain) (hρ : ∀ i, M.mem (ρN i) N)
    (hexM : ∃ y, M.mem y X ∧ Formula.satisfies ⟨Fin.cases y ρN, fun _ => y⟩ φ) :
    ∃ y, M.mem y N ∧ Formula.satisfies ⟨Fin.cases y ρN, fun _ => y⟩ φ := by
  let L_X := smdl_structure_l I (R := R) hm.1.2.1
  let L_N := smdl_structure_l I (R := S) hs.target.2.1
  let dX₀ : L_X.Domain := ⟨(hs.target.2.1).choose, hs.subset _ (hs.target.2.1).choose_spec⟩
  let dN₀ : L_N.Domain := ⟨(hs.target.2.1).choose, (hs.target.2.1).choose_spec⟩
  let ρ0_X : Env L_X n := ⟨fun i => ⟨ρN i, hs.subset (ρN i) (hρ i)⟩, fun _ => dX₀⟩
  let ρ0_N : Env L_N n := ⟨fun i => ⟨ρN i, hρ i⟩, fun _ => dN₀⟩
  let ψ : Formula 1 n := .existsE φ
  have hψ : ψ.FreeClosed := hφ
  obtain_dep ⟨y, hyX, hySat⟩ := hexM
  have hXsat : Formula.satisfies ρ0_X ψ := by
    refine (Formula.satisfies_exists_iff ρ0_X φ).mpr ⟨⟨y, hyX⟩, ?_⟩
    apply (smem_delta_image_l I hm hXtr hd (ρ0_X.push ⟨y, hyX⟩)).mpr
    exact (Formula.closed_env_l φ hφ (ρ := image_env_l Subtype.val (ρ0_X.push ⟨y, hyX⟩))
      (η := ⟨Fin.cases y ρN, fun _ => y⟩) (funext fun i => by
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl)).mpr hySat
  have hNsat : Formula.satisfies ρ0_N ψ :=
    (selem_source_l I hZF hω hs he ψ hψ ρ0_X ρ0_N (fun _ => rfl)).mp hXsat
  obtain_dep ⟨y', hy'Sat⟩ := (Formula.satisfies_exists_iff ρ0_N φ).mp hNsat
  let y'X : L_X.Domain := ⟨y'.val, hs.subset y'.val y'.property⟩
  have hD := (smem_delta_image_l I hm hXtr hd (ρ0_X.push y'X)).mp
    ((selem_source_l I hZF hω hs he φ hφ (ρ0_X.push y'X) (ρ0_N.push y')
      (fun i => by cases i using Fin.cases with | zero => rfl | succ j => rfl)).mpr hy'Sat)
  refine ⟨y'.val, y'.property, (Formula.closed_env_l φ hφ
    (ρ := image_env_l Subtype.val (ρ0_X.push y'X))
    (η := ⟨Fin.cases y'.val ρN, fun _ => y'.val⟩) (funext fun i => by
      cases i using Fin.cases with | zero => rfl | succ j => rfl)).mp hD⟩

/-- 传递载体内唯一确定的 `Δ₀` 见证必落入可数初等子结构 `N`。 -/
private theorem club_mem_of_unique_delta_l {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation M) (hZF : M.Models ZF) {ω c d X R N S : M.Domain}
    (hω : M.IsOmega ω) (hm : Smem_d I c X R) (hs : Ssub_d I c d X R N S)
    (he : Selem_d I ω c d) (hXtr : M.TransitiveSet X)
    {n : Nat} (φ : Formula 1 (n + 1)) (hφ : φ.FreeClosed) (hd : φ.IsDelta0)
    (ρN : Fin n → M.Domain) (hρ : ∀ i, M.mem (ρN i) N)
    {y₀ : M.Domain} (hy₀X : M.mem y₀ X)
    (hy₀Sat : Formula.satisfies ⟨Fin.cases y₀ ρN, fun _ => y₀⟩ φ)
    (hUniq : ∀ y', M.mem y' X → Formula.satisfies ⟨Fin.cases y' ρN, fun _ => y'⟩ φ → y' = y₀) :
    M.mem y₀ N := by
  obtain_dep ⟨y', hy'N, hy'Sat⟩ := club_reflect_delta_l I hZF hω hm hs he hXtr φ hφ hd ρN hρ ⟨y₀, hy₀X, hy₀Sat⟩
  exact (hUniq y' (hs.subset y' hy'N) hy'Sat) ▸ hy'N

/-- 在 `H_d I χ H` 中，任意两个元素之并仍属于 `H`。 -/
private theorem club_h_union_pair_mem_l {M : Structure.{u}} (hZFC : M.Models ZFC)
    {ω χ H A B U : M.Domain} (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal
      (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) χ)
    (hωχ : M.mem ω χ)
    (hH : H_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) χ H)
    (hA : M.mem A H) (hB : M.mem B H)
    (hU : ∀ u, M.mem u U ↔ M.mem u A ∨ M.mem u B) : M.mem U H := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  obtain_dep ⟨P, hP⟩ := KP.exists_pair hKP A B
  have hPH := ZFC.h_pair_l hZFC hω hχ hωχ hH hP hA hB
  obtain_dep ⟨T, ν, hT, hν, hTc⟩ := (hH P).mp hPH
  have hTH : M.mem T H := (hH T).mpr (ZF.hmem_of_subset_l I hZF hχ.isLimitOrdinal hT.1 (fun _ h => h) hν hTc)
  refine ZF.h_subsets_l I hZF hχ.isLimitOrdinal hH hTH U fun u hu => ?_
  rcases (hU u).mp hu with huA | huB
  · exact hT.1 A (hT.1 P hT.2.1 A ((hP A).mpr (Or.inl rfl))) u huA
  · exact hT.1 B (hT.1 P hT.2.1 B ((hP B).mpr (Or.inr rfl))) u huB

end Helpers

section CountableExt

/-- 在外部可数 ZFC 模型中，从任意非零条件出发同时构造泛型滤子、满足 ZFC 的扩张模型、
    扩张载体的自然数满射枚举，以及基于该条件的地模型规范嵌入。 -/
theorem countable_extension_l {M : Structure.{u}} (hZFC : M.Models ZFC)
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
theorem cc_club_inter_l {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (hZFC : M.Models ZFC) {ω X C₁ C₂ : M.Domain} (hω : M.IsOmega ω)
    (hC₁ : Cc_club_d I ω X C₁) (hC₂ : Cc_club_d I ω X C₂) :
    ∃ C, Cc_club_d I ω X C ∧ ∀ N, M.mem N C ↔ M.mem N C₁ ∧ M.mem N C₂ := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let ρ : Env M 2 := ((⟨Fin.elim0, fun _ => C₁⟩ : Env M 0).push C₁).push C₂
  let φ : UnarySchema 2 := { code := .mem 0 1 }
  obtain_dep ⟨C, hC'⟩ := ZF.separation_exists_d hZF φ ρ C₁
  have spec N : M.mem N C ↔ M.mem N C₁ ∧ M.mem N C₂ := hC' N
  refine ⟨C, ⟨fun N hN => hC₁.members N ((spec N).mp hN).1, fun A hAX hA => ?_, ?_⟩, spec⟩
  · let ρStep : Env M 2 := ((⟨Fin.elim0, fun _ => C₁⟩ : Env M 0).push C₁).push C₂
    let φStep : BinarySchema 2 := {
      code := closedₛ .conj (.mem .newest (.bound 2))
        (.existsE (.conj (.mem .newest (.bound 4))
          (.conj (Formula.subset (.bound 2) .newest) (Formula.subset .newest (.bound 1))))) }
    have hStep S₁ S₂ : φStep.denote ρStep S₁ S₂ ↔
        M.mem S₂ C₂ ∧ ∃ T, M.mem T C₁ ∧ M.MemberSubset S₁ T ∧ M.MemberSubset T S₂ := by
      simp only [schema_eval, φStep, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
        Formula.satisfies_exists_iff, Formula.satisfies_subset_iff, Definitional.Term.eval_newest,
        Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
        Term.eval_bound_three_push, Term.eval_bound_four_push]
      rfl
    obtain_dep ⟨F, hF, hf⟩ := ZFC.uniformize_formula_l I hZFC φStep ρStep (X := C₂) (Y := C₂) (by
      intro S₁ hS₁
      obtain_dep ⟨T, hTC₁, hST⟩ := hC₁.unbounded S₁ (hC₂.members S₁ hS₁).1 (hC₂.members S₁ hS₁).2
      obtain_dep ⟨S₂, hS₂C₂, hTS₂⟩ := hC₂.unbounded T (hC₁.members T hTC₁).1 (hC₁.members T hTC₁).2
      exact ⟨S₂, hS₂C₂, (hStep S₁ S₂).mpr ⟨hS₂C₂, T, hTC₁, hST, hTS₂⟩⟩)
    obtain_dep ⟨T₀, hT₀, hAT₀⟩ := hC₁.unbounded A hAX hA
    obtain_dep ⟨Z₀, hZ₀, hT₀Z₀⟩ := hC₂.unbounded T₀ (hC₁.members T₀ hT₀).1 (hC₁.members T₀ hT₀).2
    obtain_dep ⟨g, hg, hg0, hgSucc⟩ := ZFC.iterate_l I hZF hω hF hZ₀
    let ρMid : Env M 3 := (((⟨Fin.elim0, fun _ => C₁⟩ : Env M 0).push C₁).push ω).push g
    let φMid : BinarySchema 3 := {
      code := closedₛ .existsE (.existsE (.existsE (.conj (Formula.isSuccessor .newest (.bound 4))
        (.conj (Formula.orderedPairMem 𝒞 (.bound 4) (.bound 2) (.bound 5))
          (.conj (Formula.orderedPairMem 𝒞 .newest (.bound 1) (.bound 5))
            (.conj (Formula.subset (.bound 2) (.bound 3)) (Formula.subset (.bound 3) (.bound 1)))))))) }
    have hMid i T : φMid.denote ρMid i T ↔
        ∃ U V j, M.SuccessorOf j i ∧ M.PairMember I i U g ∧ M.PairMember I j V g ∧
          M.MemberSubset U T ∧ M.MemberSubset T V := by
      simp only [schema_eval, φMid, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_isSuccessor_iff, Formula.satisfies_orderedPairMem_iff I,
        Formula.satisfies_subset_iff, Definitional.Term.eval_newest,
        Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
        Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push]
      rfl
    obtain_dep ⟨s, hs, hsSpec⟩ := ZFC.uniformize_formula_l I hZFC φMid ρMid (X := ω) (Y := C₁) (by
      intro i hi
      obtain_dep ⟨U, _, hiU⟩ := hg.2.2 i hi
      obtain_dep ⟨j, hji, hjω⟩ := hω.1.2 i hi
      obtain_dep ⟨V, _, hjV⟩ := hg.2.2 j hjω
      obtain_dep ⟨_, T, hTC₁, hUT, hTV⟩ := (hStep U V).mp (hf U V (hgSucc i j U V hji hiU hjV))
      exact ⟨T, hTC₁, (hMid i T).mpr ⟨U, V, j, hji, hiU, hjV, hUT, hTV⟩⟩)
    have hg_inc : Cc_increasing_d I g := ZF.cc_increasing_of_successor_l I hZF hω hg (by
      intro i j U V hji hiU hjV
      obtain_dep ⟨_, T, _, hUT, hTV⟩ := (hStep U V).mp (hf U V (hgSucc i j U V hji hiU hjV))
      exact fun x hx => hTV x (hUT x hx))
    have hs_inc : Cc_increasing_d I s := by
      intro i j T₁ T₂ hij hiT hjT
      have hiω := hs.input_mem_of_pairMember hiT
      have hjω := hs.input_mem_of_pairMember hjT
      have hjOrd := hω.members_areOrdinals hKP j hjω
      obtain_dep ⟨_, V₁, k, hki, _, hkV₁, _, hT₁V₁⟩ := (hMid i T₁).mp (hsSpec i T₁ hiT)
      obtain_dep ⟨U₂, _, _, _, hjU₂, _, hU₂T₂, _⟩ := (hMid j T₂).mp (hsSpec j T₂ hjT)
      obtain_dep ⟨k', hk'i, hk'ω⟩ := hω.1.2 i hiω
      have hkk' : k = k' := hZF.1.eq_of_same_members k k' fun x => (hki x).trans (hk'i x).symm
      have hkω : M.mem k ω := hkk' ▸ hk'ω
      have hV₁U₂ : M.MemberSubset V₁ U₂ := by
        rcases hjOrd.trichotomy hZF.1 (hω.members_areOrdinals hKP k hkω)
          (KP.difference_exists_d hKP) (KP.intersection_exists_d hKP j k) with hSame | hjk | hkj
        · have heq := hZF.1.eq_of_same_members j k hSame
          exact fun x hx => (hg.1.2 j U₂ V₁ hjU₂ (heq ▸ hkV₁)) ▸ hx
        · exfalso
          rcases (hki j).mp hjk with hji | hSameji
          · exact KP.mem_irrefl_d hKP j (hjOrd.transitive i hij j hji)
          · exact KP.mem_irrefl_d hKP i (hZFC.1.eq_of_same_members j i hSameji ▸ hij)
        · exact hg_inc k j V₁ U₂ hkj hkV₁ hjU₂
      exact fun x hx => hU₂T₂ x (hV₁U₂ x (hT₁V₁ x hx))
    obtain_dep ⟨Rg, hRg⟩ := ZF.exists_range_of_setFunction hZF I hg.1 hg.2.1
    obtain_dep ⟨N, hN⟩ := KP.exists_union hKP Rg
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
    refine ⟨N, (spec N).mpr ⟨hC₁.closed s N hs hs_inc hu_s, hC₂.closed g N hg hg_inc hu_g⟩,
      fun x hx => (hu_g x).mpr ⟨e, Z₀, hg0 e he, hT₀Z₀ x (hAT₀ x hx)⟩⟩
  · intro f N hf hi hu
    refine (spec N).mpr ⟨hC₁.closed f N (hf.mono_target_l I fun A hA => ((spec A).mp hA).1) hi hu,
      hC₂.closed f N (hf.mono_target_l I fun A hA => ((spec A).mp hA).2) hi hu⟩

end CcClubInter

section ClosedPreservesCcStationary

/-- 可数模型情形：`ω`-闭力迫中不存在被 `p₀` 强迫为 `Cc_club_d` 却与地模型 `Cc`-平稳集不交的名称 `τ_C`。 -/
private theorem closed_preserves_cc_stationary_countable_l {M : Structure.{u}}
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
      (.conj (cc_club_m kpair_convention_l (.bound 0) (.bound 1) (.bound 2))
        (.neg (.existsE (.conj (.mem .newest (.bound 3)) (.mem .newest (.bound 4))))))
      (club_env4_d c_ω c_W τ_C c_S) p₀) : False := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZFC.1 (KP.exists_pair hKP)
  obtain_dep ⟨Pow_W, hPow_W⟩ := ZF.exists_powerSet hZF W
  obtain_dep ⟨BxP, hBxP⟩ := ZF.exists_cartesianProduct hZF I B Pow_W
  let φSep : UnarySchema 7 := {
    code := closedₛ .existsE (.existsE (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
      (.conj (below_m (.bound 9) (.bound 8) (.bound 7) (.bound 1) (.bound 6))
        (.conj (Formula.cardinalLessOrEqual kpair_convention_l .newest (.bound 3))
          (.existsE (.conj (check_m (.bound 6) (.bound 1) .newest)
            (mem_force_m (.bound 10) (.bound 9) (.bound 8) (.bound 2) .newest (.bound 5)))))))) }
  let ρSep : Env M 7 := (((((((⟨Fin.elim0, fun _ => B⟩ : Env M 0).push B).push R).push z).push p₀).push b).push τ_C).push ω
  obtain_dep ⟨G_rel, hG_rel⟩ := ZF.separation_exists_d hZF φSep ρSep BxP
  have hGspec r A' : M.PairMember I r A' G_rel ↔
      M.mem r B ∧ M.mem A' Pow_W ∧ Below_d M B R z r p₀ ∧ M.CardinalLessOrEqual I A' ω ∧
      ∃ c_A', Check_d M b A' c_A' ∧ Mem_force_d M B R z r c_A' τ_C := by
    have hEq u : M.mem u G_rel ↔ M.mem u BxP ∧ ∃ r A', KPair_d M u r A' ∧
        Below_d M B R z r p₀ ∧ M.CardinalLessOrEqual I A' ω ∧
        ∃ c_A', Check_d M b A' c_A' ∧ Mem_force_d M B R z r c_A' τ_C := by
      refine (hG_rel u).trans (and_congr_right fun _ => ?_)
      simp only [schema_read, φSep, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        kpair0_sat_l hZF.1, below_sat_l M hZF.1, Formula.satisfies_cardinalLessOrEqual_iff I hZF.1,
        check_sat_l M hZF.1, mem_force_sat_l M hZF.1, Definitional.Term.eval_newest,
        Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
        Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push,
        Term.eval_bound_six_push, Term.eval_bound_seven_push, club_eval_bound_eight_push,
        club_eval_bound_nine_push, club_eval_bound_ten_push]
      rfl
    constructor
    · rintro ⟨u, hKu, huG⟩
      have hK := (arr_kpair_iff_l hZF.1 I u r A').mp hKu
      obtain_dep ⟨r₁, hr₁B, A₁, hA₁P, hK₁_code⟩ := (hBxP u).mp ((hEq u).mp huG).1
      have hK₁ := (arr_kpair_iff_l hZF.1 I u r₁ A₁).mp hK₁_code
      have hk1 := kpair_injective_l M hK hK₁
      obtain_dep ⟨r₂, A₂, hK₂, hBp₀, hCnt, cA, hcA, hMemF⟩ := ((hEq u).mp huG).2
      have hk2 := kpair_injective_l M hK hK₂
      exact_pack ⟨hk1.1 ▸ hr₁B, hk1.2 ▸ hA₁P, hk2.1 ▸ hBp₀, hk2.2 ▸ hCnt,
        cA, hk2.2 ▸ hcA, hk2.1 ▸ hMemF⟩
    · rintro ⟨hrB, hAP, hBp₀, hCnt, cA, hcA, hMemF⟩
      obtain_dep ⟨u, hKu⟩ := I.total r A'
      have hK := (arr_kpair_iff_l hZF.1 I u r A').mp hKu
      refine ⟨u, hKu, (hEq u).mpr ⟨(hBxP u).mpr ⟨r, hrB, A', hAP, hK⟩, r, A', hK, hBp₀, hCnt, cA, hcA, hMemF⟩⟩
  obtain_dep ⟨e_empty, he_empty⟩ := KP.exists_empty hKP
  obtain_dep ⟨Se, hSe⟩ := KP.exists_insert hKP e_empty e_empty
  obtain_dep ⟨S0, hS0⟩ := KP.exists_insert hKP Se B
  obtain_dep ⟨S1, hS1⟩ := KP.exists_insert hKP S0 R
  obtain_dep ⟨S2, hS2⟩ := KP.exists_insert hKP S1 z
  obtain_dep ⟨S3, hS3⟩ := KP.exists_insert hKP S2 b
  obtain_dep ⟨S4, hS4⟩ := KP.exists_insert hKP S3 p₀
  obtain_dep ⟨S5, hS5⟩ := KP.exists_insert hKP S4 ω
  obtain_dep ⟨S6, hS6⟩ := KP.exists_insert hKP S5 W
  obtain_dep ⟨S7, hS7⟩ := KP.exists_insert hKP S6 Pow_W
  obtain_dep ⟨A_seed, hA_seed⟩ := KP.exists_insert hKP S7 G_rel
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
  have hWN_mem : ∀ {k}, M.mem k A_seed → M.mem k H := fun hx => hSeedSubH _ hx
  have hBH : M.mem B H := hWN_mem (hSubS02 B ((hS0 B).mpr (Or.inr rfl)))
  have hWsubH : M.MemberSubset W H := fun x hx => hHtr W (hWN_mem (hSubS67 W ((hS6 W).mpr (Or.inr rfl)))) x hx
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
    have hDH : M.mem D H := hSub.subset D hDN
    have hqH : M.mem q H := hHtr D hDH q hqD
    let ρH : Env L_H 5 := (((((⟨Fin.elim0, fun _ => ⟨D, hDH⟩⟩ : Env L_H 0).push
      ⟨D, hDH⟩).push ⟨B, hBH⟩).push ⟨R, hSub.subset R hRN⟩).push ⟨z, hSub.subset z hzN⟩).push
      ⟨r, hSub.subset r hrN⟩
    let ρN_st : Env L_N 5 := (((((⟨Fin.elim0, fun _ => ⟨D, hDN⟩⟩ : Env L_N 0).push
      ⟨D, hDN⟩).push ⟨B, hBN⟩).push ⟨R, hRN⟩).push ⟨z, hzN⟩).push ⟨r, hrN⟩
    let ψBelow : Formula 1 5 := .existsE (.conj (.mem .newest (.bound 5))
      (below_m (.bound 4) (.bound 3) (.bound 2) .newest (.bound 1)))
    have hψBelow : ψBelow.FreeClosed :=
      ⟨⟨rfl, rfl⟩, below_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl⟩
    have hHsat : Formula.satisfies ρH ψBelow := by
      refine (Formula.satisfies_exists_iff ρH _).mpr ⟨⟨q, hqH⟩, (Formula.satisfies_conj_iff _ _ _).mpr
        ⟨(smem_member_l I hSmem.1 hSmem.2 ⟨q, hqH⟩ ⟨D, hDH⟩).mpr hqD, ?_⟩⟩
      exact (below_sat_l L_H hExtH _ _ _ _ _ _).mpr
        ((smem_below_l I hSmem.1 hSmem.2 hHtr ⟨B, hBH⟩ ⟨R, hSub.subset R hRN⟩
          ⟨z, hSub.subset z hzN⟩ ⟨q, hqH⟩ ⟨r, hSub.subset r hrN⟩).mpr hqr)
    have hNsat := (selem_source_l I hZF hω hSub hElem ψBelow hψBelow ρH ρN_st (fun i =>
      match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl)).mp hHsat
    obtain_dep ⟨q', hq'Sat⟩ := (Formula.satisfies_exists_iff ρN_st _).mp hNsat
    let q'H : L_H.Domain := ⟨q'.val, hSub.subset q'.val q'.property⟩
    have hq'HSat := (selem_source_l I hZF hω hSub hElem
      (.conj (.mem .newest (.bound 5)) (below_m (.bound 4) (.bound 3) (.bound 2) .newest (.bound 1)))
      hψBelow (ρH.push q'H) (ρN_st.push q') (fun i =>
        match i with
        | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
        | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl)).mpr hq'Sat
    obtain_dep ⟨hq'D, hq'Bel⟩ := (Formula.satisfies_conj_iff _ _ _).mp hq'HSat
    exact ⟨q'.val, q'.property, (smem_member_l I hSmem.1 hSmem.2 q'H ⟨D, hDH⟩).mp hq'D,
      (smem_below_l I hSmem.1 hSmem.2 hHtr ⟨B, hBH⟩ ⟨R, hSub.subset R hRN⟩
        ⟨z, hSub.subset z hzN⟩ q'H ⟨r, hSub.subset r hrN⟩).mp
        ((below_sat_l L_H hExtH _ _ _ _ _ _).mp hq'Bel)⟩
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
  have hρForce : Env_val_d (R := R) (z := z) (U := U') hZF (club_env4_d c_ω c_W τ_C c_S)
      (club_env4_d (e' ω) (e' W) C_E' (e' S_cc)) := fun t => by
    cases t with
    | free _ => exact hv' ω c_ω hcω
    | bound i =>
      exact Fin.cases (hv' ω c_ω hcω) (Fin.cases (hv' W c_W hcW)
        (Fin.cases hC_E'val (fun _ => hv' S_cc c_S hcS))) i
  let ψClub : Formula 1 4 :=
    .conj (cc_club_m kpair_convention_l (.bound 0) (.bound 1) (.bound 2))
      (.neg (.existsE (.conj (.mem .newest (.bound 3)) (.mem .newest (.bound 4)))))
  have hψClub : ψClub.FreeClosed :=
    ⟨cc_club_m_freeClosed _ _ _ _ rfl rfl rfl, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  have hE'sat := (forcing_truth_l O hZF hU' ψClub hψClub _ _ hρForce).mp ⟨p₀, hp₀U', hForce⟩
  obtain_dep ⟨hCE'raw, hNoMeet⟩ := (Formula.satisfies_conj_iff _ _ _).mp hE'sat
  have hCE' : Cc_club_d J' (e' ω) (e' W) C_E' := (cc_club_sat_l J' hE'ZF.1 _ _ _ _).mp hCE'raw
  have hNoMeet' : ¬ ∃ X_E, E'.mem X_E C_E' ∧ E'.mem X_E (e' S_cc) := by
    rintro ⟨X_E, hX1, hX2⟩
    exact ((Formula.satisfies_neg_iff _ _).mp hNoMeet)
      ((Formula.satisfies_exists_iff _ _).mpr ⟨X_E, (Formula.satisfies_conj_iff _ _ _).mpr ⟨hX1, hX2⟩⟩)
  have hClaim : ∀ A_sub, M.mem A_sub N → M.MemberSubset A_sub X →
      M.CardinalLessOrEqual I A_sub ω →
      ∃ A', M.mem A' N ∧ M.MemberSubset A_sub A' ∧ M.MemberSubset A' X ∧ E'.mem (e' A') C_E' := by
    intro A_sub hAsubN hAsubX hAsubCnt
    let ρDA : Env M 7 := (((((((⟨Fin.elim0, fun _ => B⟩ : Env M 0).push A_sub).push G_rel).push
      Pow_W).push B).push R).push z).push p₀
    let φDA : UnarySchema 7 := {
      code := closedₛ .conj (.neg (Definitional.Project.Formula.extensionalEq .newest (.bound 2)))
        (.disj (.existsE (.conj (.mem .newest (.bound 6))
            (.conj (Formula.subset (.bound 8) .newest) (entry_m (.bound 1) .newest (.bound 7)))))
          (.neg (.existsE (.conj (below_m (.bound 5) (.bound 4) (.bound 3) .newest (.bound 1))
            (below_m (.bound 5) (.bound 4) (.bound 3) .newest (.bound 2)))))) }
    obtain_dep ⟨D_A, hDA⟩ := ZF.separation_exists_d hZF φDA ρDA B
    have hDAspec r : M.mem r D_A ↔ M.mem r B ∧ r ≠ z ∧
        ((∃ A', M.mem A' Pow_W ∧ M.MemberSubset A_sub A' ∧ M.PairMember I r A' G_rel) ∨
          ¬ ∃ w, Below_d M B R z w r ∧ Below_d M B R z w p₀) := by
      refine (hDA r).trans (and_congr_right fun _ => ?_)
      simp only [schema_read, φDA, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
        Formula.satisfies_extensionalEq_iff_eq hZF.1, Formula.satisfies_disj_iff,
        Formula.satisfies_exists_iff, Formula.satisfies_mem_iff, Formula.satisfies_subset_iff,
        entry_sat_l M hZF.1, below_sat_l M hZF.1, Definitional.Term.eval_newest,
        Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
        Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push,
        Term.eval_bound_six_push, Term.eval_bound_seven_push, club_eval_bound_eight_push]
      simp only [club_pm_iff_l hZF.1 I]
      rfl
    have hDA_dense : Dense_set_d M B R z D_A := by
      refine ⟨fun r hr => ⟨((hDAspec r).mp hr).1, ((hDAspec r).mp hr).2.1⟩, fun r hrB hrz => ?_⟩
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
        have hρw : Env_val_d (R := R) (z := z) (U := Uw) hZF (club_env4_d c_ω c_W τ_C c_S)
            (club_env4_d (ew ω) (ew W) Cw (ew S_cc)) := fun t => by
          cases t with
          | free _ => exact hvw ω c_ω hcω
          | bound i =>
            exact Fin.cases (hvw ω c_ω hcω) (Fin.cases (hvw W c_W hcW)
              (Fin.cases hCwval (fun _ => hvw S_cc c_S hcS))) i
        have hwsat := (forcing_truth_l O hZF hUw ψClub hψClub _ _ hρw).mp ⟨p₀, hp₀Uw, hForce⟩
        have hCEw : Cc_club_d Jw (ew ω) (ew W) Cw :=
          (cc_club_sat_l Jw hEwZF.1 _ _ _ _).mp ((Formula.satisfies_conj_iff _ _ _).mp hwsat).1
        have hAsubW : M.MemberSubset A_sub W := fun x hx => ((hXeq x).mp (hAsubX x hx)).2
        have hAwSub : Ew.MemberSubset (ew A_sub) (ew W) := fun y hy => by
          obtain ⟨x, hx, rfl⟩ := (hew A_sub y).mp hy
          exact (hew W (ew x)).mpr ⟨x, hAsubW x hx, rfl⟩
        have hAwCnt : Ew.CardinalLessOrEqual Jw (ew A_sub) (ew ω) := (hCntEq A_sub).mpr hAsubCnt
        obtain_dep ⟨Yw, hYwC, hAwYw⟩ := hCEw.unbounded (ew A_sub) hAwSub hAwCnt
        obtain_dep ⟨A', hA'W, hA'Cnt, rfl⟩ := hCntBack W Yw (hCEw.members Yw hYwC).1 (hCEw.members Yw hYwC).2
        have hAsubA' : M.MemberSubset A_sub A' := fun x hx =>
          (image_member_l ew hiw hew).mp (hAwYw (ew x) ((hew A_sub (ew x)).mpr ⟨x, hx, rfl⟩))
        obtain_dep ⟨c_A', hc_A', _, _⟩ := zf_check_l M hZF hb A'
        obtain_dep ⟨r₁, hr₁Uw, hr₁Mem⟩ := (qval_mem_forcing_l O hZF hUw (hvw A' c_A' hc_A') hCwval).mpr hYwC
        obtain_dep ⟨w', hw'Uw, hw'w, hw'r₁⟩ := hUw.directed w r₁ hwUw hr₁Uw
        have hw'B := (hUw.proper w' hw'Uw).1
        have hw'z := (hUw.proper w' hw'Uw).2
        have hw'r : Below_d M B R z w' r := below_trans_l O hrB ⟨hw'B, hw'z, hw'w⟩ hwr
        have hw'p₀ : Below_d M B R z w' p₀ := below_trans_l O hp₀b.1 ⟨hw'B, hw'z, hw'w⟩ hwp₀
        have hw'Mem : Mem_force_d M B R z w' c_A' τ_C :=
          ⟨hw'B, fun q' hq' => hr₁Mem.2 q' (below_trans_l O hr₁Mem.1 hq' ⟨hw'B, hw'z, hw'r₁⟩)⟩
        exact ⟨w', hw'r, (hDAspec w').mpr ⟨hw'B, hw'z, Or.inl ⟨A', (hPow_W A').mpr hA'W, hAsubA',
          (hGspec w' A').mpr ⟨hw'B, (hPow_W A').mpr hA'W, hw'p₀, hA'Cnt, c_A', hc_A', hw'Mem⟩⟩⟩⟩
      · exact ⟨r, below_refl_l O hrB hrz, (hDAspec r).mpr ⟨hrB, hrz, Or.inr hCompat⟩⟩
    have hDAH : M.mem D_A H := ZF.h_subsets_l I hZF hχ.isLimitOrdinal hH hBH D_A fun r hr => ((hDAspec r).mp hr).1
    have hDAN : M.mem D_A N := by
      let ρH : Env L_H 7 := (((((((⟨Fin.elim0, fun _ => ⟨D_A, hDAH⟩⟩ : Env L_H 0).push
        ⟨A_sub, hSub.subset A_sub hAsubN⟩).push ⟨G_rel, hSub.subset G_rel hGN⟩).push
        ⟨Pow_W, hSub.subset Pow_W hPowN⟩).push ⟨B, hBH⟩).push
        ⟨R, hSub.subset R hRN⟩).push ⟨z, hSub.subset z hzN⟩).push ⟨p₀, hSub.subset p₀ hp₀N⟩
      let ρN_st : Env L_N 7 := (((((((⟨Fin.elim0, fun _ => ⟨B, hBN⟩⟩ : Env L_N 0).push
        ⟨A_sub, hAsubN⟩).push ⟨G_rel, hGN⟩).push ⟨Pow_W, hPowN⟩).push ⟨B, hBN⟩).push
        ⟨R, hRN⟩).push ⟨z, hzN⟩).push ⟨p₀, hp₀N⟩
      let bodyDA : Formula 1 8 := .forallE (.iff (.mem .newest (.bound 1))
        (.conj (.mem .newest (.bound 5))
          (.conj (.neg (Definitional.Project.Formula.extensionalEq .newest (.bound 3)))
            (.disj (.existsE (.conj (.mem .newest (.bound 7))
                (.conj (Formula.subset (.bound 9) .newest) (entry_m (.bound 1) .newest (.bound 8)))))
              (.neg (.existsE (.conj (.mem .newest (.bound 6))
                (.conj (below_m (.bound 6) (.bound 5) (.bound 4) .newest (.bound 1))
                  (below_m (.bound 6) (.bound 5) (.bound 4) .newest (.bound 3))))))))))
      have hbodyDA : bodyDA.FreeClosed := by
        simp only [bodyDA, Definitional.Formula.FreeClosed]
        exact ⟨⟨rfl, rfl⟩, ⟨⟨rfl, rfl⟩,
          ⟨(Definitional.Project.Formula.extensionalEq_freeClosed_iff _ _).mpr ⟨rfl, rfl⟩,
           ⟨⟨⟨rfl, rfl⟩, ⟨(Formula.subset_freeClosed_iff _ _).mpr ⟨rfl, rfl⟩, entry_m_freeClosed _ _ _ rfl rfl rfl⟩⟩,
            ⟨⟨rfl, rfl⟩, ⟨below_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
              below_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl⟩⟩⟩⟩⟩⟩
      have hDAeq (D' : L_H.Domain) : Formula.satisfies (ρH.push D') bodyDA ↔
          ∀ r, M.mem r D'.val ↔ M.mem r B ∧ r ≠ z ∧
            ((∃ A', M.mem A' Pow_W ∧ M.MemberSubset A_sub A' ∧ M.PairMember I r A' G_rel) ∨
              ¬ ∃ w, Below_d M B R z w r ∧ Below_d M B R z w p₀) := by
        constructor
        · intro hsat r
          constructor
          · intro hr
            have hrH : M.mem r H := hHtr D'.val D'.property r hr
            have hs := ((Formula.satisfies_forall_iff (ρH.push D') _).mp hsat ⟨r, hrH⟩)
            have hr' := ((Formula.satisfies_iff_iff _ _ _).mp hs).mp
              ((smem_member_l I hSmem.1 hSmem.2 ⟨r, hrH⟩ D').mpr hr)
            obtain_dep ⟨hrB, hrz, hDisj⟩ := (Formula.satisfies_conj_iff _ _ _).mp hr'
            have hrB' : M.mem r B := (smem_member_l I hSmem.1 hSmem.2 ⟨r, hrH⟩ ⟨B, hBH⟩).mp hrB
            have hrz' : r ≠ z := fun heq => ((Formula.satisfies_neg_iff _ _).mp hrz)
              ((Formula.satisfies_extensionalEq_iff_eq hExtH _ _ _).mpr (Subtype.ext heq))
            refine ⟨hrB', hrz', ?_⟩
            rcases (Formula.satisfies_disj_iff _ _ _).mp hDisj with hex | hno
            · obtain_dep ⟨A', hA'Sat⟩ := (Formula.satisfies_exists_iff _ _).mp hex
              obtain_dep ⟨hA'P, hSubAA', hEnt⟩ := (Formula.satisfies_conj_iff _ _ _).mp hA'Sat
              refine Or.inl ⟨A'.val,
                (smem_member_l I hSmem.1 hSmem.2 A' ⟨Pow_W, hSub.subset Pow_W hPowN⟩).mp hA'P,
                fun x hx => (smem_subset_l I hSmem.1 hSmem.2 hHtr ⟨A_sub, hSub.subset A_sub hAsubN⟩ A').mp hSubAA' x hx,
                (club_pm_iff_l hZF.1 I r A'.val G_rel).mpr
                  ((smem_entry_l I hSmem.1 hSmem.2 hHtr ⟨r, hrH⟩ A' ⟨G_rel, hSub.subset G_rel hGN⟩).mp
                    ((entry_sat_l L_H hExtH _ _ _ _).mp hEnt))⟩
            · refine Or.inr fun ⟨w, hwr, hwp₀⟩ => (Formula.satisfies_neg_iff _ _).mp hno
                ((Formula.satisfies_exists_iff _ _).mpr ⟨⟨w, hHtr B hBH w hwr.1⟩,
                  (Formula.satisfies_conj_iff _ _ _).mpr ⟨(smem_member_l I hSmem.1 hSmem.2
                      ⟨w, hHtr B hBH w hwr.1⟩ ⟨B, hBH⟩).mpr hwr.1,
                    (Formula.satisfies_conj_iff _ _ _).mpr
                      ⟨(below_sat_l L_H hExtH _ _ _ _ _ _).mpr
                        ((smem_below_l I hSmem.1 hSmem.2 hHtr ⟨B, hBH⟩ ⟨R, hSub.subset R hRN⟩
                          ⟨z, hSub.subset z hzN⟩ ⟨w, hHtr B hBH w hwr.1⟩ ⟨r, hrH⟩).mpr hwr),
                       (below_sat_l L_H hExtH _ _ _ _ _ _).mpr
                        ((smem_below_l I hSmem.1 hSmem.2 hHtr ⟨B, hBH⟩ ⟨R, hSub.subset R hRN⟩
                          ⟨z, hSub.subset z hzN⟩ ⟨w, hHtr B hBH w hwr.1⟩ ⟨p₀, hSub.subset p₀ hp₀N⟩).mpr hwp₀)⟩⟩⟩)
          · rintro ⟨hrB, hrz, hDisj⟩
            let rH : L_H.Domain := ⟨r, hHtr B hBH r hrB⟩
            have hs := ((Formula.satisfies_forall_iff (ρH.push D') _).mp hsat rH)
            refine (smem_member_l I hSmem.1 hSmem.2 rH D').mp (((Formula.satisfies_iff_iff _ _ _).mp hs).mpr ?_)
            refine (Formula.satisfies_conj_iff _ _ _).mpr
              ⟨(smem_member_l I hSmem.1 hSmem.2 rH ⟨B, hBH⟩).mpr hrB,
                (Formula.satisfies_conj_iff _ _ _).mpr
                  ⟨(Formula.satisfies_neg_iff _ _).mpr fun heq =>
                    hrz (congrArg Subtype.val ((Formula.satisfies_extensionalEq_iff_eq hExtH _ _ _).mp heq)),
                  (Formula.satisfies_disj_iff _ _ _).mpr ?_⟩⟩
            rcases hDisj with ⟨A', hA'P, hSubAA', hPair⟩ | hNo
            · refine Or.inl ((Formula.satisfies_exists_iff _ _).mpr
                ⟨⟨A', hHtr Pow_W (hSub.subset Pow_W hPowN) A' hA'P⟩,
                  (Formula.satisfies_conj_iff _ _ _).mpr
                    ⟨(smem_member_l I hSmem.1 hSmem.2 _ _).mpr hA'P,
                     (Formula.satisfies_conj_iff _ _ _).mpr
                      ⟨(smem_subset_l I hSmem.1 hSmem.2 hHtr ⟨A_sub, hSub.subset A_sub hAsubN⟩
                          ⟨A', hHtr Pow_W (hSub.subset Pow_W hPowN) A' hA'P⟩).mpr hSubAA',
                       (entry_sat_l L_H hExtH _ _ _ _).mpr
                        ((smem_entry_l I hSmem.1 hSmem.2 hHtr _ _ _).mpr
                          ((club_pm_iff_l hZF.1 I r A' G_rel).mp hPair))⟩⟩⟩)
            · refine Or.inr ((Formula.satisfies_neg_iff _ _).mpr fun hex => ?_)
              obtain_dep ⟨w', hw'Sat⟩ := (Formula.satisfies_exists_iff _ _).mp hex
              obtain_dep ⟨_, hw'r, hw'p₀⟩ := (Formula.satisfies_conj_iff _ _ _).mp hw'Sat
              exact hNo ⟨w'.val,
                (smem_below_l I hSmem.1 hSmem.2 hHtr ⟨B, hBH⟩ ⟨R, hSub.subset R hRN⟩
                  ⟨z, hSub.subset z hzN⟩ w' rH).mp ((below_sat_l L_H hExtH _ _ _ _ _ _).mp hw'r),
                (smem_below_l I hSmem.1 hSmem.2 hHtr ⟨B, hBH⟩ ⟨R, hSub.subset R hRN⟩
                  ⟨z, hSub.subset z hzN⟩ w' ⟨p₀, hSub.subset p₀ hp₀N⟩).mp
                  ((below_sat_l L_H hExtH _ _ _ _ _ _).mp hw'p₀)⟩
        · intro hSpec
          refine (Formula.satisfies_forall_iff (ρH.push D') _).mpr fun rH =>
            (Formula.satisfies_iff_iff _ _ _).mpr ⟨fun hr => ?_, fun hr => ?_⟩
          · obtain_dep ⟨hrB, hrz, hDisj⟩ := (hSpec rH.val).mp ((smem_member_l I hSmem.1 hSmem.2 rH D').mp hr)
            refine (Formula.satisfies_conj_iff _ _ _).mpr
              ⟨(smem_member_l I hSmem.1 hSmem.2 rH ⟨B, hBH⟩).mpr hrB,
                (Formula.satisfies_conj_iff _ _ _).mpr
                  ⟨(Formula.satisfies_neg_iff _ _).mpr fun heq =>
                    hrz (congrArg Subtype.val ((Formula.satisfies_extensionalEq_iff_eq hExtH _ _ _).mp heq)),
                  (Formula.satisfies_disj_iff _ _ _).mpr ?_⟩⟩
            rcases hDisj with ⟨A', hA'P, hSubAA', hPair⟩ | hNo
            · exact Or.inl ((Formula.satisfies_exists_iff _ _).mpr
                ⟨⟨A', hHtr Pow_W (hSub.subset Pow_W hPowN) A' hA'P⟩,
                  (Formula.satisfies_conj_iff _ _ _).mpr
                    ⟨(smem_member_l I hSmem.1 hSmem.2 _ _).mpr hA'P,
                     (Formula.satisfies_conj_iff _ _ _).mpr
                      ⟨(smem_subset_l I hSmem.1 hSmem.2 hHtr _ _).mpr hSubAA',
                       (entry_sat_l L_H hExtH _ _ _ _).mpr
                        ((smem_entry_l I hSmem.1 hSmem.2 hHtr _ _ _).mpr
                          ((club_pm_iff_l hZF.1 I rH.val A' G_rel).mp hPair))⟩⟩⟩)
            · refine Or.inr ((Formula.satisfies_neg_iff _ _).mpr fun hex => ?_)
              obtain_dep ⟨w', hw'Sat⟩ := (Formula.satisfies_exists_iff _ _).mp hex
              obtain_dep ⟨_, hw'r, hw'p₀⟩ := (Formula.satisfies_conj_iff _ _ _).mp hw'Sat
              exact hNo ⟨w'.val,
                (smem_below_l I hSmem.1 hSmem.2 hHtr ⟨B, hBH⟩ ⟨R, hSub.subset R hRN⟩
                  ⟨z, hSub.subset z hzN⟩ w' rH).mp ((below_sat_l L_H hExtH _ _ _ _ _ _).mp hw'r),
                (smem_below_l I hSmem.1 hSmem.2 hHtr ⟨B, hBH⟩ ⟨R, hSub.subset R hRN⟩
                  ⟨z, hSub.subset z hzN⟩ w' ⟨p₀, hSub.subset p₀ hp₀N⟩).mp
                  ((below_sat_l L_H hExtH _ _ _ _ _ _).mp hw'p₀)⟩
          · obtain_dep ⟨hrB, hrz, hDisj⟩ := (Formula.satisfies_conj_iff _ _ _).mp hr
            have hrB' : M.mem rH.val B := (smem_member_l I hSmem.1 hSmem.2 rH ⟨B, hBH⟩).mp hrB
            have hrz' : rH.val ≠ z := fun heq => ((Formula.satisfies_neg_iff _ _).mp hrz)
              ((Formula.satisfies_extensionalEq_iff_eq hExtH _ _ _).mpr (Subtype.ext heq))
            refine (smem_member_l I hSmem.1 hSmem.2 rH D').mpr ((hSpec rH.val).mpr ⟨hrB', hrz', ?_⟩)
            rcases (Formula.satisfies_disj_iff _ _ _).mp hDisj with hex | hno
            · obtain_dep ⟨A', hA'Sat⟩ := (Formula.satisfies_exists_iff _ _).mp hex
              obtain_dep ⟨hA'P, hSubAA', hEnt⟩ := (Formula.satisfies_conj_iff _ _ _).mp hA'Sat
              exact Or.inl ⟨A'.val,
                (smem_member_l I hSmem.1 hSmem.2 A' ⟨Pow_W, hSub.subset Pow_W hPowN⟩).mp hA'P,
                fun x hx => (smem_subset_l I hSmem.1 hSmem.2 hHtr ⟨A_sub, hSub.subset A_sub hAsubN⟩ A').mp hSubAA' _ hx,
                (club_pm_iff_l hZF.1 I rH.val A'.val G_rel).mpr
                  ((smem_entry_l I hSmem.1 hSmem.2 hHtr rH A' ⟨G_rel, hSub.subset G_rel hGN⟩).mp
                    ((entry_sat_l L_H hExtH _ _ _ _).mp hEnt))⟩
            · refine Or.inr ?_
              rintro ⟨w, hwr, hwp₀⟩
              exact (Formula.satisfies_neg_iff _ _).mp hno
                ((Formula.satisfies_exists_iff _ _).mpr ⟨⟨w, hHtr B hBH w hwr.1⟩,
                  (Formula.satisfies_conj_iff _ _ _).mpr ⟨(smem_member_l I hSmem.1 hSmem.2
                      ⟨w, hHtr B hBH w hwr.1⟩ ⟨B, hBH⟩).mpr hwr.1,
                    (Formula.satisfies_conj_iff _ _ _).mpr
                      ⟨(below_sat_l L_H hExtH _ _ _ _ _ _).mpr
                        ((smem_below_l I hSmem.1 hSmem.2 hHtr ⟨B, hBH⟩ ⟨R, hSub.subset R hRN⟩
                          ⟨z, hSub.subset z hzN⟩ ⟨w, hHtr B hBH w hwr.1⟩ rH).mpr hwr),
                       (below_sat_l L_H hExtH _ _ _ _ _ _).mpr
                        ((smem_below_l I hSmem.1 hSmem.2 hHtr ⟨B, hBH⟩ ⟨R, hSub.subset R hRN⟩
                          ⟨z, hSub.subset z hzN⟩ ⟨w, hHtr B hBH w hwr.1⟩ ⟨p₀, hSub.subset p₀ hp₀N⟩).mpr hwp₀)⟩⟩⟩)
      have hHexists : Formula.satisfies ρH (.existsE bodyDA) :=
        (Formula.satisfies_exists_iff ρH _).mpr ⟨⟨D_A, hDAH⟩, (hDAeq ⟨D_A, hDAH⟩).mpr hDAspec⟩
      have hNexists := (selem_source_l I hZF hω hSub hElem (.existsE bodyDA) hbodyDA ρH ρN_st
        (fun i => match i with
          | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
          | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl)).mp hHexists
      obtain_dep ⟨D', hD'Sat⟩ := (Formula.satisfies_exists_iff ρN_st _).mp hNexists
      let D'H : L_H.Domain := ⟨D'.val, hSub.subset D'.val D'.property⟩
      have hD'H := (selem_source_l I hZF hω hSub hElem bodyDA hbodyDA (ρH.push D'H) (ρN_st.push D')
        (fun i => match i with
          | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
          | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl)).mpr hD'Sat
      have hD'eq : D'.val = D_A := hZF.1.eq_of_same_members D'.val D_A fun r =>
        ((hDAeq D'H).mp hD'H r).trans (hDAspec r).symm
      exact hD'eq ▸ D'.property
    obtain_dep ⟨s, hsN, hsDA, hsU'⟩ := mstr_generic_l hZF hU' hqU' hmstr hDAN hDA_dense
    obtain_dep ⟨_, _, hsMid⟩ := (hDAspec s).mp hsDA
    have hsCompat : ∃ w, Below_d M B R z w s ∧ Below_d M B R z w p₀ := by
      obtain_dep ⟨w, hwU', hws, hwp₀⟩ := hU'.directed s p₀ hsU' hp₀U'
      exact ⟨w, ⟨(hU'.proper w hwU').1, (hU'.proper w hwU').2, hws⟩,
        ⟨(hU'.proper w hwU').1, (hU'.proper w hwU').2, hwp₀⟩⟩
    rcases hsMid with ⟨A'₀, hA'₀P, hSubA'₀, hPair₀⟩ | hAbs
    · let ρH' : Env L_H 4 := ((((⟨Fin.elim0, fun _ => ⟨s, hSub.subset s hsN⟩⟩ : Env L_H 0).push
        ⟨s, hSub.subset s hsN⟩).push ⟨A_sub, hSub.subset A_sub hAsubN⟩).push
        ⟨Pow_W, hSub.subset Pow_W hPowN⟩).push ⟨G_rel, hSub.subset G_rel hGN⟩
      let ρN' : Env L_N 4 := ((((⟨Fin.elim0, fun _ => ⟨s, hsN⟩⟩ : Env L_N 0).push
        ⟨s, hsN⟩).push ⟨A_sub, hAsubN⟩).push ⟨Pow_W, hPowN⟩).push ⟨G_rel, hGN⟩
      let bodyA' : Formula 1 4 := .existsE (.conj (.mem .newest (.bound 2))
        (.conj (Formula.subset (.bound 3) .newest) (entry_m (.bound 4) .newest (.bound 1))))
      have hbodyA' : bodyA'.FreeClosed :=
        ⟨⟨rfl, rfl⟩, ⟨(Formula.subset_freeClosed_iff _ _).mpr ⟨rfl, rfl⟩, entry_m_freeClosed _ _ _ rfl rfl rfl⟩⟩
      have hHA' : Formula.satisfies ρH' bodyA' := (Formula.satisfies_exists_iff ρH' _).mpr
        ⟨⟨A'₀, hHtr Pow_W (hSub.subset Pow_W hPowN) A'₀ hA'₀P⟩,
          (Formula.satisfies_conj_iff _ _ _).mpr ⟨(smem_member_l I hSmem.1 hSmem.2 _ _).mpr hA'₀P,
            (Formula.satisfies_conj_iff _ _ _).mpr
              ⟨(smem_subset_l I hSmem.1 hSmem.2 hHtr _ _).mpr hSubA'₀,
               (entry_sat_l L_H hExtH _ _ _ _).mpr
                ((smem_entry_l I hSmem.1 hSmem.2 hHtr _ _ _).mpr ((club_pm_iff_l hZF.1 I s A'₀ G_rel).mp hPair₀))⟩⟩⟩
      have hNA' := (selem_source_l I hZF hω hSub hElem bodyA' hbodyA' ρH' ρN' (fun i =>
        match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl)).mp hHA'
      obtain_dep ⟨A'_N, hA'NSat⟩ := (Formula.satisfies_exists_iff ρN' _).mp hNA'
      let A'_H : L_H.Domain := ⟨A'_N.val, hSub.subset A'_N.val A'_N.property⟩
      have hA'HSat := (selem_source_l I hZF hω hSub hElem
        (.conj (.mem .newest (.bound 2))
          (.conj (Formula.subset (.bound 3) .newest) (entry_m (.bound 4) .newest (.bound 1))))
        hbodyA' (ρH'.push A'_H) (ρN'.push A'_N)
        (fun i => match i with
          | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl)).mpr hA'NSat
      obtain_dep ⟨_, hA'Sub, hA'Ent⟩ := (Formula.satisfies_conj_iff _ _ _).mp hA'HSat
      have hA'Pair : M.PairMember I s A'_N.val G_rel := (club_pm_iff_l hZF.1 I s A'_N.val G_rel).mpr
        ((smem_entry_l I hSmem.1 hSmem.2 hHtr ⟨s, hSub.subset s hsN⟩ A'_H ⟨G_rel, hSub.subset G_rel hGN⟩).mp
          ((entry_sat_l L_H hExtH _ _ _ _).mp hA'Ent))
      obtain_dep ⟨_, hA'Pow, _, hA'Cnt, c_A', hc_A', hMemF⟩ := (hGspec s A'_N.val).mp hA'Pair
      have hA'W : M.MemberSubset A'_N.val W := (hPow_W A'_N.val).mp hA'Pow
      have hA'SubN : M.MemberSubset A'_N.val N := selem_countable_subset_l I
        (fun x y => hSmem.2 x y) hZFC hω hχ hωχ hH hSub hElem
        (hSeedN ω (hSubS67 ω ((hS6 ω).mpr (Or.inl ((hS5 ω).mpr (Or.inr rfl))))))
        A'_N.property hA'Cnt
      refine ⟨A'_N.val, A'_N.property,
        (fun x hx => (smem_subset_l I hSmem.1 hSmem.2 hHtr ⟨A_sub, hSub.subset A_sub hAsubN⟩ A'_H).mp hA'Sub _ hx),
        fun x hx => (hXeq x).mpr ⟨hA'SubN x hx, hA'W x hx⟩, ?_⟩
      exact (qval_mem_forcing_l O hZF hU' (hv' A'_N.val c_A' hc_A') hC_E'val).mp ⟨s, hsU', hMemF⟩
    · exact False.elim (hAbs hsCompat)
  let ρ𝒜 : Env E' 2 := ((⟨Fin.elim0, fun _ => C_E'⟩ : Env E' 0).push C_E').push (e' X)
  let φ𝒜 : UnarySchema 2 := { code := closedₛ .conj (.mem .newest (.bound 2)) (Formula.subset .newest (.bound 1)) }
  obtain ⟨𝒜, h𝒜'⟩ := ZF.separation_exists_d hE'ZF φ𝒜 ρ𝒜 (e' N)
  have h𝒜spec Z : E'.mem Z 𝒜 ↔ E'.mem Z (e' N) ∧ E'.mem Z C_E' ∧ E'.MemberSubset Z (e' X) := by
    refine (h𝒜' Z).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, φ𝒜, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_subset_iff, Definitional.Term.eval_newest, Term.eval_bound_one_push,
      Term.eval_bound_two_push]
    rfl
  have h𝒜Sub : E'.MemberSubset 𝒜 C_E' := fun Z hZ => ((h𝒜spec Z).mp hZ).2.1
  have h𝒜Cnt : E'.CardinalLessOrEqual J' 𝒜 (e' ω) := by
    obtain_dep ⟨f_inc, hf_inc⟩ := ZF.exists_inclusionInjection hE'ZF J' fun Z hZ => ((h𝒜spec Z).mp hZ).1
    obtain_dep ⟨f_N, hf_N⟩ := (hCntEq' N).mpr hNCnt
    exact ZF.exists_compositionInjection hE'ZF J' hf_inc hf_N
  have h𝒜Ne : ∃ a, E'.mem a 𝒜 := by
    obtain_dep ⟨e_inj, he_inj⟩ := ZF.exists_inclusionInjection hZF I fun x hx => False.elim (he_empty x hx)
    obtain_dep ⟨A', hA'N, _, hA'X, hA'CE⟩ := hClaim e_empty heEmptyN (fun x hx => False.elim (he_empty x hx)) ⟨e_inj, he_inj⟩
    refine ⟨e' A', (h𝒜spec _).mpr ⟨(he' N (e' A')).mpr ⟨A', hA'N, rfl⟩, hA'CE, fun y hy => ?_⟩⟩
    obtain ⟨x, hx, rfl⟩ := (he' A' y).mp hy
    exact (he' X (e' x)).mpr ⟨x, hA'X x hx, rfl⟩
  have h𝒜Dir : ∀ a b, E'.mem a 𝒜 → E'.mem b 𝒜 →
      ∃ c, E'.mem c 𝒜 ∧ E'.MemberSubset a c ∧ E'.MemberSubset b c := by
    intro a b ha hb_mem
    obtain ⟨A₁, hA₁N, rfl⟩ := (he' N a).mp ((h𝒜spec a).mp ha).1
    obtain ⟨A₂, hA₂N, rfl⟩ := (he' N b).mp ((h𝒜spec b).mp hb_mem).1
    have hA₁X : M.MemberSubset A₁ X := fun x hx =>
      (image_member_l e' hi' he').mp (((h𝒜spec (e' A₁)).mp ha).2.2 (e' x) ((he' A₁ (e' x)).mpr ⟨x, hx, rfl⟩))
    have hA₂X : M.MemberSubset A₂ X := fun x hx =>
      (image_member_l e' hi' he').mp (((h𝒜spec (e' A₂)).mp hb_mem).2.2 (e' x) ((he' A₂ (e' x)).mpr ⟨x, hx, rfl⟩))
    obtain_dep ⟨U_ab, hU_ab⟩ := KP.exists_unionOfTwo hKP A₁ A₂
    have hU_H : M.mem U_ab H := club_h_union_pair_mem_l hZFC hω hχ hωχ hH
      (hSub.subset A₁ hA₁N) (hSub.subset A₂ hA₂N) hU_ab
    let φU : Formula 1 3 := .conj (Formula.subset (.bound 1) .newest)
      (.conj (Formula.subset (.bound 2) .newest)
        (Formula.forallMem .newest (.disj (.mem .newest (.bound 2)) (.mem .newest (.bound 3)))))
    have hφU : φU.FreeClosed :=
      ⟨(Formula.subset_freeClosed_iff _ _).mpr ⟨rfl, rfl⟩,
       ⟨(Formula.subset_freeClosed_iff _ _).mpr ⟨rfl, rfl⟩,
        (Formula.forallMem_freeClosed _ _).mpr ⟨rfl, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩⟩⟩
    have hdU : φU.IsDelta0 :=
      .conj (.atom _ (by decide) _) (.conj (.atom _ (by decide) _) (.forallMem _ (.disj (.mem _ _) (.mem _ _))))
    have hUN : M.mem U_ab N := club_mem_of_unique_delta_l I hZF hω hSmem hSub hElem hHtr φU hφU hdU
      (Fin.cases A₁ (fun _ => A₂)) (fun i => by cases i using Fin.cases with | zero => exact hA₁N | succ _ => exact hA₂N)
      hU_H (by
        simp only [φU, Formula.satisfies_conj_iff, Formula.satisfies_subset_iff,
          Formula.satisfies_forallMem_iff, Formula.satisfies_disj_iff, Formula.satisfies_mem_iff,
          Definitional.Term.eval_newest, Term.eval_bound_two_push, Term.eval_bound_three_push]
        exact ⟨fun x hx => (hU_ab x).mpr (Or.inl hx), fun x hx => (hU_ab x).mpr (Or.inr hx),
          fun x hx => (hU_ab x).mp hx⟩)
      (fun U' _ hSat => by
        simp only [φU, Formula.satisfies_conj_iff, Formula.satisfies_subset_iff,
          Formula.satisfies_forallMem_iff, Formula.satisfies_disj_iff, Formula.satisfies_mem_iff,
          Definitional.Term.eval_newest, Term.eval_bound_two_push, Term.eval_bound_three_push] at hSat
        exact hZF.1.eq_of_same_members U' U_ab fun x => ⟨fun hx => (hU_ab x).mpr (hSat.2.2 x hx),
          fun hx => ((hU_ab x).mp hx).elim (hSat.1 x) (hSat.2.1 x)⟩)
    obtain_dep ⟨fX, hfX⟩ := (hSsub X hXS).2
    obtain ⟨i₁, hi₁⟩ := ZF.exists_inclusionInjection hZF I hA₁X
    obtain ⟨i₂, hi₂⟩ := ZF.exists_inclusionInjection hZF I hA₂X
    have hA₁Cnt : M.CardinalLessOrEqual I A₁ ω := ZF.exists_compositionInjection hZF I hi₁ hfX
    have hA₂Cnt : M.CardinalLessOrEqual I A₂ ω := ZF.exists_compositionInjection hZF I hi₂ hfX
    have hUCnt : M.CardinalLessOrEqual I U_ab ω := ZF.countable_union_two_l I hZF hω hA₁Cnt hA₂Cnt hU_ab
    have hUX : M.MemberSubset U_ab X := fun x hx => ((hU_ab x).mp hx).elim (hA₁X x) (hA₂X x)
    obtain_dep ⟨A', hA'N, hUA', hA'X, hA'CE⟩ := hClaim U_ab hUN hUX hUCnt
    refine ⟨e' A', (h𝒜spec _).mpr ⟨(he' N (e' A')).mpr ⟨A', hA'N, rfl⟩, hA'CE, fun y hy => ?_⟩,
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
      obtain_dep ⟨sx, hsx⟩ := KP.exists_singleton hKP x
      have hsxPair : Pair_d M sx x x := fun u => (hsx u).trans ⟨Or.inl, fun e => e.elim id id⟩
      have hsxH : M.mem sx H := ZFC.h_pair_l hZFC hω hχ hωχ hH hsxPair (hSub.subset x hxN) (hSub.subset x hxN)
      let φSx : Formula 1 2 := .conj (.mem (.bound 1) .newest)
        (Formula.forallMem .newest (Definitional.Project.Formula.extensionalEq .newest (.bound 2)))
      have hφSx : φSx.FreeClosed := ⟨⟨rfl, rfl⟩,
        (Formula.forallMem_freeClosed _ _).mpr ⟨rfl, club_extEq_freeClosed_l _ _ rfl rfl⟩⟩
      have hdSx : φSx.IsDelta0 := .conj (.mem _ _) (.forallMem _ (.atom _ _ _))
      have hsxN : M.mem sx N := club_mem_of_unique_delta_l I hZF hω hSmem hSub hElem hHtr φSx hφSx hdSx
        (fun _ => x) (fun _ => hxN) hsxH (by
          simp only [φSx, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
            Formula.satisfies_forallMem_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
            Definitional.Term.eval_newest, Term.eval_bound_two_push]
          exact ⟨(hsx x).mpr rfl, fun u hu => (hsx u).mp hu⟩)
        (fun s' _ hSat => by
          simp only [φSx, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
            Formula.satisfies_forallMem_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
            Definitional.Term.eval_newest, Term.eval_bound_two_push] at hSat
          exact hZF.1.eq_of_same_members s' sx fun u =>
            ⟨fun hu => (hsx u).mpr (hSat.2 u hu), fun hu => ((hsx u).mp hu) ▸ hSat.1⟩)
      have hsxX : M.MemberSubset sx X := fun u hu => ((hsx u).mp hu) ▸ hxX
      obtain_dep ⟨fX, hfX⟩ := (hSsub X hXS).2
      obtain_dep ⟨isx, hisx⟩ := ZF.exists_inclusionInjection hZF I hsxX
      have hsxCnt : M.CardinalLessOrEqual I sx ω := ZF.exists_compositionInjection hZF I hisx hfX
      obtain_dep ⟨A', hA'N, hsxA', hA'X, hA'CE⟩ := hClaim sx hsxN hsxX hsxCnt
      refine ⟨e' A', (h𝒜spec _).mpr ⟨(he' N (e' A')).mpr ⟨A', hA'N, rfl⟩, hA'CE, fun w hw => ?_⟩,
        (he' A' (e' x)).mpr ⟨x, hsxA' x ((hsx x).mpr rfl), rfl⟩⟩
      obtain ⟨u, hu, rfl⟩ := (he' A' w).mp hw
      exact (he' X (e' u)).mpr ⟨u, hA'X u hu, rfl⟩
    · rintro ⟨Z, hZ, hyZ⟩
      exact ((h𝒜spec Z).mp hZ).2.2 y hyZ
  have heXC := ZFC.cc_club_directed_l J' hE'ZFC hE'ω hCE' h𝒜Sub h𝒜Cnt h𝒜Ne h𝒜Dir hUnion
  exact hNoMeet' ⟨e' X, heXC, (he' S_cc (e' X)).mpr ⟨X, hXS, rfl⟩⟩

/-- 在任意 ZFC 模型中，`ω`-闭力迫保持地模型内部可数子集族的平稳性。 -/
theorem closed_preserves_cc_stationary_l {M : Structure.{u}} {B R z : M.Domain}
    (O : Cond_order_d M B R z) (hZFC : M.Models ZFC) {U : M.Domain → Prop}
    (hU : Generic_d M B R z U) {ω W b S_cc : M.Domain}
    (hω : M.IsOmega ω)
    (hc : Closed_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) B R z ω)
    (hb : U b)
    (e : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B R z U).Domain)
    (_hi : Function.Injective e)
    (_he : ∀ a y, (extension_l M (ZFC.models_zf_l hZFC) B R z U).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (hv : ∀ a s, Check_d M b a s → Qval_d M B R z U s (e a))
    (hSsub : ∀ X, M.mem X S_cc → M.MemberSubset X W ∧
      M.CardinalLessOrEqual (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) X ω)
    (hSstat : ∀ C, Cc_club_d (kpair_interpretation_l M hZFC.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω W C →
      ∃ X, M.mem X C ∧ M.mem X S_cc)
    {C_E : (extension_l M (ZFC.models_zf_l hZFC) B R z U).Domain}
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
  let ψIn : Formula 1 4 :=
    .conj (cc_club_m kpair_convention_l (.bound 0) (.bound 1) (.bound 2))
      (.neg (.existsE (.conj (.mem .newest (.bound 3)) (.mem .newest (.bound 4)))))
  have hψInClosed : ψIn.FreeClosed :=
    ⟨cc_club_m_freeClosed _ _ _ _ rfl rfl rfl, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  let ρIn : Env M 4 := club_env4_d c_ω c_W τ_C c_S
  let ηIn : Env E 4 := club_env4_d (e ω) (e W) C_E (e S_cc)
  have hρInName : ∀ t : Term 4, Name_d M B (t.eval ρIn) := fun t => by
    cases t with
    | free _ => exact hcω_name
    | bound i =>
      exact Fin.cases hcω_name (Fin.cases hcW_name (Fin.cases hτC_name (fun _ => hcS_name))) i
  have hρInVal : Env_val_d (R := R) (z := z) (U := U) hZF ρIn ηIn := fun t => by
    cases t with
    | free _ => exact hv ω c_ω hcω
    | bound i =>
      exact Fin.cases (hv ω c_ω hcω) (Fin.cases (hv W c_W hcW)
        (Fin.cases hτC_val (fun _ => hv S_cc c_S hcS))) i
  have hηSat : Formula.satisfies ηIn ψIn := by
    refine (Formula.satisfies_conj_iff _ _ _).mpr ⟨(cc_club_sat_l J hEZF.1 ηIn (.bound 0) (.bound 1) (.bound 2)).mpr hCE, ?_⟩
    refine (Formula.satisfies_neg_iff _ _).mpr fun hex => hNoMeet ?_
    obtain_dep ⟨X_E, hX_sat⟩ := (Formula.satisfies_exists_iff _ _).mp hex
    obtain_dep ⟨hX1, hX2⟩ := (Formula.satisfies_conj_iff _ _ _).mp hX_sat
    exact ⟨X_E, hX1, hX2⟩
  obtain_dep ⟨q_bad, hq_badU, hq_badFor⟩ := (forcing_truth_l O hZF hU ψIn hψInClosed ρIn ηIn hρInVal).mpr hηSat
  obtain_dep ⟨p₀, hp₀U, hp₀q, hp₀b⟩ := hU.directed q_bad b hq_badU hb
  have hp₀B := (hU.proper p₀ hp₀U).1
  have hp₀z := (hU.proper p₀ hp₀U).2
  have hp₀Force : Forces_d M B R z ψIn ρIn p₀ :=
    (forces_regular_l O hZF ψIn ρIn hρInName).1 q_bad p₀ (hU.proper q_bad hq_badU).1 ⟨hp₀B, hp₀z, hp₀q⟩ hq_badFor
  let eArgs : Fin 4 → Term 12 := club_term4_d (.bound 9) (.bound 10) (.bound 8) (.bound 11)
  have heArgs : ∀ i, (eArgs i).freeSupport = [] := fun ⟨k, _⟩ => by
    match k with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  let φ : Formula 1 12 :=
    .conj (cond_order_m (.bound 0) (.bound 1) (.bound 2))
    (.conj (Formula.isOmega (.bound 3))
    (.conj (closed_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
    (.conj (Formula.forallMem (.bound 5) (.conj (Formula.subset .newest (.bound 5))
        (Formula.cardinalLessOrEqual kpair_convention_l .newest (.bound 4))))
    (.conj (.forallE (.imp (cc_club_m kpair_convention_l (.bound 4) (.bound 5) .newest)
        (Formula.existsMem .newest (.mem .newest (.bound 7)))))
    (.conj (.mem (.bound 6) (.bound 0))
    (.conj (below_m (.bound 0) (.bound 1) (.bound 2) (.bound 7) (.bound 6))
    (.conj (name_m (.bound 0) (.bound 8))
    (.conj (check_m (.bound 6) (.bound 3) (.bound 9))
    (.conj (check_m (.bound 6) (.bound 4) (.bound 10))
    (.conj (check_m (.bound 6) (.bound 5) (.bound 11))
      (force_at_m ψIn eArgs (.bound 0) (.bound 1) (.bound 2) (.bound 7))))))))))))
  have hφClosed : φ.FreeClosed := by
    refine_pack ⟨cond_order_m_freeClosed _ _ _ rfl rfl rfl,
      Formula.isOmega_freeClosed _ rfl,
      closed_m_freeClosed _ _ _ _ rfl rfl rfl rfl,
      (Formula.forallMem_freeClosed _ _).mpr ⟨rfl,
        ⟨(Formula.subset_freeClosed_iff _ _).mpr ⟨rfl, rfl⟩,
          Formula.cardinalLessOrEqual_freeClosed _ _ _ rfl rfl⟩⟩,
      ⟨cc_club_m_freeClosed _ _ _ _ rfl rfl rfl,
        (Formula.existsMem_freeClosed _ _).mpr ⟨rfl, ⟨rfl, rfl⟩⟩⟩,
      ⟨rfl, rfl⟩,
      below_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
      name_m_freeClosed _ _ rfl rfl,
      check_m_freeClosed _ _ _ rfl rfl rfl,
      check_m_freeClosed _ _ _ rfl rfl rfl,
      check_m_freeClosed _ _ _ rfl rfl rfl,
      force_at_closed_l _ _ _ _ _ _ hψInClosed heArgs rfl rfl rfl rfl⟩
  let ρ : Env M 12 := club_env12_d B R z ω W S_cc b p₀ τ_C c_ω c_W c_S
  have hRaw (K : Structure.{u}) (hK : K.Models ZFC) (η : Env K 12) : Formula.satisfies η φ ↔
      let I_K := kpair_interpretation_l K hK.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hK)))
      Cond_order_d K (η.bound 0) (η.bound 1) (η.bound 2) ∧
      K.IsOmega (η.bound 3) ∧
      Closed_d I_K (η.bound 0) (η.bound 1) (η.bound 2) (η.bound 3) ∧
      (∀ X, K.mem X (η.bound 5) → K.MemberSubset X (η.bound 4) ∧ K.CardinalLessOrEqual I_K X (η.bound 3)) ∧
      (∀ C, Cc_club_d I_K (η.bound 3) (η.bound 4) C → ∃ X, K.mem X C ∧ K.mem X (η.bound 5)) ∧
      K.mem (η.bound 6) (η.bound 0) ∧
      Below_d K (η.bound 0) (η.bound 1) (η.bound 2) (η.bound 7) (η.bound 6) ∧
      Name_d K (η.bound 0) (η.bound 8) ∧
      Check_d K (η.bound 6) (η.bound 3) (η.bound 9) ∧
      Check_d K (η.bound 6) (η.bound 4) (η.bound 10) ∧
      Check_d K (η.bound 6) (η.bound 5) (η.bound 11) ∧
      Forces_d K (η.bound 0) (η.bound 1) (η.bound 2) ψIn
        (club_env4_d (η.bound 9) (η.bound 10) (η.bound 8) (η.bound 11)) (η.bound 7) := by
    let I_K := kpair_interpretation_l K hK.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hK)))
    simp only [schema_read, φ, Formula.satisfies_conj_iff, cond_order_sat_l hK.1, Formula.satisfies_isOmega_iff,
      closed_sat_l I_K hK.1, Formula.satisfies_forallMem_iff, Formula.satisfies_subset_iff,
      Formula.satisfies_cardinalLessOrEqual_iff I_K hK.1, Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff, cc_club_sat_l I_K hK.1, Formula.satisfies_existsMem_iff,
      Formula.satisfies_mem_iff, below_sat_l K hK.1, name_sat_l K hK.1, check_sat_l K hK.1,
      force_at_sat_l, Definitional.Term.eval_newest, Term.eval_bound_four_push,
      Term.eval_bound_five_push, Term.eval_bound_six_push, Term.eval_bound_seven_push]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))))))))))
    exact forces_env_l (B := η.bound 0) (R := η.bound 1) (z := η.bound 2) hK.1 ψIn hψInClosed
      ⟨fun i => (eArgs i).eval η, η.free⟩
      (club_env4_d (η.bound 9) (η.bound 10) (η.bound 8) (η.bound 11))
      (fun i => Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) i) _
  have hFalse : Formula.satisfies ρ (.neg .truth) := by
    apply FirstOrderSemantics.countable_consequence_l (Γ := ZFC) φ (.neg .truth) hφClosed
      (by simp only [Definitional.Formula.FreeClosed]) (fun K hK enumK hEnumK η hη => by
        obtain_dep ⟨OK, hωK, hcK, hSubK, hStatK, hbBK, hp₀bK, hτK, hcωK, hcWK, hcSK, hForceK⟩ := (hRaw K hK η).mp hη
        exact (Formula.satisfies_neg_iff _ _).mpr fun _ =>
          closed_preserves_cc_stationary_countable_l hK enumK hEnumK OK hωK hcK hSubK hStatK
            hbBK hp₀bK hτK hcωK hcWK hcSK hForceK)
      hZFC ρ ((hRaw M hZFC ρ).mpr ⟨O, hω, hc, hSsub, hSstat, hbB, ⟨hp₀B, hp₀z, hp₀b⟩,
        hτC_name, hcω, hcW, hcS, hp₀Force⟩)
  exact (Formula.satisfies_neg_iff _ _).mp hFalse ((Formula.satisfies_truth_iff _).mpr trivial)

end ClosedPreservesCcStationary

section BijCcToOc

/-- 给定双向满射 `f : κ ↔ H`，将 `H` 上的 `Cc`-平稳集转化为 `κ` 上的序数平稳集 `Oc_stationary_d κ`。 -/
theorem bij_cc_to_oc_stationary_l {M : Structure.{u}} (hZFC : M.Models ZFC)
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
  have hκReg : M.IsRegularCardinal I κ := ZFC.hartogs_regular_l I hZFC hω hωInf hκ
  let φT : UnarySchema 2 := {
    code := closedₛ .existsE (.conj (.mem .newest (.bound 3))
      (.forallE (.iff (.mem .newest (.bound 1))
        (.existsE (.conj (.mem .newest (.bound 3))
          (Formula.orderedPairMem kpair_convention_l .newest (.bound 1) (.bound 4))))))) }
  let ρT : Env M 2 := ((⟨Fin.elim0, fun _ => S_cc⟩ : Env M 0).push S_cc).push f
  obtain_dep ⟨T, hT'⟩ := ZF.separation_exists_d hZF φT ρT κ
  have hTspec α : M.mem α T ↔ M.mem α κ ∧ ∃ Z, M.mem Z S_cc ∧
      ∀ x, M.mem x Z ↔ ∃ ξ, M.mem ξ α ∧ M.PairMember I ξ x f := by
    refine (hT' α).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, φT, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
      Formula.satisfies_orderedPairMem_iff I, Definitional.Term.eval_newest,
      Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push]
    rfl
  refine ⟨T, ⟨fun α hα => ((hTspec α).mp hα).1, fun C hC => ?_⟩, hTspec⟩
  obtain_dep ⟨Pow_H, hPow_H⟩ := ZF.exists_powerSet hZF H
  let ρK : Env M 2 := ((⟨Fin.elim0, fun _ => C⟩ : Env M 0).push C).push f
  let φK : UnarySchema 2 := {
    code := closedₛ .existsE (.conj (.mem .newest (.bound 3))
      (.forallE (.iff (.mem .newest (.bound 2))
        (.existsE (.conj (.mem .newest (.bound 2))
          (Formula.orderedPairMem kpair_convention_l .newest (.bound 1) (.bound 4))))))) }
  obtain_dep ⟨K_C, hKC'⟩ := ZF.separation_exists_d hZF φK ρK Pow_H
  have hKC Z : M.mem Z K_C ↔ M.MemberSubset Z H ∧ ∃ α, M.mem α C ∧
      ∀ x, M.mem x Z ↔ ∃ ξ, M.mem ξ α ∧ M.PairMember I ξ x f := by
    refine (hKC' Z).trans (and_congr (hPow_H Z) ?_)
    simp only [schema_read, φK, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
      Formula.satisfies_orderedPairMem_iff I, Definitional.Term.eval_newest,
      Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push]
    rfl
  have hImExists α (_ : M.mem α κ) : ∃ Z, M.MemberSubset Z H ∧
      ∀ x, M.mem x Z ↔ ∃ ξ, M.mem ξ α ∧ M.PairMember I ξ x f := by
    let φSub : UnarySchema 2 := { code := closedₛ .existsE (.conj (.mem .newest (.bound 3))
      (Formula.orderedPairMem kpair_convention_l .newest (.bound 1) (.bound 2))) }
    obtain_dep ⟨Z, hZ⟩ := ZF.separation_exists_d hZF φSub ((⟨Fin.elim0, fun _ => α⟩ : Env M 0).push α |>.push f) H
    refine ⟨Z, fun x hx => ((hZ x).mp hx).1, fun x => (hZ x).trans ?_⟩
    simp only [schema_read, φSub, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_orderedPairMem_iff I, Definitional.Term.eval_newest,
      Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push]
    exact ⟨fun ⟨hxH, ξ, hξ, hpf⟩ => ⟨ξ, hξ, hpf⟩,
      fun ⟨ξ, hξ, hpf⟩ => ⟨hf.1.1.output_mem_of_pairMember hpf, ξ, hξ, hpf⟩⟩
  have hKC_club : Cc_club_d I ω H K_C := by
    refine ⟨fun Z hZ => ?_, fun A hAH hAc => ?_, fun g N hg _ hu => ?_⟩
    · obtain_dep ⟨hZH, α, hαC, hZeq⟩ := (hKC Z).mp hZ
      have hακ := hC.1.1 α hαC
      obtain ⟨gα, hgα⟩ := (hκ.2 α (hκ.1.mem hακ)).mp hακ
      let ρInv : Env M 2 := ((⟨Fin.elim0, fun _ => α⟩ : Env M 0).push α).push f
      let φInv : BinarySchema 2 := {
        code := closedₛ .conj (.mem .newest (.bound 3))
          (Formula.orderedPairMem kpair_convention_l .newest (.bound 1) (.bound 2)) }
      obtain_dep ⟨gZ, hgZ, hgZspec⟩ := ZFC.uniformize_formula_l I hZFC φInv ρInv (X := Z) (Y := α) (by
        intro x hx
        obtain_dep ⟨ξ, hξ, hfx⟩ := (hZeq x).mp hx
        refine ⟨ξ, hξ, ?_⟩
        simp only [schema_eval, φInv, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
          Formula.satisfies_orderedPairMem_iff I, Definitional.Term.eval_newest,
          Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push]
        exact ⟨hξ, hfx⟩)
      have hInj : M.IsSetInjectionFromTo I gZ Z α := by
        refine ⟨hgZ, fun x₁ x₂ ξ hx₁ hx₂ => ?_⟩
        have h1 := hgZspec x₁ ξ hx₁
        have h2 := hgZspec x₂ ξ hx₂
        simp only [schema_eval, φInv, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
          Formula.satisfies_orderedPairMem_iff I, Definitional.Term.eval_newest,
          Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push] at h1 h2
        exact hf.1.1.1.2 ξ x₁ x₂ h1.2 h2.2
      exact ⟨hZH, ZF.exists_compositionInjection hZF I hInj hgα⟩
    · let ρPre : Env M 2 := ((⟨Fin.elim0, fun _ => A⟩ : Env M 0).push A).push f
      let φPre : UnarySchema 2 := {
        code := closedₛ .existsE (.conj (.mem .newest (.bound 3))
          (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 2))) }
      obtain_dep ⟨B_A, hBA⟩ := ZF.separation_exists_d hZF φPre ρPre κ
      have hBAspec ξ : M.mem ξ B_A ↔ M.mem ξ κ ∧ ∃ x, M.mem x A ∧ M.PairMember I ξ x f := by
        refine (hBA ξ).trans (and_congr_right fun _ => ?_)
        simp only [schema_read, φPre, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
          Formula.satisfies_mem_iff, Formula.satisfies_orderedPairMem_iff I,
          Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_two_push,
          Term.eval_bound_three_push]
        rfl
      let φSurj : BinarySchema 1 := { code := closedₛ Formula.orderedPairMem kpair_convention_l .newest (.bound 1) (.bound 2) }
      obtain_dep ⟨hAB, hhAB, hhSpec⟩ := ZFC.uniformize_formula_l I hZFC φSurj
        ((⟨Fin.elim0, fun _ => f⟩ : Env M 0).push f) (X := A) (Y := B_A) (by
          intro x hx
          obtain_dep ⟨ξ, hξκ, hξx⟩ := hf.2 x (hAH x hx)
          exact ⟨ξ, (hBAspec ξ).mpr ⟨hξκ, x, hx, hξx⟩, by
            simp only [schema_eval, φSurj, Formula.satisfies_orderedPairMem_iff I,
              Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
              Term.eval_bound_two_push]
            exact hξx⟩)
      have hhSurj : M.IsSetSurjectiveOnto I hAB A B_A := fun ξ hξ => by
        obtain_dep ⟨hξκ, x, hxA, hfx⟩ := (hBAspec ξ).mp hξ
        obtain_dep ⟨ξ', _, hxξ'⟩ := hhAB.2.2 x hxA
        have hfx' : M.PairMember I ξ' x f := by
          simpa only [schema_eval, φSurj, Formula.satisfies_orderedPairMem_iff I,
            Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
            Term.eval_bound_two_push] using hhSpec x ξ' hxξ'
        exact ⟨x, hxA, (hf.1.2 ξ ξ' x hfx hfx') ▸ hxξ'⟩
      obtain_dep ⟨fCnt, hfCnt⟩ := hAc
      have hBACnt : M.CardinalLessOrEqual I B_A ω := by
        obtain_dep ⟨gB, hgB⟩ := ZFC.surjection_bound_l I hZFC hhAB hhSurj
        exact ZF.exists_compositionInjection hZF I hgB hfCnt
      obtain_dep ⟨β₀, hβ₀κ, hBound⟩ := (ZF.small_subset_bounded_l I hZF hκReg
        (fun ξ hξ => ((hBAspec ξ).mp hξ).1) hωκ hBACnt).exists_bound
      obtain_dep ⟨β, hβκ, hβ₀β⟩ := hκReg.isLimitOrdinal.2.2 β₀ hβ₀κ
      obtain_dep ⟨α, hαC, hβα⟩ := hC.2 β hβκ
      have hακ := hC.1.1 α hαC
      obtain_dep ⟨Z, hZH, hZeq⟩ := hImExists α hακ
      refine ⟨Z, (hKC Z).mpr ⟨hZH, α, hαC, hZeq⟩, fun x hxA => (hZeq x).mpr ?_⟩
      obtain_dep ⟨ξ, hξκ, hξx⟩ := hf.2 x (hAH x hxA)
      have hξBA := (hBAspec ξ).mpr ⟨hξκ, x, hxA, hξx⟩
      have hξβ : M.mem ξ β := (hBound ξ hξBA).elim (fun e => e ▸ hβ₀β)
        (fun hlt => (hκ.1.mem hβκ).transitive β₀ hβ₀β ξ hlt)
      exact ⟨ξ, (hκ.1.mem hακ).transitive β hβα ξ hξβ, hξx⟩
    · let ρIdx : Env M 3 := (((⟨Fin.elim0, fun _ => f⟩ : Env M 0).push f).push C).push g
      let φIdx : BinarySchema 3 := {
        code := closedₛ .existsE (.conj (Formula.orderedPairMem kpair_convention_l (.bound 2) .newest (.bound 3))
          (.conj (.mem (.bound 1) (.bound 4))
            (.forallE (.iff (.mem .newest (.bound 1))
              (.existsE (.conj (.mem .newest (.bound 3))
                (Formula.orderedPairMem kpair_convention_l .newest (.bound 1) (.bound 7)))))))) }
      have hIdx i α : φIdx.denote ρIdx i α ↔
          ∃ U, M.PairMember I i U g ∧ M.mem α C ∧
            ∀ x, M.mem x U ↔ ∃ ξ, M.mem ξ α ∧ M.PairMember I ξ x f := by
        simp only [schema_eval, φIdx, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
          Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_mem_iff, Formula.satisfies_forall_iff,
          Formula.satisfies_iff_iff, Definitional.Term.eval_newest, Term.eval_bound_one_push,
          Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push,
          Term.eval_bound_seven_push]
        rfl
      obtain_dep ⟨hseq, hhseq, hhSpec⟩ := ZFC.uniformize_formula_l I hZFC φIdx ρIdx (X := ω) (Y := C) (by
        intro i hi
        obtain_dep ⟨U, hUKC, hiU⟩ := hg.2.2 i hi
        obtain_dep ⟨_, α, hαC, hUeq⟩ := (hKC U).mp hUKC
        exact ⟨α, hαC, (hIdx i α).mpr ⟨U, hiU, hαC, hUeq⟩⟩)
      obtain_dep ⟨A_ord, hA_ord⟩ := ZF.exists_range_of_setFunction hZF I hhseq.1 hhseq.2.1
      have hAC : M.MemberSubset A_ord C := fun α hα =>
        let ⟨_, hiα⟩ := (hA_ord α).mp hα
        ((hIdx _ α).mp (hhSpec _ α hiα)).choose_spec.2.1
      have hAκ : M.MemberSubset A_ord κ := fun α hα => hC.1.1 α (hAC α hα)
      by_cases hMax : ∃ α₀, M.mem α₀ A_ord ∧ ∀ α, M.mem α A_ord → M.mem α α₀ ∨ α = α₀
      · obtain_dep ⟨α₀, hα₀A, hα₀Max⟩ := hMax
        obtain_dep ⟨Z₀, hZ₀H, hZ₀eq⟩ := hImExists α₀ (hAκ α₀ hα₀A)
        have hNZ₀ : N = Z₀ := hZF.1.eq_of_same_members N Z₀ fun x => ⟨fun hx => by
          obtain_dep ⟨i, U, hiU, hxU⟩ := (hu x).mp hx
          have hiω := hg.input_mem_of_pairMember hiU
          obtain_dep ⟨α, _, hiα⟩ := hhseq.2.2 i hiω
          obtain_dep ⟨U', hiU', _, hU'eq⟩ := (hIdx i α).mp (hhSpec i α hiα)
          have rflU := hg.1.2 i U U' hiU hiU'
          subst U'
          obtain_dep ⟨ξ, hξα, hfx⟩ := (hU'eq x).mp hxU
          have hαA : M.mem α A_ord := (hA_ord α).mpr ⟨i, hiα⟩
          have hξα₀ : M.mem ξ α₀ := (hα₀Max α hαA).elim
            (fun h => (hκ.1.mem (hAκ α₀ hα₀A)).transitive α h ξ hξα) (fun e => e ▸ hξα)
          exact (hZ₀eq x).mpr ⟨ξ, hξα₀, hfx⟩,
          fun hx => by
            obtain_dep ⟨ξ, hξα₀, hfx⟩ := (hZ₀eq x).mp hx
            obtain ⟨i, hiα₀⟩ := (hA_ord α₀).mp hα₀A
            obtain_dep ⟨U, hiU, _, hUeq⟩ := (hIdx i α₀).mp (hhSpec i α₀ hiα₀)
            exact (hu x).mpr ⟨i, U, hiU, (hUeq x).mpr ⟨ξ, hξα₀, hfx⟩⟩⟩
        exact hNZ₀ ▸ (hKC Z₀).mpr ⟨hZ₀H, α₀, hAC α₀ hα₀A, hZ₀eq⟩
      · have hNoMax : ∀ α, M.mem α A_ord → ∃ β, M.mem β A_ord ∧ M.mem α β := fun α hα => by
          apply Classical.byContradiction
          intro hNo
          apply hMax
          refine ⟨α, hα, fun β hβ => ?_⟩
          rcases hκ.1.wellOrder.linear.compare β (hAκ β hβ) α (hAκ α hα) with he | hlt | hgt
          · exact Or.inr (hZF.1.eq_of_same_members β α he)
          · exact Or.inl hlt
          · exact False.elim (hNo ⟨β, hβ, hgt⟩)
        obtain ⟨α_sup, hα_sup⟩ := KP.exists_union hKP A_ord
        have hAsupCnt : M.CardinalLessOrEqual I A_ord ω := ZFC.surjection_bound_l I hZFC
          ⟨hhseq.1, hhseq.2.1, fun i hi => (hhseq.2.2 i hi).imp fun α h => ⟨(hA_ord α).mpr ⟨i, h.2⟩, h.2⟩⟩
          fun α hα => ((hA_ord α).mp hα).imp fun i hi => ⟨hhseq.input_mem_of_pairMember hi, hi⟩
        obtain_dep ⟨b_sup, hbκ, hbSup⟩ := (ZF.small_subset_bounded_l I hZF hκReg hAκ hωκ hAsupCnt).exists_bound
        have hSupSubκ : M.MemberSubset α_sup κ := fun ξ hξ => by
          obtain_dep ⟨α, hαA, hξα⟩ := (hα_sup ξ).mp hξ
          exact hκ.1.transitive α (hAκ α hαA) ξ hξα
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
          exact ordinal_down_l hKP hSupOrd hκ.1 hsubB' hb'κ
        have hAcc : Ideal.Oc_acc_d C α_sup := by
          obtain_dep ⟨e₀, he₀, he₀ω⟩ := hω.1.1
          obtain_dep ⟨α₀, _, he₀α₀⟩ := hhseq.2.2 e₀ he₀ω
          obtain_dep ⟨β₀, hβ₀A, hα₀β₀⟩ := hNoMax α₀ ((hA_ord α₀).mpr ⟨e₀, he₀α₀⟩)
          refine ⟨⟨α₀, (hα_sup α₀).mpr ⟨β₀, hβ₀A, hα₀β₀⟩, hAC α₀ ((hA_ord α₀).mpr ⟨e₀, he₀α₀⟩)⟩, fun γ hγ => ?_⟩
          obtain_dep ⟨α, hαA, hγα⟩ := (hα_sup γ).mp hγ
          obtain_dep ⟨β, hβA, hαβ⟩ := hNoMax α hαA
          exact ⟨α, (hα_sup α).mpr ⟨β, hβA, hαβ⟩, hγα, hAC α hαA⟩
        have hSupC : M.mem α_sup C := hC.1.2 α_sup hSupκ hAcc
        obtain_dep ⟨Z_sup, hZ_supH, hZ_supEq⟩ := hImExists α_sup hSupκ
        have hNSup : N = Z_sup := hZF.1.eq_of_same_members N Z_sup fun x => ⟨fun hx => by
          obtain_dep ⟨i, U, hiU, hxU⟩ := (hu x).mp hx
          have hiω := hg.input_mem_of_pairMember hiU
          obtain_dep ⟨α, _, hiα⟩ := hhseq.2.2 i hiω
          obtain_dep ⟨U', hiU', _, hU'eq⟩ := (hIdx i α).mp (hhSpec i α hiα)
          have rflU := hg.1.2 i U U' hiU hiU'
          subst U'
          obtain_dep ⟨ξ, hξα, hfx⟩ := (hU'eq x).mp hxU
          obtain_dep ⟨β, hβA, hαβ⟩ := hNoMax α ((hA_ord α).mpr ⟨i, hiα⟩)
          exact (hZ_supEq x).mpr ⟨ξ, (hα_sup ξ).mpr ⟨β, hβA, (hκ.1.mem (hAκ β hβA)).transitive α hαβ ξ hξα⟩, hfx⟩,
          fun hx => by
            obtain_dep ⟨ξ, hξsup, hfx⟩ := (hZ_supEq x).mp hx
            obtain_dep ⟨α, hαA, hξα⟩ := (hα_sup ξ).mp hξsup
            obtain ⟨i, hiα⟩ := (hA_ord α).mp hαA
            obtain_dep ⟨U, hiU, _, hUeq⟩ := (hIdx i α).mp (hhSpec i α hiα)
            exact (hu x).mpr ⟨i, U, hiU, (hUeq x).mpr ⟨ξ, hξα, hfx⟩⟩⟩
        exact hNSup ▸ (hKC Z_sup).mpr ⟨hZ_supH, α_sup, hSupC, hZ_supEq⟩
  obtain_dep ⟨Z, hZK, hZS⟩ := hSstat K_C hKC_club
  obtain_dep ⟨_, α, hαC, hZeq⟩ := (hKC Z).mp hZK
  exact ⟨α, (hTspec α).mpr ⟨hC.1.1 α hαC, Z, hZS, hZeq⟩, hαC⟩

/-- 迹保留双射特征：若 `f : κ ↔ H` 满足对 `κ` 中元素的轨迹等价和像配对保持，
    则壳 `Z ∩ H` 恰好等于 `f` 在迹序数集 `b ⊆ κ` 上的像。 -/
theorem bij_hull_trace_eq_l {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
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
    exact ⟨ξ, (hbZ ξ hξκ).mpr ((hZpair ξ x hξκ hxH hfx).mpr hxZ), hfx⟩
  · rintro ⟨ξ, hξb, hfx⟩
    have hξκ := hbκ ξ hξb
    have hxH := hf.1.1.output_mem_of_pairMember hfx
    exact ⟨(hZpair ξ x hξκ hxH hfx).mp ((hbZ ξ hξκ).mp hξb), hxH⟩

end BijCcToOc

end YesMetaZFC.SetTheory.Pmax.Prep

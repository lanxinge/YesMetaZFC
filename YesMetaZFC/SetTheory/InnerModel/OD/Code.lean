import YesMetaZFC.Model.SetTheory.Internal.Hereditary
import YesMetaZFC.Model.SetTheory.Types.CanonicalCode
import YesMetaZFC.SetTheory.Cumulative
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.Model.SetTheory.Internal.FiniteSource
import YesMetaZFC.Model.SetTheory.LevyReflection
import YesMetaZFC.SetTheory.Card.FiniteParameters

section _merged_0_Syntax
/-! # 内部序数可定义性的公式

定义码为 (层高度，公式自然数码，有限序数参数列的规范码)。量化的公式、长度、
序列和满足表全部属于原模型；候选值占零号变量，列外赋值固定为空集。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Od_local_d / od_local_m (ω X e a s x) in M using I :=
  ⟪Ssk_mem_d(ω, X, e, a, e, s, x) ∧
    (∀ y, Ssk_mem_d(ω, X, e, a, e, s, y) → Formula.satisfies_extensionalEq_iff_eq(y, x))⟫

set_predicate Od_code_d / od_code_m (θ z p x) in M using I :=
  ⟪∃ ω X e a s, Formula.satisfies_isOmega_iff(ω) ∧ v_sat_l(θ, X) ∧
    Formula.satisfies_isEmpty_iff(e) ∧ e ∈ X ∧ Sc_num_d(ω, a, z) ∧ oc_seq_sat_l(ω, s, p) ∧
    Od_local_d(ω, X, e, a, s, x)⟫

set_predicate Od_in_d / od_in_m (x) in M using I :=
  ⟪∃ θ z p, Od_code_d(θ, z, p, x)⟫

theorem od_code_unique_l (hZF : M.Models ZF) {θ z p x y}
    (hx : Od_code_d I θ z p x) (hy : Od_code_d I θ z p y) : x = y := by
  obtain_dep ⟨ω, X, e, a, s, hω, hX, he, _, ha, hs, hx⟩ := hx
  obtain_dep ⟨ω', Y, f, b, t, hω', hY, hf, _, hb, ht, hy⟩ := hy
  have eq := hZF.1.eq_of_same_members ω' ω (fun i =>
    ⟨hω'.2 ω hω.1 i, hω.2 ω' hω'.1 i⟩)
  subst ω'
  have eq := ZF.v_unique_l I hZF hY hX; subst Y
  have eq := hZF.1.eq_of_same_members f e (fun i => iff_of_false (hf i) (he i)); subst f
  have eq := sc_num_injective_l I hZF hω hb ha; subst b
  have eq := oc_seq_injective_l I hZF hω ht hs; subst t
  exact hy.2 x hx.1

theorem od_code_types_l (hZF : M.Models ZF) {θ z p x} (h : Od_code_d I θ z p x) :
    M.IsOrdinal θ ∧ M.IsOrdinal z ∧ M.IsOrdinal p := by
  obtain_dep ⟨ω, _, _, _, _, hω, hX, _, _, ha, hs, _⟩ := h
  exact ⟨v_ordinal_l I hX, hω.members_areOrdinals (ZF.modelsKP hZF) z (sc_num_natural_l I hZF hω ha),
    oc_seq_ordinal_l I hZF hs⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Syntax

section _merged_1_Source
/-! # 内部 OD 与原公式唯一可定义性的等价

正向以有限反射把原定义送入一个实际 V 层，再统一编译全部候选值。反向使用
同一条标准解码公式，只需三个序数参数；即使内部公式和参数长度非标准亦成立。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 宿主有限原公式、有限个模型内序数参数的通常唯一可定义性。 -/
noncomputable def Od_ext_d (x : M.Domain) : Prop := ∃ d, ∃ φ : UnarySchema d, ∃ ρ : Env M d,
  (∀ i, M.IsOrdinal (ρ.bound i)) ∧ ∀ y, φ.denote ρ y ↔ y = x

/-- 反射与内部编译实际生成定义码；不要求背景模型传递或 ω 标准。 -/
theorem od_source_l (hZF : M.Models ZF) {d} (φ : UnarySchema d) (ρ : Env M d)
    (hρ : ∀ i, M.IsOrdinal (ρ.bound i)) {x} (hx : ∀ y, φ.denote ρ y ↔ y = x) : Od_in_d I x := by
  -- 有限参数与空集组成序数字母表；编译取得的同一参数列供全部候选值使用。
  obtain ⟨ω, hω⟩ := ZF.exists_omega hZF
  obtain_dep ⟨e, he⟩ := KP.exists_empty (ZF.modelsKP hZF)
  obtain_dep ⟨B, _, hB⟩ := ZF.finite_params_l I hZF hω (Fin.cases e ρ.bound)
  have heB : M.mem e B := (hB e).mpr ⟨0, rfl⟩
  have hpB i : M.mem (ρ.bound i) B := (hB _).mpr ⟨i.succ, rfl⟩
  have hBo b (hb : M.mem b B) : M.IsOrdinal b := by
    obtain ⟨i, rfl⟩ := (hB b).mp hb
    exact Fin.cases (Structure.IsOrdinal.of_no_members he) hρ i
  obtain_dep ⟨a, n, s, ⟨m, F, k, ha⟩, hn, hs, hc⟩ :=
    source_finite_compile_l I hZF hω he heB φ.code.erase φ.code.closed ρ.bound hpB
  obtain_dep ⟨p, hp⟩ := oc_seq_exists_l I hZF hn
    ⟨⟨hω.members_areOrdinals (ZF.modelsKP hZF) n hn, hs.1, hs.2.1⟩,
      fun _ _ b hb => hBo b (hs.output_mem_of_pairMember hb)⟩
  obtain_dep ⟨z, hz⟩ := sc_num_exists_l I hZF hω ha
  -- 只反射给定的原公式；同层的全部参数赋值均保持其真值。
  obtain_dep ⟨A, hA⟩ := KP.exists_insert (ZF.modelsKP hZF) B x
  obtain_dep ⟨θ, X, hX, _, hAX, hr⟩ := ZF.lr_reflect_l I hZF φ.code.erase φ.code.closed A
  have ht := v_transitive_l I hX
  have hBX : M.MemberSubset B X := fun b hb => ht A hAX b ((hA b).mpr (Or.inl hb))
  have hxX : M.mem x X := ht A hAX x ((hA x).mpr (Or.inr rfl))
  obtain_dep ⟨c, R, hM, hR⟩ := smdl_membership_l I hZF ⟨e, hBX e heB⟩
  let η : Env (smdl_structure_l I (R := R) hM.2.1) d :=
    ⟨fun i => ⟨ρ.bound i, hBX _ (hpB i)⟩, fun _ => ⟨e, hBX e heB⟩⟩
  -- 编译、结构解码与反射复合，将背景的唯一性传入该层。
  have decode y : Ssk_mem_d I ω X e a e s y ↔ M.mem y X ∧ φ.denote ρ y := by
    rw [ssk_mem_decode_l I hZF.1 ⟨hM, hR⟩]
    apply and_congr_right
    intro hy
    exact (hc X c R hM hBX η (fun _ => rfl) ⟨y, hy⟩).trans
      (lr_model_l I hM hR ht φ.code.erase φ.code.closed hr (ρ.push y) (η.push ⟨y, hy⟩)
        (Fin.cases rfl (fun _ => rfl))).symm |>.trans (UnarySchema.denote_iff φ ρ y).symm
  exact_pack ⟨θ, z, p, ω, X, e, a, s, hω, hX, he, hBX e heB, hz, hp,
    (decode x).mpr ⟨hxX, (hx x).mpr rfl⟩, fun y hy => (hx y).mp ((decode y).mp hy).2⟩

/-- 固定标准解码公式；其参数依次是有限列码、公式码和层高度。 -/
noncomputable def od_decoder_s (𝒞 : OrderedPairConvention) : UnarySchema 3 := {
  code := closedₛ od_code_m (𝒞 := 𝒞) (.bound 3) (.bound 2) (.bound 1) .newest }

/-- 非标准内部码也给出标准原公式定义，仅使用三个模型内序数参数。 -/
theorem od_code_external_l (hZF : M.Models ZF) {θ z p x} (h : Od_code_d I θ z p x) :
    ∃ ρ : Env M 3, (∀ i, M.IsOrdinal (ρ.bound i)) ∧
      ∀ y, (od_decoder_s 𝒞).denote ρ y ↔ y = x := by
  let ρ : Env M 3 := ⟨Fin.cases p (Fin.cases z (fun _ => θ)), fun _ => x⟩
  have ho := od_code_types_l I hZF h
  refine ⟨ρ, Fin.cases ho.2.2 (Fin.cases ho.2.1 (fun _ => ho.1)), fun y => ?_⟩
  have hd : (od_decoder_s 𝒞).denote ρ y ↔ Od_code_d I θ z p y := by
    simp only [schema_read, od_decoder_s]
    exact od_code_sat_l I hZF.1 _ _ _ _ _
  exact hd.trans ⟨fun hy => od_code_unique_l I hZF hy h, fun he => he.symm ▸ h⟩

theorem od_in_iff_external_l (hZF : M.Models ZF) {x} : Od_in_d I x ↔ Od_ext_d x := by
  constructor
  · rintro ⟨θ, z, p, h⟩
    obtain_dep ⟨ρ, hρ, hd⟩ := od_code_external_l I hZF h
    exact ⟨3, od_decoder_s 𝒞, ρ, hρ, hd⟩
  · rintro ⟨d, φ, ρ, hρ, hx⟩
    exact od_source_l I hZF φ ρ hρ hx

/-- 有序对约定只改变表示，定义的 OD 类不变。 -/
theorem od_convention_l {𝒟 : OrderedPairConvention} (J : 𝒟.Interpretation M)
    (hZF : M.Models ZF) {x} : Od_in_d I x ↔ Od_in_d J x :=
  (od_in_iff_external_l I hZF).trans (od_in_iff_external_l J hZF).symm

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Source

section _merged_2_Code
/-! # 单序数 OD 定义码

把层高度、公式码和参数列码再次规范配对。合法代码的求值是单值的，其值域
恰为 OD；不合法代码不指定值。Minimum 与 Order 据此构造最小代表和良序，
Complexity 将该解码公式有界化，取得整个 OD 类的 Σ₂ 证书。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Od_eval_d / od_eval_m (q x) in M using I :=
  ⟪∃ θ z p t, oc_pair_sat_l(θ, z, t) ∧ oc_pair_sat_l(t, p, q) ∧ od_code_sat_l(θ, z, p, x)⟫

theorem od_eval_ordinal_l (hZF : M.Models ZF) {q x} (h : Od_eval_d I q x) : M.IsOrdinal q := by
  obtain_dep ⟨_, _, _, _, _, h, _⟩ := h
  exact (oc_pair_types_l I hZF h).2.2

theorem od_eval_unique_l (hZF : M.Models ZF) {q x y}
    (hx : Od_eval_d I q x) (hy : Od_eval_d I q y) : x = y := by
  obtain_dep ⟨θ, z, p, t, ht, hq, hx⟩ := hx
  obtain_dep ⟨β, w, r, u, hu, hq', hy⟩ := hy
  obtain ⟨rfl, rfl⟩ := oc_pair_injective_l I hZF hq hq'
  obtain ⟨rfl, rfl⟩ := oc_pair_injective_l I hZF ht hu
  exact od_code_unique_l I hZF hx hy

theorem od_eval_range_l (hZF : M.Models ZF) {x} : Od_in_d I x ↔ ∃ q, Od_eval_d I q x := by
  constructor
  · rintro ⟨θ, z, p, h⟩
    obtain_dep ⟨hθ, hz, hp⟩ := od_code_types_l I hZF h
    obtain_dep ⟨t, ht⟩ := oc_pair_exists_l I hZF hθ hz
    obtain_dep ⟨q, hq⟩ := oc_pair_exists_l I hZF (oc_pair_types_l I hZF ht).2.2 hp
    exact_pack ⟨q, θ, z, p, t, ht, hq, h⟩
  · exact fun ⟨_, θ, z, p, _, _, _, h⟩ => ⟨θ, z, p, h⟩

/-- 每个 OD 对象都由这一条固定原公式和一个序数参数唯一指定。 -/
noncomputable def od_eval_s (𝒞 : OrderedPairConvention) : UnarySchema 1 := {
  code := closedₛ od_eval_m (𝒞 := 𝒞) (.bound 1) .newest }

theorem od_eval_denote_l (hE : Extensional M) (ρ : Env M 1) (x : M.Domain) :
    (od_eval_s 𝒞).denote ρ x ↔ Od_eval_d I (ρ.bound 0) x := by
  simp only [schema_read, od_eval_s]
  exact od_eval_sat_l I hE (ρ.push x) (.bound 1) .newest

theorem od_one_parameter_l (hZF : M.Models ZF) {x} : Od_in_d I x ↔
    ∃ q, M.IsOrdinal q ∧ ∀ y, (od_eval_s 𝒞).denote (⟨fun _ => q, fun _ => q⟩ : Env M 1) y ↔ y = x := by
  have read q y : (od_eval_s 𝒞).denote (⟨fun _ => q, fun _ => q⟩ : Env M 1) y ↔ Od_eval_d I q y :=
    od_eval_denote_l I hZF.1 ⟨fun _ => q, fun _ => q⟩ y
  constructor
  · intro h
    obtain_dep ⟨q, hq⟩ := (od_eval_range_l I hZF).mp h
    refine ⟨q, od_eval_ordinal_l I hZF hq, fun y => ?_⟩
    exact (read q y).trans
      ⟨fun hy => od_eval_unique_l I hZF hy hq, fun he => he.symm ▸ hq⟩
  · rintro ⟨q, _, h⟩
    exact (od_eval_range_l I hZF).mpr ⟨q, (read q x).mp ((h x).mpr rfl)⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_2_Code

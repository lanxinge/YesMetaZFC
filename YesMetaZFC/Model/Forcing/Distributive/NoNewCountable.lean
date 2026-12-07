import YesMetaZFC.Model.Forcing.Functions.Surjection
import YesMetaZFC.Model.Forcing.Distributive.Basic
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.Model.Forcing.Extension.Choice
import YesMetaZFC.SetTheory.FunctionRetraction
import YesMetaZFC.SetTheory.Card.Cofinality.Comparison

section _merged_0_Function
/-! # 可数分配力迫同时判定整个内部函数图

先对每个内部自然数决定旧值，再用内部可数稠密交获得统一条件。
同一条件上的唯一性允许替换收集整个旧函数图；所得见证仍由原公式定义。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z : M.Domain}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Old_fn_d / old_fn_m (B R z b f D X p) in M using I :=
  ⟪∃ F, Formula.satisfies_isFunctionFromTo_iff(F, D, X) ∧ (∀ i x, entry_sat_l(i, x, F) →
    old_value_sat_l(B, R, z, b, f, p, i, x))⟫


variable (O : Cond_order_d M B R z) (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))
include O

/-- 在函数证书以下，决定全部内部 ω 坐标的实际旧函数图形成稠密集。 -/
theorem distributive_fn_dense_l {ω a b T w f X} (hD : Distributive_d (M := M) B R z ω)
    (h : Fn_name_d M B R z a T w f) (hb : M.mem b B) (ha : Below_d M B R z a b)
    (hT : Check_d M b ω T) (hw : Check_d M b X w) :
    Dense_d M B R z (Old_fn_d I B R z b f ω X) a := by
  intro p hp
  let ρ : Env M 6 := (((((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push z).push b).push f).push X
  let φ : BinarySchema 6 := {
    code := closedₛ .existsE (.conj (.mem .newest (.bound 3))
      (old_value_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 1) (.bound 2) .newest)) }
  have hφ i q : φ.denote ρ i q ↔ ∃ x, M.mem x X ∧ Old_value_d M B R z b f q i x := by
    simp only [schema_eval, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, old_value_sat_l hZF.1]
    rfl
  have hd i (hi : M.mem i ω) : Dense_d M B R z (φ.denote ρ i) p := by
    intro r hr
    obtain_dep ⟨q, hq, hx⟩ := old_value_dense_l O hZF h hb ha hT hw hi r (below_trans_l O ha.1 hr hp)
    exact ⟨q, hq, (hφ i q).mpr hx⟩
  have hl i (_ : M.mem i ω) : Lower_d M B R z (φ.denote ρ i) := by
    intro r q hr hq hi
    obtain_dep ⟨x, hx, hv⟩ := (hφ i r).mp hi
    exact (hφ i q).mpr ⟨x, hx, old_value_lower_l O hZF hb h.2.2.1 r q hr hq hv⟩
  obtain_dep ⟨q, hq, hdec⟩ := distributive_intersection_l hZF hD φ ρ hd hl hp.1 hp.2.1
  have hqa := below_trans_l O ha.1 hq hp
  have hqb := below_trans_l O hb hqa ha
  let ψ : BinarySchema 7 := {
    code := closedₛ .conj (.mem .newest (.bound 3))
      (old_value_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 2) (.bound 1) .newest) }
  have hψ i x : ψ.denote (ρ.push q) i x ↔ M.mem x X ∧ Old_value_d M B R z b f q i x := by
    simp only [schema_eval, ψ, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      old_value_sat_l hZF.1]
    rfl
  obtain_dep ⟨F, hF, hf⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I ψ (ρ.push q)
    (source := ω) (target := X) (by
      intro i hi
      obtain_dep ⟨x, hx⟩ := (hφ i q).mp (hdec i hi)
      exact ⟨x, (hψ i x).mpr hx⟩) (by
      intro i _ x y hx hy
      exact old_value_unique_l O hZF h ha.1 hb hqa hqb ((hψ i x).mp hx).2 ((hψ i y).mp hy).2)
    (fun i x _ hx => ((hψ i x).mp hx).1)
  exact ⟨q, hq, F, hF, fun i x hi => ((hψ i x).mp ((hf i x).mp hi).2).2⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_Function

section _merged_1_NoNewFunctions
/-! # ZF 中可数分配力迫不增加取值于旧集合的内部序列

原泛型遇到决定整个函数图的实际稠密集。统一条件产生的旧函数图与给定的
扩张函数逐点相等；无需外部枚举内部自然数，也无需更换泛型。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z : M.Domain} {U : M.Domain → Prop}
variable (O : Cond_order_d M B R z) (hZF : M.Models ZF) (hU : Generic_d M B R z U)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))
local_alias "E" => extension_l M hZF B R z U
local_alias "J" => kpair_interpretation_l E (extension_ext_l O hZF hU) (internal_pair_l O hZF hU)
include O hU

/-- 任意旧目标集上的新 ω 函数，都有实际旧函数图作为规范嵌入原像。 -/
theorem no_new_functions_l {ω b X} (hD : Distributive_d (M := M) B R z ω) (hb : U b)
    (e : M.Domain → (E).Domain) (hv : ∀ a s, Check_d M b a s → Qval_d M B R z U s (e a))
    (he : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y)
    {F : (E).Domain} (hF : (E).IsSetFunctionFromTo J F (e ω) (e X)) :
    ∃ G, M.IsSetFunctionFromTo I G ω X ∧ e G = F := by
  have hbB := (hU.proper b hb).1
  obtain_dep ⟨f, hfN, hf⟩ := value_name_l F
  obtain_dep ⟨T, hT, hTN, _⟩ := zf_check_l M hZF hbB ω
  obtain_dep ⟨w, hw, hwN, _⟩ := zf_check_l M hZF hbB X
  let ρ := fn_env_l T w f
  let η := fn_env_l (e ω) (e X) F
  have hρ : Env_val_d hZF ρ η := by
    intro t
    cases t with
    | free _ => exact hv X w hw
    | bound i => exact Fin.cases hf (Fin.cases (hv ω T hT) (fun _ => hv X w hw)) i
  have hsat : Formula.satisfies η fn_body_m :=
    (Formula.satisfies_isFunctionFromTo_iff J (extension_ext_l O hZF hU) η .newest (.bound 1) (.bound 2)).mpr hF
  obtain_dep ⟨p, hp, hforce⟩ := (forcing_truth_l O hZF hU fn_body_m fn_body_closed_l ρ η hρ).mpr hsat
  obtain_dep ⟨a, ha, hap, hab⟩ := hU.directed p b hp hb
  have ha' := hU.proper a ha
  have hfn : Fn_name_d M B R z a T w f := ⟨hTN, hwN, hfN,
    (forces_regular_l O hZF fn_body_m ρ (fn_env_names_l hTN hwN hfN)).1
      p a (hU.proper p hp).1 ⟨ha'.1, ha'.2, hap⟩ hforce⟩
  let δ : Env M 7 := ((((((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push z).push b).push f).push ω).push X
  let ψ : UnarySchema 7 := {
    code := closedₛ old_fn_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have hψ q : ψ.denote δ q ↔ Old_fn_d I B R z b f ω X q := readₛ old_fn_sat_l I hZF.1 (δ.push q) _ _ _ _ _ _ _ _
  obtain_dep ⟨q, hq, G, hG, hdec⟩ := generic_pick_l hZF hU ⟨7, ψ, δ, hψ⟩ ha
    (distributive_fn_dense_l O hZF hD hfn hbB ⟨ha'.1, ha'.2, hab⟩ hT hw)
  have hGF i x (hix : Entry_d M i x G) : Entry_d E (e i) (e x) F := by
    obtain_dep ⟨s, hs, t, ht, hst⟩ := hdec i x hix
    exact (rel_force_truth_l O hZF hU (hv i s hs) (hv x t ht) hf).mp ⟨q, hq, hst⟩
  have hGe : (E).IsSetRelation J (e G) := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := (he G t).mp ht
    obtain_dep ⟨i, x, hs⟩ := hG.1.1 s hs
    exact ⟨e i, e x, image_kpair_l e he hs⟩
  refine ⟨G, hG, Structure.IsSetRelation.eq_of_pairMember_iff (extension_ext_l O hZF hU) hGe hF.1.1 ?_⟩
  intro i x
  constructor
  · intro hix
    obtain_dep ⟨j, y, hjy, rfl, rfl⟩ := (image_entries_l e he hG.1.1 i x).mp hix
    exact hGF j y hjy
  · intro hix
    obtain ⟨j, hj, rfl⟩ := (he ω i).mp (hF.input_mem_of_pairMember hix)
    obtain_dep ⟨y, _, hjy⟩ := hG.2.2 j hj
    have hxy := hF.1.2 (e j) x (e y) hix (hGF j y hjy)
    exact (image_entries_l e he hG.1.1 (e j) x).mpr ⟨j, y, hjy, rfl, hxy.symm⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_NoNewFunctions

section _merged_2_NoNewCountable
/-! # ZF 中可数分配扩张不增加旧集合的可数子集

非空可数集的单射给出带默认值的枚举；反射该枚举，再取地模型中的实际值域。
自然数的最小原像给出旧值域的可数性，全程不使用纤维选择。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z : M.Domain} {U : M.Domain → Prop}
variable (O : Cond_order_d M B R z) (hZF : M.Models ZF) (hU : Generic_d M B R z U)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))
local_alias "E" => extension_l M hZF B R z U
local_alias "J" => kpair_interpretation_l E (extension_ext_l O hZF hU) (internal_pair_l O hZF hU)
include O hU

/-- 扩张内部可数的旧集合子集，恰好是一个地模型内部可数子集的像。 -/
theorem no_new_countable_l {ω b X} (hω : M.IsOmega ω) (hD : Distributive_d (M := M) B R z ω) (hb : U b)
    (e : M.Domain → (E).Domain) (hv : ∀ a s, Check_d M b a s → Qval_d M B R z U s (e a))
    (he : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y)
    {Y : (E).Domain} (hY : (E).MemberSubset Y (e X)) (hy : (E).CardinalLessOrEqual J Y (e ω)) :
    ∃ A, M.MemberSubset A X ∧ M.CardinalLessOrEqual I A ω ∧ e A = Y := by
  classical
  by_cases hn : ∃ y, y ∈ Y
  · obtain_dep ⟨y, hyY⟩ := hn
    obtain_dep ⟨g, hg⟩ := hy
    obtain_dep ⟨F, hF, hfg⟩ := ZF.injection_retract_l J (preserves_zf_l O hZF hU) hg (fun _ h => h) hyY
    have hFX : (E).IsSetFunctionFromTo J F (e ω) (e X) := ⟨hF.1, hF.2.1, fun i hi => by
      obtain_dep ⟨x, hx, hix⟩ := hF.2.2 i hi
      exact ⟨x, hY x hx, hix⟩⟩
    obtain_dep ⟨G, hG, hGF⟩ := no_new_functions_l O hZF hU hD hb e hv he hFX
    obtain_dep ⟨A, hA⟩ := ZF.exists_range_of_setFunction hZF I hG.1 hG.2.1
    have hGA : M.IsSetFunctionFromTo I G ω A := ⟨hG.1, hG.2.1, fun i hi => by
      obtain_dep ⟨x, _, hix⟩ := hG.2.2 i hi
      exact ⟨x, (hA x).mpr ⟨i, hix⟩, hix⟩⟩
    refine ⟨A, (fun x hx => ?_),
      (ZF.exists_rightInverseInjection_of_surjection_from_ordinal hZF I (hω.isOrdinal (ZF.modelsKP hZF)) hGA
        (fun x hx => ?_)).imp (fun _ h => h.1), ?_⟩
    · obtain_dep ⟨i, hix⟩ := (hA x).mp hx
      exact hG.output_mem_of_pairMember hix
    · obtain_dep ⟨i, hix⟩ := (hA x).mp hx
      exact ⟨i, hG.input_mem_of_pairMember hix, hix⟩
    · apply (extension_ext_l O hZF hU).eq_of_same_members
      intro x
      constructor
      · intro hx
        obtain ⟨a, ha, rfl⟩ := (he A x).mp hx
        obtain_dep ⟨i, hia⟩ := (hA a).mp ha
        have hiF : Entry_d E (e i) (e a) F := hGF ▸
          (image_entries_l e he hG.1.1 (e i) (e a)).mpr ⟨i, a, hia, rfl, rfl⟩
        exact hF.output_mem_of_pairMember hiF
      · intro hx
        obtain_dep ⟨i, _, hxi⟩ := hg.1.2.2 x hx
        have hiF := hfg x i hxi
        rw [← hGF] at hiF
        obtain_dep ⟨j, a, hja, _, hax⟩ := (image_entries_l e he hG.1.1 i x).mp hiF
        exact (he A x).mpr ⟨a, (hA a).mpr ⟨j, hja⟩, hax⟩
  · obtain_dep ⟨A, hA, _⟩ := hω.1.1
    refine ⟨A, (fun x hx => (hA x hx).elim),
      ZF.exists_inclusionInjection hZF I (fun x hx => (hA x hx).elim), ?_⟩
    apply (extension_ext_l O hZF hU).eq_of_same_members
    intro x
    exact ⟨fun hx => (he A x).mp hx |>.elim fun a ha => (hA a ha.1).elim,
      fun hx => (hn ⟨x, hx⟩).elim⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_2_NoNewCountable

import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalMeasure
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinExtender
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasurePush
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 任意可测见证的正规化

先在全部 κ 值函数上取模原测度的最小非恒值函数，再沿该函数推前。
良基性只用原测度的可数完备性和内部 DC；不借用武丁嵌入产生另一测度。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}}

set_predicate_rule nm_entry := rd_entry0_sat_l

/-- 模测度等于一个实际常值。 -/
set_predicate Nm_const_d / nm_const_m (κ U f) in M :=
  ⟪∃ β ∈ κ, ∃ A ∈ U, ∀ x ∈ A, nm_entry(x, β, f)⟫

/-- 严格比较只使用同一个原测度中的一个实际大集。 -/
set_predicate Nm_less_d / nm_less_m (κ U f g) in M :=
  ⟪∃ A ∈ U, ∀ i ∈ A, ∃ x ∈ κ, ∃ y ∈ κ, nm_entry(i, x, f) ∧ nm_entry(i, y, g) ∧ x ∈ y⟫

/-- 完整函数空间中的最小非恒值代表；这里实际使用 DC 将可数完备性提升为内部良基性。 -/
theorem nm_min_l (hZF : M.Models ZF) {ω κ U : M.Domain} (hω : M.IsOmega ω)
    (hDC : Dc_d (kp_pair_l (ZF.modelsKP hZF)) ω)
    (hU : FilterZF.IsFilter_d (ℳ := M) κ U) (hn : Ed_nonprincipal_d U)
    (hc : FilterZF.Cc_d ω κ U) :
    ∃ f, Fn0_d κ κ f ∧ ¬ Nm_const_d κ U f ∧
      ∀ g, Fn0_d κ κ g → Nm_less_d κ U g f → Nm_const_d κ U g := by
  classical
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨G, hG⟩ := ZF.exists_functionSpace hZF I κ κ
  have space g : M.mem g G ↔ Fn0_d κ κ g := (hG g).trans
    ⟨fn0_of_function_l (ZF.modelsKP hZF), fn0_function_l (ZF.modelsKP hZF)⟩
  obtain_dep ⟨id, hid, value⟩ := fn0_identity_l (ZF.modelsKP hZF) κ
  have nonconst : ¬ Nm_const_d κ U id := by
    rintro ⟨β, hβ, A, hAU, hA⟩
    obtain_dep ⟨s, hs⟩ := KP.exists_singleton (ZF.modelsKP hZF) β
    exact hn β s hs (hU.2.2.1 A s hAU
      (fun x hx => (hs x).mpr ((value x β).mp (hA x hx)).2)
      (fun x hx => (hs x).mp hx ▸ hβ))
  obtain_dep ⟨R, hw, hR⟩ := wf_membership_l hZF κ
  -- 在完整 κ^κ 上构造实际关系商，再沿商映射拉回良基性。
  obtain_dep ⟨c, q, C, S, model⟩ := rp_model_exists_l I hZF hU.base_l
    (fun g hg => (space g).mp hg) ⟨id, (space id).mpr hid⟩ R
  have quotient := rp_wf_l hZF hω hDC hU hc (fun _ hx => hx) hw model
  let φ : BinarySchema 2 := { code := closedₛ nm_less_m (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨P, _, hP⟩ := ZF.exists_setRelationOn_of_denote hZF I φ
    ⟨Fin.cases U (fun _ => κ), fun _ => κ⟩ G
  have relation f g : Rd_entry_d f g P ↔ M.mem f G ∧ M.mem g G ∧ Nm_less_d κ U f g :=
    (hP f g).trans (and_congr_right fun _ => and_congr_right fun _ => readₛ nm_less_sat_l hZF.1 ..)
  have wellFounded : Wf_rel_d G P := wf_of_map_l hZF quotient
    (fn0_of_function_l (ZF.modelsKP hZF) model.map.projection) (by
      intro f g B D hfg hf hg
      apply (model.relation f g B D hf hg).mpr
      obtain_dep ⟨A, hAU, ha⟩ := ((relation f g).mp hfg).2.2
      refine ⟨A, hAU, fun i hi => ?_⟩
      obtain_dep ⟨x, hx, y, hy, hix, hiy, hxy⟩ := ha i hi
      exact_pack ⟨x, hx, y, hy, hix, hiy, (hR x y).mpr ⟨hx, hy, hxy⟩⟩)
  let ψ : UnarySchema 2 := { code := closedₛ .neg (nm_const_m (.bound 2) (.bound 1) .newest) }
  obtain_dep ⟨B, hB⟩ := ZF.separation_exists_d hZF ψ
    ⟨Fin.cases U (fun _ => κ), fun _ => κ⟩ G
  have candidate g : M.mem g B ↔ M.mem g G ∧ ¬ Nm_const_d κ U g := by
    simpa only [schema_read, ψ, Formula.satisfies_neg_iff, nm_const_sat_l hZF.1] using! hB g
  -- 非恒值函数形成内部集合，且恒等图属于它；因此可合法使用内部最小元性质。
  obtain_dep ⟨f, hf, minimal⟩ := wellFounded B (fun g hg => ((candidate g).mp hg).1)
    ⟨id, (candidate id).mpr ⟨(space id).mpr hid, nonconst⟩⟩
  obtain_dep ⟨hfG, hf⟩ := (candidate f).mp hf
  refine ⟨f, (space f).mp hfG, hf, fun g hg hgf => ?_⟩
  apply Classical.byContradiction
  intro hgc
  exact minimal g ((candidate g).mpr ⟨(space g).mpr hg, hgc⟩)
    ((relation g f).mpr ⟨(space g).mpr hg, hfG, hgf⟩)

/-- 最小非恒值代表的推前正规；回归复合严格下降，故只能模原测度恒值。 -/
theorem nm_min_normal_l (hZF : M.Models ZF) {κ U f V : M.Domain}
    (hU : FilterZF.IsFilter_d (ℳ := M) κ U) (hf : Fn0_d κ κ f)
    (minimal : ∀ g, Fn0_d κ κ g → Nm_less_d κ U g f → Nm_const_d κ U g)
    (push : Ed_push_d κ κ U f V) : Nm_normal_d κ V := by
  intro A r hAV hr regressive
  obtain_dep ⟨hAκ, P, hPU, hP⟩ := (push A).mp hAV
  obtain_dep ⟨g, hg⟩ := cp0_exists_l (ZF.modelsKP hZF) hf hr
  have lower : Nm_less_d κ U g f := by
    refine ⟨P, hPU, fun i hi => ?_⟩
    obtain_dep ⟨hiκ, x, hxA, hix⟩ := (hP i).mp hi
    obtain_dep ⟨y, hyκ, hxy⟩ := hr.2.1 x (hAκ x hxA)
    exact_pack ⟨y, hyκ, x, hAκ x hxA, (hg.value_l hf hr hix).mpr hxy, hix,
      regressive x y hxA hxy⟩
  obtain_dep ⟨β, hβ, B, hBU, constant⟩ := minimal g hg.1 lower
  let φ : UnarySchema 2 := { code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2) }
  obtain_dep ⟨C, hC⟩ := ZF.separation_exists_d hZF φ
    ⟨Fin.cases β (fun _ => r), fun _ => κ⟩ A
  have fiber x : M.mem x C ↔ M.mem x A ∧ Rd_entry_d x β r :=
    (hC x).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l hZF.1 ..)
  obtain_dep ⟨D, hD⟩ := ed_pull_l hZF κ f C
  obtain_dep ⟨E, hEU, hEB, hEP⟩ := hU.2.2.2 B P hBU hPU
  refine ⟨β, C, hβ, (push.member_l hZF.1 (fun x hx => hAκ x ((fiber x).mp hx).1) hD).mpr
    (hU.2.2.1 E D hEU ?_ (fun x hx => ((hD x).mp hx).1)), fiber⟩
  intro i hi
  obtain_dep ⟨hiκ, x, hxA, hix⟩ := (hP i).mp (hEP i hi)
  exact (hD i).mpr ⟨hiκ, x, (fiber x).mpr
    ⟨hxA, (hg.value_l hf hr hix).mp (constant i (hEB i hi))⟩, hix⟩

/-- 非恒值恰好排除推前的所有单点集；不额外假设原测度正规。 -/
theorem nm_push_nonprincipal_l {κ U f V : M.Domain}
    (hV : FilterZF.Maximal_d (ℳ := M) κ V) (push : Ed_push_d κ κ U f V)
    (nonconst : ¬ Nm_const_d κ U f) : Ed_nonprincipal_d V := by
  intro β s hs hSV
  obtain_dep ⟨x, hx⟩ := hV.2.1 s hSV
  have hβκ : M.mem β κ := (hs x).mp hx ▸ hV.1.1 s hSV x hx
  obtain_dep ⟨_, B, hBU, hB⟩ := (push s).mp hSV
  apply nonconst
  refine ⟨β, hβκ, B, hBU, fun i hi => ?_⟩
  obtain_dep ⟨_, y, hy, hiy⟩ := (hB i).mp hi
  exact (hs y).mp hy ▸ hiy

/-- 保留原测度、最小代表和完整推前方程的正规化定理。 -/
theorem nm_normalize_l (hZF : M.Models ZF) {ω κ U : M.Domain} (hω : M.IsOmega ω)
    (hDC : Dc_d (kp_pair_l (ZF.modelsKP hZF)) ω) (hωκ : M.mem ω κ)
    (hU : FilterZF.Maximal_d (ℳ := M) κ U) (hn : Ed_nonprincipal_d U)
    (hc : Ed_complete_d κ κ U) :
    ∃ f V, Fn0_d κ κ f ∧ ¬ Nm_const_d κ U f ∧
      (∀ g, Fn0_d κ κ g → Nm_less_d κ U g f → Nm_const_d κ U g) ∧
      Ed_push_d κ κ U f V ∧ FilterZF.Maximal_d (ℳ := M) κ V ∧
      Ed_nonprincipal_d V ∧ Ed_complete_d κ κ V ∧ Nm_normal_d κ V := by
  obtain_dep ⟨f, hf, nonconst, minimal⟩ := nm_min_l hZF hω hDC hU.1 hn
    (ed_countable_l hωκ hU.2.1 hc)
  obtain_dep ⟨V, push, hV⟩ := ed_push_measure_l hZF hU hf
  exact_pack ⟨f, V, hf, nonconst, minimal, push, hV,
    nm_push_nonprincipal_l hV push nonconst, ed_push_complete_l hZF hU.1 hf push hc,
    nm_min_normal_l hZF hU.1 hf minimal push⟩

/-- 原有可测定义在 ZF＋DC 中给出同一 κ 上的实际正规测度，并公开正规化见证。 -/
theorem measurable_normalize_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (hM : M.Models ZFDC) {κ : M.Domain} (hm : Measurable_d I κ) :
    ∃ ω U f V, M.IsOmega ω ∧ M.mem ω κ ∧ FilterZF.Maximal_d (ℳ := M) κ U ∧
      Ed_nonprincipal_d U ∧ Ed_complete_d κ κ U ∧ Fn0_d κ κ f ∧ ¬ Nm_const_d κ U f ∧
      (∀ g, Fn0_d κ κ g → Nm_less_d κ U g f → Nm_const_d κ U g) ∧
      Ed_push_d κ κ U f V ∧ FilterZF.Maximal_d (ℳ := M) κ V ∧
      Ed_nonprincipal_d V ∧ Ed_complete_d κ κ V ∧ Nm_normal_d κ V := by
  obtain_dep ⟨_, ω, U, hω, hωκ, hU, hn, hc⟩ := hm
  obtain_dep ⟨f, V, proof⟩ := nm_normalize_l (ZFDC.models_zf_l hM) hω (ZFDC.dc_l hM hω) hωκ hU hn hc
  exact_pack ⟨ω, U, f, V, hω, hωκ, hU, hn, hc, proof⟩

/-- 上方可测基数的直接消费接口；超滤、非主、完备、正规均属于同一个 U。 -/
theorem measurable_normal_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (hM : M.Models ZFDC) {κ : M.Domain} (hm : Measurable_d I κ) :
    ∃ U, FilterZF.Maximal_d (ℳ := M) κ U ∧ Ed_nonprincipal_d U ∧
      Ed_complete_d κ κ U ∧ Nm_normal_d κ U := by
  obtain_dep ⟨ω, U, f, V, _, _, _, _, _, _, _, _, _, hV⟩ := measurable_normalize_l I hM hm
  exact ⟨V, hV⟩

end YesMetaZFC.SetTheory.LargeCardinal

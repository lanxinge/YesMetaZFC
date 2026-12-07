import YesMetaZFC.Model.Forcing.Applications.Cohen.Flip
import YesMetaZFC.Model.Forcing.Homogeneous.HOD

section _merged_0_Homogeneous
/-! # 任意添加量 Cohen 力迫的弱齐性

在两个有限条件取值不同的公共坐标上翻转第一个条件。差异坐标由原公式分离，
翻转后两条件一致，已有有限并图给出共同加强。全证明只用 ZF。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

theorem fn_whom_l {ω X Y o l B R} (hω : M.IsOmega ω) (hY : Pair_d M Y o l)
    (hB : ∀ p, M.mem p B ↔ Fn_d I ω X Y p)
    (hR : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p) : Whom_d M B R B := by
  intro p q hp _ hq _
  have hpf := (hB p).mp hp
  have hqf := (hB q).mp hq
  let ρ : Env M 2 := (⟨fun _ => p, fun _ => p⟩ : Env M 1).push q
  let φ : UnarySchema 2 := {
    code := closedₛ .existsE (.existsE (.conj (entry_m (.bound 2) (.bound 1) (.bound 4))
      (.conj (entry_m (.bound 2) .newest (.bound 3)) (.neg (Formula.extensionalEq (.bound 1) .newest))))) }
  obtain_dep ⟨S, hS⟩ := ZF.separation_exists_d hZF φ ρ X
  have hs a : M.mem a S ↔ M.mem a X ∧ ∃ b c, Entry_d M a b p ∧ Entry_d M a c q ∧ b ≠ c := by
    simpa only [schema_read, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
      entry_sat_l M hZF.1, Formula.satisfies_extensionalEq_iff_eq hZF.1] using! hS a
  obtain_dep ⟨F, hF, hf⟩ := fn_flip_l hZF hY hB hR S
  obtain_dep ⟨s, hsf, hsn⟩ := cflip_exists_l hZF hY hpf S
  have hps := (hf p s).mpr ⟨hp, hsf⟩
  have agree : Agree_d I s q := by
    intro a b c hab hac
    obtain_dep ⟨d, had, hdb⟩ := (cflip_entry_l hZF.1 (KP.exists_pair (ZF.modelsKP hZF)) hsf a b).mp hab
    have haX := (hpf.1.2 a d had).1
    have hcY := (hqf.1.2 a c hac).2
    have neq (haS : M.mem a S) : d ≠ c := by
      obtain_dep ⟨_, v, w, hav, haw, hvw⟩ := (hs a).mp haS
      have hdv := hpf.1.1.2 a d v had hav
      have hcw := hqf.1.1.2 a c w hac haw
      exact fun h => hvw (hdv.symm.trans (h.trans hcw))
    rcases hdb with ⟨haS, ⟨hd, hb⟩ | ⟨hd, hb⟩⟩ | ⟨haS, hb⟩
    · rcases (hY c).mp hcY with hc | hc
      · exact False.elim (neq haS (hd.trans hc.symm))
      · exact hb.trans hc.symm
    · rcases (hY c).mp hcY with hc | hc
      · exact hb.trans hc.symm
      · exact False.elim (neq haS (hd.trans hc.symm))
    · classical
      have hdc : d = c := Classical.byContradiction (fun hn => haS ((hs a).mpr ⟨haX, d, c, had, hac, hn⟩))
      exact hb.trans hdc
  obtain_dep ⟨r, hr, hrs, hrq⟩ := ZF.fn_union_l I hZF hω hsn hqf agree
  have hrB := (hB r).mpr hr
  exact_pack ⟨F, s, hF, hps, r,
    ⟨hrB, fun he => KP.mem_irrefl_d (ZF.modelsKP hZF) B (he ▸ hrB),
      (hR r s).mpr ⟨hrB, (hB s).mpr hsn, hrs⟩⟩, (hR r q).mpr ⟨hrB, hq, hrq⟩⟩

theorem cohen_whom_l {κ B R} (h : Cohen_spec_d I κ B R) : Whom_d M B R B := by
  obtain_dep ⟨_, _, _, _, _, hω, _, _, hY, _, hB, _, hR⟩ := h
  exact fn_whom_l hZF hω hY hB hR

/-- Cohen 呈现直接给出内部条件序；载体自身充当不在载体中的零标记。 -/
theorem cohen_cond_order_l {κ B R} (h : Cohen_spec_d I κ B R) : Cond_order_d M B R B := by
  have hp := (cohen_spec_top_l I hZF h).1
  refine ⟨hp.1, hp.2, fun p _ hpb => ?_⟩
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, hR⟩ := h
  exact False.elim (KP.mem_irrefl_d (ZF.modelsKP hZF) B ((hR p B).mp hpb).2.1)

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_Homogeneous

section _merged_1_OrdinalSubsets
/-! # Cohen 扩张的 OD 序数子集比较

参数化 Cohen 呈现由添加量唯一决定。添加量为序数时，条件集与完整序图均为 OD；
结合已构造的弱齐性实例，一次取得不增加序数及 OD 序数子集恢复的实际地嵌入。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : SetTheory.Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

theorem cohen_presentation_od_l {κ B R} (hκ : M.IsOrdinal κ) (h : Cohen_spec_d I κ B R) :
    Od_d B ∧ Od_d R := by
  let ρ : Env M 1 := ⟨fun _ => κ, fun _ => κ⟩
  let φ : UnarySchema 1 := { code := closedₛ .existsE (cohen_m (.bound 2) (.bound 1) .newest) }
  let ψ : UnarySchema 1 := { code := closedₛ .existsE (cohen_m (.bound 2) .newest (.bound 1)) }
  have hφ X : φ.denote ρ X ↔ X = B := by
    simp only [φ, schema_eval, Formula.satisfies_exists_iff, cohen_sat_l I hZF.1]
    exact ⟨fun ⟨T, ht⟩ => (cohen_spec_unique_l I hZF.1 ht h).1, fun he => he.symm ▸ ⟨R, h⟩⟩
  have hψ T : ψ.denote ρ T ↔ T = R := by
    simp only [ψ, schema_eval, Formula.satisfies_exists_iff, cohen_sat_l I hZF.1]
    exact ⟨fun ⟨X, hx⟩ => (cohen_spec_unique_l I hZF.1 hx h).2, fun he => he.symm ▸ ⟨B, h⟩⟩
  exact ⟨od_of_unique_l hZF φ ρ (fun _ => hκ) hφ, od_of_unique_l hZF ψ ρ (fun _ => hκ) hψ⟩

/-- 从实际 Cohen 呈现与泛型出发，不另要求自同构、OD 证书或地嵌入。 -/
theorem cohen_od_recovery_l {κ B R} {U : M.Domain → Prop}
    (hκ : M.IsOrdinal κ) (h : Cohen_spec_d I κ B R) (hU : Generic_d M B R B U) :
    ∃ e : M.Domain → (extension_l M hZF B R B U).Domain, Function.Injective e ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧
      (∀ x, (extension_l M hZF B R B U).IsOrdinal x ↔ ∃ α, M.IsOrdinal α ∧ e α = x) ∧
      ∀ X : (extension_l M hZF B R B U).Domain, Od_d X →
        (∀ x, x ∈ X → (extension_l M hZF B R B U).IsOrdinal x) →
        ∃ Y, Od_d Y ∧ e Y = X := by
  let O := cohen_cond_order_l hZF h
  obtain_dep ⟨b, hb⟩ := hU.inhabited
  obtain_dep ⟨e, hv, he, hi, ho⟩ := check_map_ordinals_l O hZF hU hb
  obtain_dep ⟨hB, hR⟩ := cohen_presentation_od_l hZF hκ h
  exact ⟨e, hi, he, ho, fun _ hX hOrd =>
    whom_od_ordinal_subset_l O hZF hU hb e hv he hi (cohen_whom_l hZF h) hB hR hB hX hOrd⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_OrdinalSubsets

section _merged_2_HOD
/-! # Cohen 扩张的 HOD 比较实例

输入实际 Cohen 呈现、序数添加量与泛型。呈现的 OD 性、弱齐性、地嵌入及坍塌
全部由已实现构造提供；不另要求模型外部良基或背景选择公理。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.InnerModel
universe u
variable {M : SetTheory.Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theorem cohen_hod_comparison_l {κ B R} {U : M.Domain → Prop}
    (hκ : M.IsOrdinal κ) (h : Cohen_spec_d I κ B R) (hU : Generic_d M B R B U) :
    ∃ e : M.Domain → (extension_l M hZF B R B U).Domain, Function.Injective e ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧
      (∀ x, (extension_l M hZF B R B U).IsOrdinal x ↔ ∃ α, M.IsOrdinal α ∧ e α = x) ∧
      ∀ x : (extension_l M hZF B R B U).Domain, Hod_d x → ∃ y, Hod_d y ∧ e y = x := by
  obtain_dep ⟨hB, hR⟩ := cohen_presentation_od_l hZF hκ h
  exact whom_hod_comparison_l (cohen_cond_order_l hZF h) hZF hU (cohen_whom_l hZF h) hB hR hB

end YesMetaZFC.Model.Forcing.Internal
end _merged_2_HOD

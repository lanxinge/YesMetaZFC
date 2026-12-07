import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinCountableRecovery
import YesMetaZFC.Model.SetTheory.Embedding.OrdinalIndexImage

/-! # 同一强目标的低秩固定与小集合像

源与目标的两份实际低秩历史给出临界点以下的逐点固定。小集合的单射图
沿同一初等图运输，固定索引上的逐点回读穷尽整个像。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
variable {ω δ κ L X R A V N S B i κ' : M.Domain}
  (strong : Wd_closed_strength_d hZF ω κ L X R A V N S B i κ')
  (hω : M.IsOmega ω) (rank : V_d (kp_pair_l (ZF.modelsKP hZF)) δ X) (limit : M.IsLimitOrdinal δ)
include strong hω rank limit

/-- 同一临界点上的真实测度；后续秩界直接消费其正则性。 -/
theorem Wd_closed_strength_d.measurable_l (hκL : M.mem κ L) : Measurable_d I κ := by
  have ht := v_transitive_l I rank
  have hk := strong.above κ hκL
  obtain_dep ⟨P,power⟩ := ZF.exists_powerSet hZF κ
  obtain_dep ⟨U,measure,maximal,nonprincipal⟩ := ed_critical_measure_l I hZF hω strong.embedding ht
    strong.transitive strong.critical hk power (v_power_mem_l I rank limit strong.critical.source power)
  have complete := ed_complete_l I hZF hω strong.embedding strong.transitive rank limit
    strong.critical strong.critical.image hk measure
  exact_pack ⟨ed_cardinal_l I hZF strong.critical.ordinal maximal nonprincipal complete,
    ω,U,hω,ed_critical_omega_l I hZF hω strong.embedding ht strong.transitive strong.critical,
    maximal,nonprincipal,complete⟩

theorem Wd_closed_strength_d.low_fixed_l (rankV : V_d I L V) (limitL : M.IsLimitOrdinal L)
    (hκL : M.mem κ L) {W : M.Domain} (rankW : V_d I κ W) :
    ∀ x, M.mem x W → Rd_entry_d x x i := by
  obtain_dep ⟨c,d,mx,mn,map,_,_⟩ := strong.models
  have hκδ := ZF.v_ordinal_height_l hZF rank strong.critical.ordinal strong.critical.source
  have hWX := ZF.v_mem_l I hZF rankW rank hκδ
  have hWN := strong.cover W (ZF.v_mem_l I hZF rankW rankV hκL)
  obtain_dep ⟨P,F,hPX,hFX,histX,_⟩ := vr_source_l hZF rank limit hκδ rankW
  obtain_dep ⟨Q,G,hQV,hGV,histN,_⟩ := vr_source_l hZF rankV limitL hκL rankW
  exact map.rank_fixed_l hZF hω (v_transitive_l I rank) strong.transitive mx mn strong.critical.image
    strong.critical.fixed hWX ⟨P,F,hPX,hFX,fun t _ => histX t⟩ hWN
    ⟨Q,G,strong.cover Q hQV,strong.cover G hGV,fun t _ => histN t⟩

/-- 小于临界点的索引逐点固定，像单射实际属于同一目标。 -/
theorem Wd_closed_strength_d.small_image_l {A B μ : M.Domain} (hμ : M.mem μ κ)
    (hA : M.mem A X) (small : M.CardinalLessOrEqual I A μ) (image : Rd_entry_d A B i) :
    ∃ g, M.mem g N ∧ M.IsSetInjectionFromTo I g B μ ∧
      ∀ y, M.mem y B ↔ ∃ x, M.mem x A ∧ Rd_entry_d x y i := by
  obtain_dep ⟨_,_,mx,mn,map,_,_⟩ := strong.models
  have tx := v_transitive_l I rank
  obtain_dep ⟨f,fi⟩ := small
  have hμX := tx κ strong.critical.source μ hμ
  obtain_dep ⟨Q,hQ,aQ,mQ⟩ := v_joint_bound_l I rank hA hμX
  have hf : M.mem f X := v_relation_mem_l I rank limit hQ (fun p hp => by
    obtain_dep ⟨x,n,pair⟩ := fi.1.1.1 p hp
    have edge : Rd_entry_d x n f := ⟨p,pair,hp⟩
    exact ⟨x,aQ x (fi.1.input_mem_of_pairMember edge),n,mQ n (fi.1.output_mem_of_pairMember edge),pair⟩)
  obtain_dep ⟨g,hg,_,gi,read⟩ := map.index_image_l hZF hω tx strong.transitive mx mn image (strong.critical.fixed μ hμ)
    (fun n hn => strong.critical.fixed n (strong.critical.ordinal.transitive μ hμ n hn)) hf
    (strong.critical.ordinal.mem hμ) fi
  exact ⟨g,hg,gi,read⟩

theorem Wd_closed_strength_d.countable_image_l {A B : M.Domain} (hA : M.mem A X)
    (small : M.CardinalLessOrEqual I A ω) (image : Rd_entry_d A B i) :
    M.CardinalLessOrEqual I B ω ∧ ∀ y, M.mem y B ↔ ∃ x, M.mem x A ∧ Rd_entry_d x y i := by
  have hωκ := ed_critical_omega_l I hZF hω strong.embedding (v_transitive_l I rank) strong.transitive strong.critical
  obtain_dep ⟨g,_,gi,read⟩ := strong.small_image_l hZF hω rank limit hωκ hA small image
  exact ⟨⟨g,gi⟩,read⟩

/-- 小集合的像在目标临界层中的迹，恰为原集合在原临界层中的迹。 -/
theorem Wd_closed_strength_d.small_low_trace_l (rankV : V_d I L V) (limitL : M.IsLimitOrdinal L)
    (hκL : M.mem κ L) {K K' A B μ : M.Domain} (rankK : V_d I κ K)
    (imageK : Rd_entry_d K K' i) (hμ : M.mem μ κ) (hA : M.mem A X) (small : M.CardinalLessOrEqual I A μ)
    (image : Rd_entry_d A B i) :
    ∃ g, M.mem g N ∧ M.IsSetInjectionFromTo I g B μ ∧
      (∀ y, M.mem y B ↔ ∃ x, M.mem x A ∧ Rd_entry_d x y i) ∧
      ∀ y, M.mem y B ∧ M.mem y K' ↔ M.mem y A ∧ M.mem y K := by
  obtain_dep ⟨_,_,mx,mn,map,_,_⟩ := strong.models
  obtain_dep ⟨g,hg,gi,read⟩ := strong.small_image_l hZF hω rank limit hμ hA small image
  have fixed := strong.low_fixed_l hZF hω rank limit rankV limitL hκL rankK
  refine ⟨g,hg,gi,read,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨hy,hk⟩
    obtain_dep ⟨x,hx,xy⟩ := (read y).mp hy
    have hK := (map.member_l I hZF hω mx mn xy imageK).mpr hk
    have eq := map.1.1.1.2 x y x xy (fixed x hK)
    exact eq.symm ▸ ⟨hx,hK⟩
  · rintro ⟨hy,hk⟩
    exact ⟨(read y).mpr ⟨y,hy,fixed y hk⟩,(map.member_l I hZF hω mx mn (fixed y hk) imageK).mp hk⟩

theorem Wd_closed_strength_d.low_trace_l (rankV : V_d I L V) (limitL : M.IsLimitOrdinal L)
    (hκL : M.mem κ L) {K K' Z T : M.Domain} (rankK : V_d I κ K)
    (imageK : Rd_entry_d K K' i) (hZ : M.mem Z X) (count : M.CardinalLessOrEqual I Z ω)
    (imageZ : Rd_entry_d Z T i) : M.CardinalLessOrEqual I T ω ∧
      ∀ y, M.mem y T ∧ M.mem y K' ↔ M.mem y Z ∧ M.mem y K := by
  have hωκ := ed_critical_omega_l I hZF hω strong.embedding (v_transitive_l I rank) strong.transitive strong.critical
  obtain_dep ⟨g,_,gi,_,read⟩ := strong.small_low_trace_l hZF hω rank limit rankV limitL hκL rankK imageK hωκ hZ count imageZ
  exact ⟨⟨g,gi⟩,read⟩

/-- 可数像的旧低秩迹有实际保护层 Vβ；正则性来自同一嵌入的测度。 -/
theorem Wd_closed_strength_d.bounded_low_trace_l (rankV : V_d I L V) (limitL : M.IsLimitOrdinal L)
    (hκL : M.mem κ L) {K K' Z T : M.Domain} (rankK : V_d I κ K)
    (imageK : Rd_entry_d K K' i) (hZ : M.mem Z X) (count : M.CardinalLessOrEqual I Z ω)
    (imageZ : Rd_entry_d Z T i) : ∃ β P, M.mem β κ ∧ V_d I β P ∧
      M.CardinalLessOrEqual I T ω ∧
      (∀ y, M.mem y T ∧ M.mem y K' ↔ M.mem y Z ∧ M.mem y K) ∧
      (∀ y, M.mem y Z → M.mem y K → M.mem y P) := by
  obtain_dep ⟨small,trace⟩ := strong.low_trace_l hZF hω rank limit rankV limitL hκL rankK imageK hZ count imageZ
  obtain_dep ⟨C,cap⟩ := KP.intersection_exists_d (ZF.modelsKP hZF) Z K
  obtain_dep ⟨f,fi⟩ := ZF.exists_inclusionInjection hZF I (fun y hy => ((cap y).mp hy).1)
  obtain_dep ⟨g,gi⟩ := count
  have countC := ZF.exists_compositionInjection hZF I fi gi
  obtain_dep ⟨j,ji⟩ := ZF.exists_identityBijection hZF I C
  have fn := ji.1.1.mono_target_l I (fun y hy => ((cap y).mp hy).2)
  have hωκ := ed_critical_omega_l I hZF hω strong.embedding (v_transitive_l I rank) strong.transitive strong.critical
  obtain_dep ⟨β,P,hβ,hP,jp⟩ := ZF.v_small_range_l hZF
    ((strong.measurable_l hZF hω rank limit hκL).regular_l I hZF) hωκ countC rankK fn
  refine_pack ⟨β,P,hβ,hP,small,trace,fun y hyZ hyK => ?_⟩
  have hyC := (cap y).mpr ⟨hyZ,hyK⟩
  obtain_dep ⟨z,_,zy⟩ := ji.2 y hyC
  exact jp.output_mem_of_pairMember zy

end YesMetaZFC.SetTheory.LargeCardinal

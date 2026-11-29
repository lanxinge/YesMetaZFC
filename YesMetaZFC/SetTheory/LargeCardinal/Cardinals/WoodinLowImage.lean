import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinCountableRecovery

/-! # 同一强目标的低秩固定与可数集合像

源与目标的两份实际低秩历史给出临界点以下的逐点固定。可数集合的计数图
先留在源内，再沿同一初等图运输；固定 ω 使其像没有额外成员。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP hZF)
variable {ω δ κ L X R A V N S B i κ' : M.Domain}
  (strong : Wd_closed_strength_d hZF ω κ L X R A V N S B i κ')
  (hω : M.IsOmega ω) (rank : V_d (kp_pair_l (ZF.modelsKP hZF)) δ X) (limit : M.IsLimitOrdinal δ)
include strong hω rank limit

/-- 同一临界点上的真实测度；后续秩界直接消费其正则性。 -/
theorem Wd_closed_strength_d.measurable_l (hκL : M.mem κ L) : Measurable_d I κ := by
  have ht := v_transitive_l I rank
  have hk := strong.above κ hκL
  obtain ⟨P,power⟩ := ZF.exists_powerSet hZF κ
  obtain ⟨U,measure,maximal,nonprincipal⟩ := ed_critical_measure_l I hZF hω strong.embedding ht
    strong.transitive strong.critical hk power (v_power_mem_l I rank limit strong.critical.source power)
  have complete := ed_complete_l I hZF hω strong.embedding strong.transitive rank limit
    strong.critical strong.critical.image hk measure
  exact ⟨ed_cardinal_l I hZF strong.critical.ordinal maximal nonprincipal complete,
    ω,U,hω,ed_critical_omega_l I hZF hω strong.embedding ht strong.transitive strong.critical,
    maximal,nonprincipal,complete⟩

theorem Wd_closed_strength_d.low_fixed_l (rankV : V_d I L V) (limitL : M.IsLimitOrdinal L)
    (hκL : M.mem κ L) {W : M.Domain} (rankW : V_d I κ W) :
    ∀ x, M.mem x W → Rd_entry_d x x i := by
  obtain ⟨c,d,mx,mn,map,_,_⟩ := strong.models
  have hκδ := ZF.v_ordinal_height_l hZF rank strong.critical.ordinal strong.critical.source
  have hWX := ZF.v_mem_l I hZF rankW rank hκδ
  have hWN := strong.cover W (ZF.v_mem_l I hZF rankW rankV hκL)
  obtain ⟨P,F,hPX,hFX,histX,_⟩ := vr_source_l hZF rank limit hκδ rankW
  obtain ⟨Q,G,hQV,hGV,histN,_⟩ := vr_source_l hZF rankV limitL hκL rankW
  exact map.rank_fixed_l hZF hω (v_transitive_l I rank) strong.transitive mx mn strong.critical.image
    strong.critical.fixed hWX ⟨P,F,hPX,hFX,fun t _ => histX t⟩ hWN
    ⟨Q,G,strong.cover Q hQV,strong.cover G hGV,fun t _ => histN t⟩

/-- 对每个实际源内可数集合，整个像精确等于其逐点像，而非只给一个包含。 -/
theorem Wd_closed_strength_d.countable_image_l {Z T : M.Domain} (hZ : M.mem Z X)
    (count : M.CardinalLessOrEqual I Z ω) (image : Rd_entry_d Z T i) :
    M.CardinalLessOrEqual I T ω ∧ ∀ y, M.mem y T ↔ ∃ x, M.mem x Z ∧ Rd_entry_d x y i := by
  obtain ⟨c,d,mx,mn,map,_,_⟩ := strong.models
  have trans := v_transitive_l I rank
  have hωX := trans κ strong.critical.source ω
    (ed_critical_omega_l I hZF hω strong.embedding trans strong.transitive strong.critical)
  obtain ⟨f,inj⟩ := count
  have ff := fn0_of_function_l (ZF.modelsKP hZF) inj.1
  obtain ⟨Q,hQ,zQ,ωQ⟩ := v_joint_bound_l I rank hZ hωX
  have hfX := v_relation_mem_l I rank limit hQ (fun p hp => by
    obtain ⟨x,hx,n,hn,pair⟩ := ff.1 p hp
    exact ⟨x,zQ x hx,n,ωQ n hn,pair⟩)
  obtain ⟨g,hgN,fg⟩ := map.1.1.2.2 f hfX
  have natural := map.omega_l I hZF hω trans strong.transitive mx mn hωX
  have gf := (map.function_l hZF hω trans strong.transitive mx mn image natural fg).mp ff
  let φ : Formula 1 3 := sc_index_m (.bound 2) (.bound 1) .newest
  have moved := smap_delta_l I hZF hω trans strong.transitive mx mn map φ
    (sc_index_m_freeClosed _ _ _ rfl rfl rfl) (sc_index_delta_l ..)
    ⟨Fin.cases f (Fin.cases Z (fun _ => ω)),fun _ => f⟩
    ⟨Fin.cases g (Fin.cases T (fun _ => ω)),fun _ => g⟩ (Fin.cases fg (Fin.cases image (fun _ => natural)))
  simp only [φ,sc_index_sat_l (ZF.modelsKP hZF)] at moved
  have gi : Sc_index_d ω T g := moved.mp
    (Sc_index_d.of_injection_l (ZF.modelsKP hZF) (hω.isOrdinal (ZF.modelsKP hZF)) inj)
  have injection : M.IsSetInjectionFromTo I g T ω := ⟨fn0_function_l (ZF.modelsKP hZF) gf,
    fun x y n xn yn => gi.injective x (gf.bound_l xn).1 y (gf.bound_l yn).1 n (gf.bound_l xn).2 xn yn⟩
  obtain ⟨_,_,_,cover⟩ := map.countable_preimage_l hZF hω trans strong.transitive mx mn hωX image hgN injection
  refine ⟨⟨g,injection⟩,fun y => ⟨cover y,?_⟩⟩
  rintro ⟨x,hx,xy⟩
  exact (map.member_l I hZF hω mx mn xy image).mp hx

/-- ST8 中的像没有新的低秩成员：j(Z)∩j(Vκ) = Z∩Vκ。 -/
theorem Wd_closed_strength_d.low_trace_l (rankV : V_d I L V) (limitL : M.IsLimitOrdinal L)
    (hκL : M.mem κ L) {K K' Z T : M.Domain} (rankK : V_d I κ K)
    (imageK : Rd_entry_d K K' i) (hZ : M.mem Z X) (count : M.CardinalLessOrEqual I Z ω)
    (imageZ : Rd_entry_d Z T i) :
    M.CardinalLessOrEqual I T ω ∧ ∀ y, M.mem y T ∧ M.mem y K' ↔ M.mem y Z ∧ M.mem y K := by
  obtain ⟨c,d,mx,mn,map,_,_⟩ := strong.models
  obtain ⟨small,points⟩ := strong.countable_image_l hZF hω rank limit hZ count imageZ
  have fixed := strong.low_fixed_l hZF hω rank limit rankV limitL hκL rankK
  refine ⟨small,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨hyT,hyK⟩
    obtain ⟨x,hxZ,xy⟩ := (points y).mp hyT
    have hxK := (map.member_l I hZF hω mx mn xy imageK).mpr hyK
    have eq := map.1.1.1.2 x y x xy (fixed x hxK)
    exact eq.symm ▸ ⟨hxZ,hxK⟩
  · rintro ⟨hyZ,hyK⟩
    exact ⟨(map.member_l I hZF hω mx mn (fixed y hyK) imageZ).mp hyZ,
      (map.member_l I hZF hω mx mn (fixed y hyK) imageK).mp hyK⟩

/-- 可数像的旧低秩迹有实际保护层 Vβ；正则性来自同一嵌入的测度。 -/
theorem Wd_closed_strength_d.bounded_low_trace_l (rankV : V_d I L V) (limitL : M.IsLimitOrdinal L)
    (hκL : M.mem κ L) {K K' Z T : M.Domain} (rankK : V_d I κ K)
    (imageK : Rd_entry_d K K' i) (hZ : M.mem Z X) (count : M.CardinalLessOrEqual I Z ω)
    (imageZ : Rd_entry_d Z T i) : ∃ β P, M.mem β κ ∧ V_d I β P ∧
      M.CardinalLessOrEqual I T ω ∧
      (∀ y, M.mem y T ∧ M.mem y K' ↔ M.mem y Z ∧ M.mem y K) ∧
      (∀ y, M.mem y Z → M.mem y K → M.mem y P) := by
  obtain ⟨small,trace⟩ := strong.low_trace_l hZF hω rank limit rankV limitL hκL rankK imageK hZ count imageZ
  obtain ⟨C,cap⟩ := KP.intersection_exists_d (ZF.modelsKP hZF) Z K
  obtain ⟨f,fi⟩ := ZF.exists_inclusionInjection hZF I (fun y hy => ((cap y).mp hy).1)
  obtain ⟨g,gi⟩ := count
  have countC := ZF.exists_compositionInjection hZF I fi gi
  obtain ⟨j,ji⟩ := ZF.exists_identityBijection hZF I C
  have fn := ji.1.1.mono_target_l I (fun y hy => ((cap y).mp hy).2)
  have hωκ := ed_critical_omega_l I hZF hω strong.embedding (v_transitive_l I rank) strong.transitive strong.critical
  obtain ⟨β,P,hβ,hP,jp⟩ := ZF.v_small_range_l hZF
    ((strong.measurable_l hZF hω rank limit hκL).regular_l I hZF) hωκ countC rankK fn
  refine ⟨β,P,hβ,hP,small,trace,fun y hyZ hyK => ?_⟩
  have hyC := (cap y).mpr ⟨hyZ,hyK⟩
  obtain ⟨z,_,zy⟩ := ji.2 y hyC
  exact jp.output_mem_of_pairMember zy

end YesMetaZFC.SetTheory.LargeCardinal

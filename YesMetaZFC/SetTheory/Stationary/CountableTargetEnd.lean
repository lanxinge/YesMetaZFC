import YesMetaZFC.SetTheory.Stationary.CountableCaptureHull
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinLowImage
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # ST8 的同一目标端延伸与捕获见证

可数像等于逐点像，限制嵌入的实际求值使这个像留在原 Hχ 壳中。
由同一临界点上的测度取得旧低秩迹的保护层，再构造包含像与捕获迹的目标壳。
结果的完整初等性、捕获及端延伸等式都在同一目标内部成立。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

set_predicate Ch_end_d / ch_end_m (K P Z Y) in M :=
  ⟪(∀ x ∈ Y, x ∈ P → x ∈ Z ∧ x ∈ K) ∧ (∀ x ∈ Z, x ∈ K → x ∈ Y ∧ x ∈ P)⟫

theorem ch_end_delta_l {d} (K P Z Y : Term d) : (ch_end_m K P Z Y).IsDelta0 :=
  .conj (.forallMem _ (.imp (.mem ..) (.conj (.mem ..) (.mem ..))))
    (.forallMem _ (.imp (.mem ..) (.conj (.mem ..) (.mem ..))))

variable (hZFC : M.Models ZFC)
local_alias "ZF₀" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

/-- 构造坏壳反证所需的真实目标内见证；不预设目标中已经有端延伸壳。 -/
theorem ch_target_end_l {ω χ H c R X d S δ κ L V R₀ A₀ V₀ N S₀ B₀ i κ' : M.Domain}
    (hω : M.IsOmega ω) (regular : M.IsRegularCardinal I χ) (above : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (hwX : M.mem ω X) (smallX : M.CardinalLessOrEqual I X ω)
    (strong : Wd_closed_strength_d ZF₀ ω κ L V R₀ A₀ V₀ N S₀ B₀ i κ')
    (rank : V_d I δ V) (limit : M.IsLimitOrdinal δ)
    (rankV : V_d I L V₀) (limitL : M.IsLimitOrdinal L) (hκL : M.mem κ L)
    {K U U' Z q e T u C Q D F G b t E : M.Domain}
    (rankK : V_d I κ K) (power : M.IsPowerSetOf U K) (imageU : Rd_entry_d U U' i)
    (trace : Sp_inter_d U X Z) (restrict : M.IsRestrictionOf I q i U) (hqX : M.mem q X)
    (target : Smem_d I e U' T) (skolem : Ssk_d I ω e U' u C Q D F G)
    (hDX : M.mem D X) (hGX : M.mem G X) (hbU : M.mem b U') (hbX : M.mem b X)
    (htb : M.mem t b) (hit : Ch_hit_d b X t) (hEN : M.mem E N) (hbE : M.mem b E) :
    ∃ Z' K' β P Y a W g,
      Rd_entry_d Z Z' i ∧ Rd_entry_d K K' i ∧ M.mem β κ ∧ V_d I β P ∧
      Ssub_d I e a U' T Y W ∧ Selem_d I ω e a ∧ M.MemberSubset Z' Y ∧ M.MemberSubset Y X ∧
      M.mem Y N ∧ M.mem g N ∧ M.IsSetInjectionFromTo I g Y ω ∧
      M.mem b Y ∧ Ch_hit_d b Y t ∧ Ch_end_d K' P Z' Y ∧
      Rr_truth_d I (n := 2) N S₀ (selem_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 1) .newest)
        (Fin.cases a (Fin.cases e (fun _ => ω))) ∧
      Rr_truth_d I (n := 1) N S₀ (ch_capture_m (.bound 1) .newest) (Fin.cases Y (fun _ => E)) ∧
      Rr_truth_d I (n := 3) N S₀ (ch_end_m (.bound 3) (.bound 2) (.bound 1) .newest)
        (Fin.cases Y (Fin.cases Z' (Fin.cases P (fun _ => K')))) := by
  obtain_dep ⟨c₀,d₀,mv,mn,map,_,_⟩ := strong.models
  have vt := v_transitive_l I rank
  have ku : M.MemberSubset K U := fun x hx => (power x).mpr (v_transitive_l I rankK x hx)
  have ut : M.TransitiveSet U := fun x hx y hy => ku y ((power x).mp hx y hy)
  have moved := smap_delta_l I ZF₀ hω vt strong.transitive mv mn map (n := 1)
    (Formula.isTransitive .newest) (by simp -implicitDefEqProofs) (Formula.isTransitive_delta0 ..)
    ⟨fun _ => U,fun _ => U⟩ ⟨fun _ => U',fun _ => U'⟩ (fun _ => imageU)
  simp only [Formula.satisfies_isTransitive_iff] at moved
  have transU : M.TransitiveSet U' := moved.mp ut
  have hκδ := ZF.v_ordinal_height_l ZF₀ rank strong.critical.ordinal strong.critical.source
  have hKV := ZF.v_mem_l I ZF₀ rankK rank hκδ
  have hUV := v_power_mem_l I rank limit hKV power
  have zx : M.MemberSubset Z X := fun x hx => ((trace x).mp hx).1
  have zu : M.MemberSubset Z U := fun x hx => ((trace x).mp hx).2
  have hZV := v_subset_mem_l I rank hUV zu
  -- 可数像逐点回到 X；只用属于 X 的限制图 q，无须整个嵌入图属于 X。
  obtain_dep ⟨j,ji⟩ := smallX
  have small {A} (ax : M.MemberSubset A X) : M.CardinalLessOrEqual I A ω := by
    obtain_dep ⟨k,ki⟩ := ZF.exists_inclusionInjection ZF₀ I ax
    exact ZF.exists_compositionInjection ZF₀ I ki ji
  obtain_dep ⟨Z',hZ'N,imageZ⟩ := map.1.1.2.2 Z hZV
  obtain_dep ⟨K',hK'N,imageK⟩ := map.1.1.2.2 K hKV
  obtain_dep ⟨β,P,hβ,rankP,countZ',lowTrace,bound⟩ := strong.bounded_low_trace_l ZF₀ hω rank limit
    rankV limitL hκL rankK imageK hZV (small zx) imageZ
  have images := (strong.countable_image_l ZF₀ hω rank limit hZV (small zx) imageZ).2
  have zU : M.MemberSubset Z' U' := fun y hy => ((images y).mp hy).elim fun x hx =>
    (map.member_l I ZF₀ hω mv mn hx.2 imageU).mp (zu x hx.1)
  have qf := restrict.isSetFunctionFromTo map.1.1 (vt U hUV)
  have zX : M.MemberSubset Z' X := by
    intro y hy
    obtain_dep ⟨x,hx,xy⟩ := (images y).mp hy
    exact mh_function_value_mem_l ZF₀ hω (ZF.h_transitive_l I ZF₀ hH) model sub elem hqX (zx x hx)
      (fn0_of_function_l (ZF.modelsKP ZF₀) qf) ((restrict.2 x y).mpr ⟨zu x hx,xy⟩)
  obtain_dep ⟨Y,a,W,g,sy,ey,zy,yx,hYN,hgN,gi,hbY,hitY,internal,capture⟩ :=
    ch_target_capture_l hZFC hω regular above hH model sub elem hwX strong
      (map.1.1.output_mem_of_pairMember imageU) transU target skolem hDX hGX zU zX countZ'
      hbU hbX htb hit (small hit.1) hEN hbE
  have pk := v_transitive_l I rankK P (ZF.v_mem_l I ZF₀ rankP rankK hβ)
  -- 像种子 ⊆ Y ⊆ X 与保护秩界给出两边包含，随后用 Δ₀ 绝对性读入 N。
  have endTrace : Ch_end_d K' P Z' Y := by
    refine ⟨fun x hxY hxP => ?_,fun x hxZ hxK => ?_⟩
    · have hxK := pk x hxP
      exact (lowTrace x).mpr ⟨(trace x).mpr ⟨yx x hxY,ku x hxK⟩,hxK⟩
    · have old := (lowTrace x).mp ⟨hxZ,hxK⟩
      exact ⟨zy x hxZ,bound x old.1 old.2⟩
  have hPN := strong.cover P (ZF.v_mem_l I ZF₀ rankP rankV (limitL.1.transitive κ hκL β hβ))
  let ρ : Env M 4 := ⟨Fin.cases Y (Fin.cases Z' (Fin.cases P (fun _ => K'))),fun _ => Y⟩
  have truth := (ch_end_sat_l ρ (.bound 3) (.bound 2) (.bound 1) .newest).mpr endTrace
  have inside := (rr_truth_mem_l I strong.transitive mn
    (ch_end_m (d := 4) (.bound 3) (.bound 2) (.bound 1) .newest) (ch_end_delta_l ..) ρ.bound).mpr
      ⟨Fin.cases hYN (Fin.cases hZ'N (Fin.cases hPN (fun _ => hK'N))),truth⟩
  exact_pack ⟨Z',K',β,P,Y,a,W,g,imageZ,imageK,hβ,rankP,sy,ey,zy,yx,hYN,hgN,gi,hbY,hitY,endTrace,
    internal,capture,inside⟩

end YesMetaZFC.SetTheory.Stationary

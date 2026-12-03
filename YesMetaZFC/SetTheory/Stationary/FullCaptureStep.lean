import YesMetaZFC.SetTheory.Stationary.FullSemiProperReflection
import YesMetaZFC.SetTheory.Stationary.EndExtension

/-! # 全塔小壳的一次捕获

先用 Woodin 反射取得低壳的捕获端延伸，再按两份壳的共同基数界抬升到原大支撑。
所得大壳仍小于临界点，且保留原壳中每个低秩集合上的交迹。
-/

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local notation "Z₀" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
private theorem fsp_common_size_l {ω κ X Y : M.Domain} (reg : M.IsRegularCardinal I κ)
    (wκ : M.mem ω κ) (smallX : Fsp_small_d I κ X) (smallY : Fsp_small_d I κ Y) :
    ∃ μ, M.mem μ κ ∧ M.IsInfiniteCardinal I ω μ ∧
      M.CardinalLessOrEqual I X μ ∧ M.CardinalLessOrEqual I Y μ := by
  obtain ⟨α,ακ,f,fi⟩ := smallX
  obtain ⟨β,βκ,g,gi⟩ := smallY
  obtain ⟨μ,μκ,inf,⟨p,pi⟩,⟨q,qi⟩⟩ := ZF.common_cardinal_l I Z₀ reg.isCardinal.1 wκ ακ βκ
  exact ⟨μ,μκ,inf,ZF.exists_compositionInjection Z₀ I fi pi,ZF.exists_compositionInjection Z₀ I gi qi⟩

variable {ω χ H c R X d S : M.Domain}
  (hω : M.IsOmega ω)
  (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ)
  (above : M.mem ω χ) (hH : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ H)
  (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) c H R)
  (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) c d H R X S)
  (elem : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω c d)
include hω regular above hH model sub elem

/-- 读取一个真实避免 club，推进当前小壳并保留全部旧低秩交迹。 -/
theorem fsp_capture_step_l {κ K U E F c₀ R₀ u C Q L D G T₀ : M.Domain}
    (regularK : M.IsRegularCardinal I κ) (wκ : M.mem ω κ) (rank : V_d I κ K) (power : M.IsPowerSetOf U K)
    (low : Smem_d I c₀ U R₀) (skolem : Ssk_d I ω c₀ U u C Q L D G)
    (fn : M.IsSetFunctionFromTo I F T₀ U) (subE : M.MemberSubset E K)
    (good : ∀ Z, Bh_elem_d I ω U Z → Fsp_small_d I κ Z → M.mem κ Z → M.mem E Z →
      Fs_closed_d I ω F Z → Fsp_extend_d I ω κ K U E Z)
    (hwX : M.mem ω X) (hκX : M.mem κ X) (hKX : M.mem K X) (hEX : M.mem E X)
    (hFX : M.mem F X) (hLX : M.mem L X) (hGX : M.mem G X) (smallX : Fsp_small_d I κ X) :
    ∃ Y e T, Ssub_d I c e H R Y T ∧ Selem_d I ω c e ∧ M.MemberSubset X Y ∧
      Fsp_small_d I κ Y ∧ Ch_capture_d E Y ∧
      ∀ a, M.mem a K → M.mem a X → ∀ x, M.mem x a → (M.mem x Y ↔ M.mem x X) := by
  obtain ⟨Z,trace⟩ := sp_inter_exists_l (ZF.modelsKP Z₀) U X
  have zx : M.MemberSubset Z X := fun x hx => ((trace x).mp hx).1
  have zu : M.MemberSubset Z U := fun x hx => ((trace x).mp hx).2
  have limit := regularK.isLimitOrdinal
  have sizeX := smallX
  obtain ⟨α,hα,j,ji⟩ := smallX
  obtain ⟨k,ki⟩ := ZF.exists_inclusionInjection Z₀ I zx
  have smallZ : Fsp_small_d I κ Z := ⟨α,hα,ZF.exists_compositionInjection Z₀ I ki ji⟩
  have closedX := ch_skolem_closed_l hZFC hω regular above hH model sub elem hwX
    hLX hGX (by
      obtain ⟨id,identity⟩ := ZF.exists_identityBijection Z₀ I ω
      exact ZF.countable_product_l I Z₀ hω (scode_countable_l I Z₀ hω skolem.codes) ⟨id,identity.1⟩ skolem.labels)
    (fn0_of_function_l (ZF.modelsKP Z₀) skolem.graph)
  have closedZ : Fc_closed_d I ω L G Z := by
    rintro x ⟨n,s,t,p,hn,fs,ht,pair,edge⟩
    exact (trace x).mpr ⟨closedX x ⟨n,s,t,p,hn,fs.mono_target_l I zx,ht,pair,edge⟩,
      skolem.graph.output_mem_of_pairMember edge⟩
  obtain ⟨eZ,TZ,sz,ez⟩ := selem_of_skolem_l I Z₀ hω low.1 skolem.codes zu
    (skolem.point_mem_l I Z₀ hω low.1 closedZ) (skolem.closed_l I zu closedZ)
  have zElem : Bh_elem_d I ω U Z := ⟨c₀,R₀,eZ,TZ,low,sz,ez⟩
  have hkZ := (trace κ).mpr ⟨hκX,(power κ).mpr (ZF.v_ordinal_subset_l I Z₀ rank)⟩
  have heZ := (trace E).mpr ⟨hEX,(power E).mpr subE⟩
  have closed := mh_trace_closed_l hZFC hω regular above hH model sub elem hFX
    (fn0_of_function_l (ZF.modelsKP Z₀) fn) trace
  have extension := good Z zElem smallZ hkZ heZ closed
  obtain ⟨W,⟨eU,RU,eW,RW,modelU,sw,ew⟩,smallW,zw,cap,β,P,hβ,rankP,ending⟩ := extension
  have contain : ∀ x, M.mem x X → M.mem x U → M.mem x W :=
    fun x hx hu => zw x ((trace x).mpr ⟨hx,hu⟩)
  obtain ⟨μ,μκ,inf,xμ,wμ⟩ := fsp_common_size_l hZFC regularK wκ sizeX smallW
  obtain ⟨Y,e,T,sy,ey,xy,smallY,lowTrace,capture,keep⟩ :=
    ce_captured_extension_l hZFC hω regular above hH model sub elem limit rank power modelU sw ew
      hKX contain inf xμ wμ
  refine ⟨Y,e,T,sy,ey,xy,⟨μ,μκ,smallY⟩,capture E subE cap,?_⟩
  intro a haK haX
  have ak := v_transitive_l I rank a haK
  have ku : M.MemberSubset K U := fun x hx => (power x).mpr (v_transitive_l I rank x hx)
  have haZ := (trace a).mpr ⟨haX,ku a haK⟩
  have haP := (ending.2 a haZ haK).2
  have ap := v_transitive_l I rankP a haP
  have agree : ∀ x, M.mem x a → (M.mem x W ↔ M.mem x X) := by
    intro x hx
    exact ⟨fun hw => ((trace x).mp (ending.1 x hw (ap x hx)).1).1,
      fun hX => contain x hX (ku x (ak x hx))⟩
  exact keep a ak agree

end YesMetaZFC.SetTheory.Stationary

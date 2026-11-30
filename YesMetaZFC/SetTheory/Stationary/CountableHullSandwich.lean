import YesMetaZFC.SetTheory.Stationary.CountableMeet
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullChainInitial
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullChainClosed

/-! # 坏壳反证中的实际壳包含关系

先证明初等壳包含其内部可数集合的全部元素。于是壳内的真实 Skolem 图
对全部内部有限参数闭合，最小 Skolem 壳实际包含于原壳。平稳初始壳的
大小只由所选可数点控制，不要求整块支撑可数。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω χ H c R X d S : M.Domain}
  (hω : M.IsOmega ω)
  (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ)
  (above : M.mem ω χ)
  (hH : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ H)
  (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) c H R)
  (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) c d H R X S)
  (elem : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω c d)
include hω regular above hH model sub elem

/-- X 中的内部可数集合，其每个元素都属于 X；计数图通过真实初等性反射。 -/
theorem ch_countable_subset_l (hwX : M.mem ω X) {A : M.Domain} (hAX : M.mem A X)
    (count : M.CardinalLessOrEqual I A ω) : M.MemberSubset A X := by
  obtain ⟨f,fn⟩ := count
  have ff := fn0_of_function_l (ZF.modelsKP Z) fn.1
  have hfH := ZFC.h_relation_l hZFC hω regular above hH (sub.subset A hAX) (sub.subset ω hwX) ff.1
  let ρ : Env M 2 := ⟨Fin.cases A (fun _ => ω),fun _ => A⟩
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ .conj (fn0_m (.bound 1) (.bound 2) .newest) (sc_index_m (.bound 2) (.bound 1) .newest)
    delta0 := deltaₛ .conj (fn0_delta_l ..) (sc_index_delta_l ..) }
  have read g : φ.toUnarySchema.denote ρ g ↔ Fn0_d A ω g ∧ Sc_index_d ω A g := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,fn0_sat_l Z.1,sc_index_sat_l (ZF.modelsKP Z)]; rfl
  obtain ⟨g,hgX,hg⟩ := mh_delta_witness_l I Z hω (ZF.h_transitive_l I Z hH) model sub elem φ ρ
    (Fin.cases hAX (fun _ => hwX)) hfH
    ((read f).mpr ⟨ff,Sc_index_d.of_injection_l (ZF.modelsKP Z) (hω.isOrdinal (ZF.modelsKP Z)) fn⟩)
  obtain ⟨gf,gi⟩ := (read g).mp hg
  intro a ha
  obtain ⟨n,hn,an⟩ := gf.2.1 a ha
  have hnX := mh_natural_mem_l hZFC hω regular above hH model sub elem hn
  let σ : Env M 2 := ⟨Fin.cases n (fun _ => g),fun _ => a⟩
  let ψ : Delta0UnarySchema 2 := {code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2),delta0 := deltaₛ rd_entry0_delta_l ..}
  have entry x : ψ.denote σ x ↔ Rd_entry_d x n g := readₛ rd_entry0_sat_l Z.1 ..
  obtain ⟨b,hbX,hb⟩ := mh_delta_witness_l I Z hω (ZF.h_transitive_l I Z hH) model sub elem ψ σ
    (Fin.cases hnX (fun _ => hgX)) ((ZF.h_transitive_l I Z hH) A (sub.subset A hAX) a ha)
    ((entry a).mpr an)
  have bn : Rd_entry_d b n g := (entry b).mp hb
  exact gi.injective b (gf.bound_l bn).1 a ha n hn bn an ▸ hbX

/-- Skolem 图在 X 中时，X 对这张图的全部有限元运算闭合。 -/
theorem ch_skolem_closed_l (hwX : M.mem ω X) {T K D U : M.Domain}
    (hTX : M.mem T X) (hKX : M.mem K X) (small : M.CardinalLessOrEqual I T ω)
    (fn : Fn0_d D U K) : Fc_closed_d I ω T K X := by
  have labels := ch_countable_subset_l hZFC hω regular above hH model sub elem hwX hTX small
  rintro x ⟨n,s,t,p,hn,fs,ht,pair,px⟩
  have hsX := mh_finite_mem_l hZFC hω regular above hH model sub elem hn (fn0_of_function_l (ZF.modelsKP Z) fs)
  obtain ⟨p',hpX,hp⟩ := mh_kpair_l hZFC hω regular above hH model sub elem (labels t ht) hsX
  have eq := kpair_unique_l M Z.1 hp pair
  exact mh_function_value_mem_l Z hω (ZF.h_transitive_l I Z hH) model sub elem hKX (eq ▸ hpX) fn px

/-- 用同一实际 Skolem 图生成可数初等壳，最小性保证它留在原初等壳 X 内。 -/
theorem ch_hull_inside_l (hwX : M.mem ω X) {e U V u C T D K A Q : M.Domain}
    (target : Smdl_d I e U V) (skolem : Ssk_d I ω e U u C Q T D K)
    (hTX : M.mem T X) (hKX : M.mem K X)
    (hAU : M.MemberSubset A U) (hAX : M.MemberSubset A X) (count : M.CardinalLessOrEqual I A ω) :
    ∃ Y b W, Ssub_d I e b U V Y W ∧ Selem_d I ω e b ∧
      M.MemberSubset A Y ∧ M.MemberSubset Y X ∧ M.CardinalLessOrEqual I Y ω := by
  obtain ⟨id,hi⟩ := ZF.exists_identityBijection Z I ω
  have ct := ZF.countable_product_l I Z hω (scode_countable_l I Z hω skolem.codes) ⟨id,hi.1⟩ skolem.labels
  have closedX := ch_skolem_closed_l hZFC hω regular above hH model sub elem hwX hTX hKX ct
    (fn0_of_function_l (ZF.modelsKP Z) skolem.graph)
  obtain ⟨_,_,Y,_,_,_,_,_,hull⟩ := ZF.fc_hull_chain_l I Z hω skolem.graph hAU
  have point := skolem.point_mem_l I Z hω target hull.2.2.1
  obtain ⟨b,W,sy,ey⟩ := selem_of_skolem_l I Z hω target skolem.codes hull.2.1 point
    (skolem.closed_l I hull.2.1 hull.2.2.1)
  exact ⟨Y,b,W,sy,ey,hull.1,hull.2.2.2 X hAX closedX,
    mh_finitary_bound_l I hZFC hω ⟨ZF.omega_cardinal_l I Z hω,id,hi.1⟩
      skolem.params skolem.domain skolem.graph ct count hull⟩

end YesMetaZFC.SetTheory.Stationary

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 可数平稳点控制初始大壳的大小；大支撑自身可以任意大。 -/
theorem ch_stationary_initial_l (hZFC : M.Models ZFC) {ω c H R B X V A : M.Domain}
    (hω : M.IsOmega ω) (model : Smdl_d I c H R)
    (hBH : M.MemberSubset B H) (countB : M.CardinalLessOrEqual I B ω)
    (hXH : M.MemberSubset X H) (stationary : Cs_stationary_d I ω X V A) :
    ∃ N d Q, Ssub_d I c d H R N Q ∧ Selem_d I ω c d ∧ M.MemberSubset B N ∧
      M.CardinalLessOrEqual I N ω ∧ ∃ a, M.mem a A ∧ Sp_inter_d X N a := by
  have Z := ZFC.models_zf_l hZFC
  obtain ⟨id,hi⟩ := ZF.exists_identityBijection Z I ω
  exact mh_stationary_initial_l I hZFC hω ⟨ZF.omega_cardinal_l I Z hω,id,hi.1⟩ model hBH countB hXH stationary.2 stationary.1

end YesMetaZFC.SetTheory.Stationary

import YesMetaZFC.SetTheory.Stationary.CountableEndExtensionOps
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullElementary
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullLow
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullGrowth
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullChainUnion
import YesMetaZFC.SetTheory.Card.CountableUnion
import YesMetaZFC.SetTheory.Stationary.CountableCaptureHull

/-! # 实际端延伸：小秩壳的评价闭包

给定 X ≺ Hχ 与 W ≺ P(Vκ)，且 X∩P(Vκ) ⊆ W，构造
X′ = ⋃{X[a] : a∈W∩Vκ}。配对坐标使这个实际集合族定向，因而其并完整初等。
函数截值后的图属于 P(Vκ)，于是 X′∩Vκ = W∩Vκ；并壳保持两份种子的共同无限基数界。
κ 只需是极限序数。这里只完成给定小壳的实际抬升；产生所需 W 的半适当反射另行证明。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω χ H c R X d S κ D U e Q W b T : M.Domain}
  (hω : M.IsOmega ω)
  (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ)
  (above : M.mem ω χ) (hH : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ H)
  (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) c H R)
  (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) c d H R X S)
  (elem : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω c d)
  (limit : M.IsLimitOrdinal κ)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ D)
  (power : M.IsPowerSetOf U D)
  (low : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) e U Q)
  (sw : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) e b U Q W T)
  (ew : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω e b)

include hZFC hω limit rank power low sw ew

/-- 小壳的低秩迹对实际 Kuratowski 配对闭合。 -/
theorem ce_low_pair_l {a b : M.Domain} (haW : M.mem a W) (hbW : M.mem b W)
    (ha : M.mem a D) (hb : M.mem b D) :
    ∃ p, M.mem p W ∧ M.mem p D ∧ KPair_d M p a b := by
  have dt := v_transitive_l I rank
  have du : M.MemberSubset D U := fun x hx => (power x).mpr (dt x hx)
  have ut : M.TransitiveSet U := fun x hx y hy => du y ((power x).mp hx y hy)
  obtain_dep ⟨p,hp,pair⟩ := (sc_v_algebra_l hZFC limit rank).kpair_l ha hb
  let ρ : Env M 2 := ⟨Fin.cases b (fun _ => a),fun _ => a⟩
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ kpair0_m .newest (.bound 2) (.bound 1)
    delta0 := deltaₛ kpair0_delta_l .. }
  have read q : φ.toUnarySchema.denote ρ q ↔ KPair_d M q a b := readₛ kpair0_sat_l Z.1 ..
  obtain_dep ⟨q,hq,h⟩ := mh_delta_witness_l I Z hω ut low sw ew φ ρ
    (Fin.cases hbW (fun _ => haW)) (du p hp) ((read p).mpr pair)
  have eq := kpair_unique_l M Z.1 ((read q).mp h) pair
  exact ⟨p,eq ▸ hq,hp,pair⟩

include regular above hH model sub elem

/-- 截值函数的图是 Vκ 的子集，故能在 W 中求值；这给出低秩迹的困难包含。 -/
theorem ce_eval_low_l (hDX : M.mem D X)
    (contain : ∀ x, M.mem x X → M.mem x U → M.mem x W)
    {a A : M.Domain} (haW : M.mem a W) (ha : M.mem a D) (eval : Mh_eval_d D H X a A) :
    ∀ y, M.mem y A → M.mem y D → M.mem y W := by
  have ht := ZF.h_transitive_l I Z hH
  have dt := v_transitive_l I rank
  have du : M.MemberSubset D U := fun x hx => (power x).mpr (dt x hx)
  have ut : M.TransitiveSet U := fun x hx y hy => du y ((power x).mp hx y hy)
  let ρ : Env M 1 := ⟨fun _ => D,fun _ => D⟩
  let φ : Delta0UnarySchema 1 := { code := .mem 0 1, delta0 := .mem .. }
  obtain_dep ⟨o,hoX,ho⟩ := mh_delta_witness_l I Z hω ht model sub elem φ ρ (fun _ => hDX)
    (ht D (sub.subset D hDX) a ha) ha
  intro y hy hyD
  obtain_dep ⟨f,hfX,fn,edge⟩ := (eval y).mp hy
  obtain_dep ⟨g,hgX,cut⟩ := mh_cut_mem_l hZFC hω regular above hH model sub elem hDX hDX hfX hoX fn ho
  have hgU : M.mem g U := (power g).mpr (fun p hp => by
    obtain_dep ⟨x,hx,z,hz,pair⟩ := cut.1.1 p hp
    obtain_dep ⟨q,hq,qp⟩ := (sc_v_algebra_l hZFC limit rank).kpair_l hx hz
    exact kpair_unique_l M Z.1 qp pair ▸ hq)
  exact mh_function_value_mem_l Z hω ut low sw ew (contain g hgX hgU) haW cut.1 (cut.2.1 a ha y hyD edge)

/-- 实际评价扩壳同时保留无限基数界、完整初等性和精确低秩迹。 -/
theorem ce_end_extension_l {μ : M.Domain} (hDX : M.mem D X)
    (contain : ∀ x, M.mem x X → M.mem x U → M.mem x W)
    (inf : M.IsInfiniteCardinal I ω μ)
    (smallX : M.CardinalLessOrEqual I X μ) (smallW : M.CardinalLessOrEqual I W μ) :
    ∃ Y a B, Ssub_d I c a H R Y B ∧ Selem_d I ω c a ∧
      M.MemberSubset X Y ∧ M.CardinalLessOrEqual I Y μ ∧
      (∀ y, M.mem y Y ∧ M.mem y D ↔ M.mem y W ∧ M.mem y D) := by
  have ht := ZF.h_transitive_l I Z hH
  have dt := v_transitive_l I rank
  have du : M.MemberSubset D U := fun x hx => (power x).mpr (dt x hx)
  obtain_dep ⟨z,hz⟩ := limit.2.1
  have hzD := ZF.v_ordinal_mem_l I Z rank hz
  let ρ₀ : Env M 1 := ⟨fun _ => D,fun _ => D⟩
  let φ₀ : Delta0UnarySchema 1 := { code := .mem 0 1, delta0 := .mem .. }
  obtain_dep ⟨o,hoX,hoD⟩ := mh_delta_witness_l I Z hω ht model sub elem φ₀ ρ₀ (fun _ => hDX)
    (ht D (sub.subset D hDX) z hzD) hzD
  have hoW := contain o hoX (du o hoD)
  obtain_dep ⟨J,cap⟩ := KP.intersection_exists_d (ZF.modelsKP Z) W D
  have hoJ := (cap o).mpr ⟨hoW,hoD⟩
  -- 先构造 J 上的唯一评价壳图，再取实际值域及其并。
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet Z H
  let ρ : Env M 3 := ⟨Fin.cases X (Fin.cases H (fun _ => D)),fun _ => X⟩
  let φ : BinarySchema 3 := { code := closedₛ mh_eval_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read α A : φ.denote ρ α A ↔ Mh_eval_d D H X α A := readₛ mh_eval_sat_l Z.1 ..
  obtain_dep ⟨F,fn,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := J) (target := P)
    (fun α _ => (mh_eval_exists_l Z D H X α).imp fun A h => (read α A).mpr h)
    (fun α _ A B ha hb => Z.1.eq_of_same_members A B
      (fun y => ((read α A).mp ha y).trans ((read α B).mp hb y).symm))
    (fun α A _ h => (pow A).mpr ((read α A).mp h).subset_l)
  obtain_dep ⟨E,range⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  obtain_dep ⟨Y,union⟩ := KP.exists_union (ZF.modelsKP Z) E
  have member {α A} (edge : Rd_entry_d α A F) :
      M.mem α W ∧ M.mem α D ∧ Mh_eval_d D H X α A := by
    have h := (graph α A).mp edge
    exact ⟨((cap α).mp h.1).1,((cap α).mp h.1).2,(read α A).mp h.2⟩
  obtain_dep ⟨A₀,_,eo⟩ := fn.2.2 o hoJ
  have hA₀E := (range A₀).mpr ⟨o,eo⟩
  have directed : ∀ A B, M.mem A E → M.mem B E →
      ∃ C, M.mem C E ∧ M.MemberSubset A C ∧ M.MemberSubset B C := by
    intro A B ha hb
    obtain ⟨α,eα⟩ := (range A).mp ha
    obtain ⟨β,eβ⟩ := (range B).mp hb
    obtain_dep ⟨αW,αD,evalα⟩ := member eα
    obtain_dep ⟨βW,βD,evalβ⟩ := member eβ
    obtain_dep ⟨p,hpW,hpD,pair⟩ := ce_low_pair_l hZFC hω limit rank power low sw ew αW βW αD βD
    obtain_dep ⟨C,_,ep⟩ := fn.2.2 p ((cap p).mpr ⟨hpW,hpD⟩)
    exact ⟨C,(range C).mpr ⟨p,ep⟩,ce_pair_stage_l hZFC hω regular above hH model sub elem
      hDX αD βD hpD pair evalα evalβ (member ep).2.2⟩
  obtain_dep ⟨a,B,sy,ey⟩ := mh_elementary_union_l I Z hω model.1 ⟨A₀,hA₀E⟩ union directed (by
    intro A ha
    obtain ⟨α,edge⟩ := (range A).mp ha
    exact mh_eval_elementary_l hZFC hω regular above hH model sub elem hDX
      (member edge).2.1 (member edge).2.2)
  have xy : M.MemberSubset X Y := fun x hx => (union x).mpr ⟨A₀,hA₀E,
    ((member eo).2.2.contains_l hZFC hω regular above hH model sub elem hDX hoD) x hx⟩
  -- 值域大小直接由定义域控制，不引入外部枚举或选择出的 Lean 数据。
  obtain_dep ⟨j,jf⟩ := smallW
  obtain_dep ⟨k,kf⟩ := ZF.exists_inclusionInjection Z I (fun x hx => ((cap x).mp hx).1)
  have smallJ := ZF.exists_compositionInjection Z I kf jf
  have fnE : M.IsSetFunctionFromTo I F J E := ⟨fn.1,fn.2.1,fun α hα =>
    (fn.2.2 α hα).imp fun A ha => ⟨(range A).mpr ⟨α,ha.2⟩,ha.2⟩⟩
  obtain_dep ⟨k,kf⟩ := ZFC.surjection_bound_l I hZFC fnE (fun A ha =>
    ((range A).mp ha).elim fun α edge => ⟨α,fn.input_mem_of_pairMember edge,edge⟩)
  obtain_dep ⟨j,jf⟩ := smallJ
  have smallE := ZF.exists_compositionInjection Z I kf jf
  obtain_dep ⟨j,jf⟩ := smallX
  have smallY := ZFC.infinite_union_l I hZFC hω inf smallE union (fun A ha => by
    obtain ⟨α,edge⟩ := (range A).mp ha
    exact ((member edge).2.2).small_l Z (member edge).2.1 inf.1.1 jf)
  refine_pack ⟨Y,a,B,sy,ey,xy,smallY,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨hy,hyD⟩
    obtain_dep ⟨A,hAE,hyA⟩ := (union y).mp hy
    obtain ⟨α,edge⟩ := (range A).mp hAE
    exact ⟨ce_eval_low_l hZFC hω regular above hH model sub elem limit rank power low sw ew
      hDX contain (member edge).1 (member edge).2.1 (member edge).2.2 y hyA hyD,hyD⟩
  · rintro ⟨hyW,hyD⟩
    obtain_dep ⟨A,_,edge⟩ := fn.2.2 y ((cap y).mpr ⟨hyW,hyD⟩)
    exact ⟨(union y).mpr ⟨A,(range A).mpr ⟨y,edge⟩,
      ((member edge).2.2).point_l hZFC hω regular above hH model sub elem hDX hyD⟩,hyD⟩

/-- 抬升小壳的实际捕获见证，并同时保留它与旧壳一致的任意指定低片段。 -/
theorem ce_captured_extension_l {μ : M.Domain} (hDX : M.mem D X)
    (contain : ∀ x, M.mem x X → M.mem x U → M.mem x W)
    (inf : M.IsInfiniteCardinal I ω μ)
    (smallX : M.CardinalLessOrEqual I X μ) (smallW : M.CardinalLessOrEqual I W μ) :
    ∃ Y a B, Ssub_d I c a H R Y B ∧ Selem_d I ω c a ∧
      M.MemberSubset X Y ∧ M.CardinalLessOrEqual I Y μ ∧
      (∀ y, M.mem y Y ∧ M.mem y D ↔ M.mem y W ∧ M.mem y D) ∧
      (∀ E, M.MemberSubset E D → Ch_capture_d E W → Ch_capture_d E Y) ∧
      (∀ K, M.MemberSubset K D → (∀ y, M.mem y K → (M.mem y W ↔ M.mem y X)) →
        ∀ y, M.mem y K → (M.mem y Y ↔ M.mem y X)) := by
  obtain_dep ⟨Y,a,B,sy,ey,xy,small,trace⟩ := ce_end_extension_l hZFC hω regular above hH model sub elem
    limit rank power low sw ew hDX contain inf smallX smallW
  have dt := v_transitive_l I rank
  refine_pack ⟨Y,a,B,sy,ey,xy,small,trace,?_,?_⟩
  · rintro E ed ⟨p,hpE,hpW,t,htp,hit⟩
    have hpD := ed p hpE
    have support : ∀ z, M.mem z p → ∀ x, M.mem x z → M.mem x D :=
      fun z hz x hx => dt z (dt p hpD z hz) x hx
    refine_pack ⟨p,hpE,((trace p).mpr ⟨hpW,hpD⟩).1,t,htp,?_,hit.2.1,?_⟩
    · intro x hx
      obtain_dep ⟨z,hz,hxz⟩ := hit.2.1 x hx
      exact ((trace x).mpr ⟨hit.1 x hx,support z hz x hxz⟩).1
    · intro z hz x hx hxy
      exact hit.2.2 z hz x hx (((trace x).mp ⟨hxy,support z hz x hx⟩).1)
  · intro K kd agree y hy
    exact (show M.mem y Y ↔ M.mem y W from
      ⟨fun h => ((trace y).mp ⟨h,kd y hy⟩).1,fun h => ((trace y).mpr ⟨h,kd y hy⟩).1⟩).trans (agree y hy)

end YesMetaZFC.SetTheory.Stationary

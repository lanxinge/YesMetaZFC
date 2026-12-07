import YesMetaZFC.SetTheory.Stationary.CountableMeet
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullChainInitial
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullChainClosed
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinCountableRecovery
import YesMetaZFC.Model.SetTheory.Reflection.ElementaryRecovery
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_CountableHullSandwich
/-! # 坏壳反证中的实际壳包含关系

先证明初等壳包含其内部可数集合的全部元素。于是壳内的真实 Skolem 图
对全部内部有限参数闭合，最小 Skolem 壳实际包含于原壳。平稳初始壳的
大小只由所选可数点控制，不要求整块支撑可数。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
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
  obtain_dep ⟨f,fn⟩ := count
  have ff := fn0_of_function_l (ZF.modelsKP Z) fn.1
  have hfH := ZFC.h_relation_l hZFC hω regular above hH (sub.subset A hAX) (sub.subset ω hwX) ff.1
  let ρ : Env M 2 := ⟨Fin.cases A (fun _ => ω),fun _ => A⟩
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ .conj (fn0_m (.bound 1) (.bound 2) .newest) (sc_index_m (.bound 2) (.bound 1) .newest)
    delta0 := deltaₛ .conj (fn0_delta_l ..) (sc_index_delta_l ..) }
  have read g : φ.toUnarySchema.denote ρ g ↔ Fn0_d A ω g ∧ Sc_index_d ω A g := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,fn0_sat_l Z.1,sc_index_sat_l (ZF.modelsKP Z)]; rfl
  obtain_dep ⟨g,hgX,hg⟩ := mh_delta_witness_l I Z hω (ZF.h_transitive_l I Z hH) model sub elem φ ρ
    (Fin.cases hAX (fun _ => hwX)) hfH
    ((read f).mpr ⟨ff,Sc_index_d.of_injection_l (ZF.modelsKP Z) (hω.isOrdinal (ZF.modelsKP Z)) fn⟩)
  obtain_dep ⟨gf,gi⟩ := (read g).mp hg
  intro a ha
  obtain_dep ⟨n,hn,an⟩ := gf.2.1 a ha
  have hnX := mh_natural_mem_l hZFC hω regular above hH model sub elem hn
  let σ : Env M 2 := ⟨Fin.cases n (fun _ => g),fun _ => a⟩
  let ψ : Delta0UnarySchema 2 := {code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2),delta0 := deltaₛ rd_entry0_delta_l ..}
  have entry x : ψ.denote σ x ↔ Rd_entry_d x n g := readₛ rd_entry0_sat_l Z.1 ..
  obtain_dep ⟨b,hbX,hb⟩ := mh_delta_witness_l I Z hω (ZF.h_transitive_l I Z hH) model sub elem ψ σ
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
  obtain_dep ⟨p',hpX,hp⟩ := mh_kpair_l hZFC hω regular above hH model sub elem (labels t ht) hsX
  have eq := kpair_unique_l M Z.1 hp pair
  exact mh_function_value_mem_l Z hω (ZF.h_transitive_l I Z hH) model sub elem hKX (eq ▸ hpX) fn px

/-- 用同一实际 Skolem 图生成可数初等壳，最小性保证它留在原初等壳 X 内。 -/
theorem ch_hull_inside_l (hwX : M.mem ω X) {e U V u C T D K A Q : M.Domain}
    (target : Smdl_d I e U V) (skolem : Ssk_d I ω e U u C Q T D K)
    (hTX : M.mem T X) (hKX : M.mem K X)
    (hAU : M.MemberSubset A U) (hAX : M.MemberSubset A X) (count : M.CardinalLessOrEqual I A ω) :
    ∃ Y b W, Ssub_d I e b U V Y W ∧ Selem_d I ω e b ∧
      M.MemberSubset A Y ∧ M.MemberSubset Y X ∧ M.CardinalLessOrEqual I Y ω := by
  obtain_dep ⟨id,hi⟩ := ZF.exists_identityBijection Z I ω
  have ct := ZF.countable_product_l I Z hω (scode_countable_l I Z hω skolem.codes) ⟨id,hi.1⟩ skolem.labels
  have closedX := ch_skolem_closed_l hZFC hω regular above hH model sub elem hwX hTX hKX ct
    (fn0_of_function_l (ZF.modelsKP Z) skolem.graph)
  obtain_dep ⟨_,_,Y,_,_,_,_,_,hull⟩ := ZF.fc_hull_chain_l I Z hω skolem.graph hAU
  have point := skolem.point_mem_l I Z hω target hull.2.2.1
  obtain_dep ⟨b,W,sy,ey⟩ := selem_of_skolem_l I Z hω target skolem.codes hull.2.1 point
    (skolem.closed_l I hull.2.1 hull.2.2.1)
  exact_pack ⟨Y,b,W,sy,ey,hull.1,hull.2.2.2 X hAX closedX,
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
  obtain_dep ⟨id,hi⟩ := ZF.exists_identityBijection Z I ω
  exact mh_stationary_initial_l I hZFC hω ⟨ZF.omega_cardinal_l I Z hω,id,hi.1⟩ model hBH countB hXH stationary.2 stationary.1

end YesMetaZFC.SetTheory.Stationary
end _merged_0_CountableHullSandwich

section _merged_1_CountableTargetHull
/-! # 坏壳反证中的同一目标内部壳

用背景中的实际 Skolem 图生成壳，最小性使其留在原大壳中；同一 Woodin
强目标的可数闭性回收壳和编号图，再回收完整内部初等性。Skolem 图本身
只须属于原大壳，不必额外要求它属于强目标。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

/-- ST8 的实际壳同时保留种子、原大壳包含、目标归属和目标内部初等性。 -/
theorem ch_target_hull_l {ω χ H c R X d S κ ℓ V R₀ A₀ V₀ N S₀ B₀ i κ' : M.Domain}
    (hω : M.IsOmega ω) (regular : M.IsRegularCardinal I χ) (above : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (hwX : M.mem ω X)
    (strong : Wd_closed_strength_d Z ω κ ℓ V R₀ A₀ V₀ N S₀ B₀ i κ')
    {e U T u C Q D K A : M.Domain} (hUN : M.mem U N)
    (target : Smem_d I e U T) (skolem : Ssk_d I ω e U u C Q D K A)
    (hDX : M.mem D X) (hAX : M.mem A X)
    {B : M.Domain} (hBU : M.MemberSubset B U) (hBX : M.MemberSubset B X)
    (count : M.CardinalLessOrEqual I B ω) : ∃ Y b W g,
      Ssub_d I e b U T Y W ∧ Selem_d I ω e b ∧
      M.MemberSubset B Y ∧ M.MemberSubset Y X ∧ M.mem Y N ∧ M.mem g N ∧
      M.IsSetInjectionFromTo I g Y ω ∧ M.mem e N ∧ M.mem b N ∧
      Rr_truth_d I (n := 2) N S₀ (selem_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 1) .newest)
        (Fin.cases b (Fin.cases e (fun _ => ω))) := by
  obtain_dep ⟨Y,b,W,sy,ey,by',yx,small⟩ := ch_hull_inside_l hZFC hω regular above hH model sub elem
    hwX target.1 skolem hDX hAX hBU hBX count
  obtain_dep ⟨hYN,g,hgN,inj⟩ := strong.countable_l hω
    (fun y hy => strong.transitive U hUN y (sy.subset y hy)) small
  obtain_dep ⟨_,n,_,mn,_,_,zn⟩ := strong.models
  let nn : Nonempty {x // M.mem x N} := ⟨⟨ω,strong.omega_mem⟩⟩
  let 𝒩 := rt_model_l N nn
  have native := ZFC.models_zf_l (zn.membership_l I Z hω mn nn)
  let J := kp_pair_l (ZF.modelsKP native)
  obtain_dep ⟨e',T',b',W',_,_,inside,eqe,eqb⟩ := rt_selem_recover_l Z strong.transitive nn native
    hω strong.omega_mem hUN hYN target sy ey
  let φ : Formula 1 3 := selem_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 1) .newest
  let ρ : Env 𝒩 3 := ⟨Fin.cases b' (Fin.cases e' (fun _ => ⟨ω,strong.omega_mem⟩)),fun _ => b'⟩
  have truth : Formula.satisfies ρ φ := (selem_sat_l J native.1 ρ (.bound 2) (.bound 1) .newest).mpr inside
  have transported := (smem_formula_l I mn nn φ ρ).mp truth
  have rr := (rr_truth_native_l I mn.1.2.1 φ (selem_m_freeClosed _ _ _ rfl rfl rfl) ρ.bound).mpr transported
  have values : (fun k => (ρ.bound k).val) = Fin.cases b'.val (Fin.cases e'.val (fun _ => ω)) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
  rw [values] at rr
  rw [eqe,eqb] at rr
  exact_pack ⟨Y,b,W,g,sy,ey,by',yx,hYN,hgN,inj,eqe ▸ e'.property,eqb ▸ b'.property,rr⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_1_CountableTargetHull

section _merged_2_CountableCaptureHull
/-! # 同一目标壳保留真实捕获

将已捕获条件及其整份支撑迹加入实际可数种子，再取留在原壳中的初等壳。
两个包含关系给精确交迹，捕获判据为 Δ₀，故该见证也在同一强目标内部成立。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

set_predicate Ch_hit_d / ch_hit_m (b X t) in M :=
  ⟪t ⊆ X ∧ (∀ x ∈ t, ∃ z ∈ b, x ∈ z) ∧ ∀ z ∈ b, ∀ x ∈ z, x ∈ X → x ∈ t⟫

theorem ch_hit_delta_l {d} (b X t : Term d) : (ch_hit_m b X t).IsDelta0 :=
  .conj (.atom ..) (.conj (.forallMem _ (.existsMem _ (.mem _ _)))
    (.forallMem _ (.forallMem _ (.imp (.mem _ _) (.mem _ _)))))

theorem ch_hit_of_trace_l {a U X t : M.Domain} (union : M.IsUnionOf U a)
    (trace : Sp_inter_d U X t) : Ch_hit_d a X t :=
  ⟨fun x hx => ((trace x).mp hx).1,
    fun x hx => (union x).mp ((trace x).mp hx).2,
    fun z hz x hx hX => (trace x).mpr ⟨hX,(union x).mpr ⟨z,hz,hx⟩⟩⟩

set_predicate Ch_capture_d / ch_capture_m (D X) in M :=
  ⟪∃ b ∈ D, b ∈ X ∧ ∃ t ∈ b, Ch_hit_d(b, X, t)⟫

theorem ch_capture_delta_l {d} (D X : Term d) : (ch_capture_m D X).IsDelta0 :=
  .existsMem _ (.conj (.mem _ _) (.existsMem _ (ch_hit_delta_l ..)))

variable (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

/-- 对给定真实捕获点构造目标内部的捕获壳，不预设目标中已有扩壳见证。 -/
theorem ch_target_capture_l {ω χ H c R X d S κ ℓ V R₀ A₀ V₀ N S₀ B₀ i κ' : M.Domain}
    (hω : M.IsOmega ω) (regular : M.IsRegularCardinal I χ) (above : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (hwX : M.mem ω X) (strong : Wd_closed_strength_d Z ω κ ℓ V R₀ A₀ V₀ N S₀ B₀ i κ')
    {e U T u C Q D K F A b t E : M.Domain} (hUN : M.mem U N) (transU : M.TransitiveSet U)
    (target : Smem_d I e U T) (skolem : Ssk_d I ω e U u C Q D K F)
    (hDX : M.mem D X) (hFX : M.mem F X) (hAU : M.MemberSubset A U) (hAX : M.MemberSubset A X)
    (smallA : M.CardinalLessOrEqual I A ω) (hbU : M.mem b U) (hbX : M.mem b X)
    (htb : M.mem t b) (hit : Ch_hit_d b X t) (smallt : M.CardinalLessOrEqual I t ω)
    (hEN : M.mem E N) (hbE : M.mem b E) : ∃ Y a W g,
      Ssub_d I e a U T Y W ∧ Selem_d I ω e a ∧ M.MemberSubset A Y ∧ M.MemberSubset Y X ∧
      M.mem Y N ∧ M.mem g N ∧ M.IsSetInjectionFromTo I g Y ω ∧
      M.mem b Y ∧ Ch_hit_d b Y t ∧
      Rr_truth_d I (n := 2) N S₀ (selem_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 1) .newest)
        (Fin.cases a (Fin.cases e (fun _ => ω))) ∧
      Rr_truth_d I (n := 1) N S₀ (ch_capture_m (.bound 1) .newest) (Fin.cases Y (fun _ => E)) := by
  obtain_dep ⟨B,join⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) A t
  obtain_dep ⟨s,single⟩ := KP.exists_singleton (ZF.modelsKP Z) b
  obtain_dep ⟨P,joinP⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) B s
  have tU : M.MemberSubset t U := transU b hbU t htb |> transU t
  have bP : M.mem b P := (joinP b).mpr (Or.inr ((single b).mpr rfl))
  have aP : M.MemberSubset A P := fun x hx => (joinP x).mpr (Or.inl ((join x).mpr (Or.inl hx)))
  have tP : M.MemberSubset t P := fun x hx => (joinP x).mpr (Or.inl ((join x).mpr (Or.inr hx)))
  have pU : M.MemberSubset P U := fun x hx => ((joinP x).mp hx).elim
    (fun h => ((join x).mp h).elim (hAU x) (tU x)) (fun h => (single x).mp h ▸ hbU)
  have pX : M.MemberSubset P X := fun x hx => ((joinP x).mp hx).elim
    (fun h => ((join x).mp h).elim (hAX x) (hit.1 x)) (fun h => (single x).mp h ▸ hbX)
  obtain_dep ⟨o,_,ho⟩ := hω.1.1
  obtain_dep ⟨k,kf,_⟩ := ZF.exists_constantFunction Z I (source := s) ho
  have smalls : M.CardinalLessOrEqual I s ω := ⟨k,kf,fun x y _ hx hy =>
    ((single x).mp (kf.input_mem_of_pairMember hx)).trans ((single y).mp (kf.input_mem_of_pairMember hy)).symm⟩
  have smallP := ZF.countable_union_two_l I Z hω
    (ZF.countable_union_two_l I Z hω smallA smallt join) smalls joinP
  obtain_dep ⟨Y,a,W,g,sy,ey,py,yx,hYN,hgN,gi,_,_,internal⟩ :=
    ch_target_hull_l hZFC hω regular above hH model sub elem hwX strong hUN target skolem hDX hFX pU pX smallP
  have hitY : Ch_hit_d b Y t := ⟨fun x hx => py x (tP x hx),hit.2.1,
    fun z hz x hx hxy => hit.2.2 z hz x hx (yx x hxy)⟩
  obtain_dep ⟨n,mn⟩ := strong.target
  have capture : Ch_capture_d E Y := ⟨b,hbE,py b bP,t,htb,hitY⟩
  let ρ : Env M 2 := ⟨Fin.cases Y (fun _ => E),fun _ => Y⟩
  have captureTruth := (ch_capture_sat_l ρ (.bound 1) .newest).mpr capture
  have truth := (rr_truth_mem_l I strong.transitive mn (ch_capture_m (d := 2) (.bound 1) .newest)
    (ch_capture_delta_l ..) (Fin.cases Y (fun _ => E))).mpr
      ⟨Fin.cases hYN (fun _ => hEN),captureTruth⟩
  exact_pack ⟨Y,a,W,g,sy,ey,fun x hx => py x (aP x hx),yx,hYN,hgN,gi,py b bP,hitY,internal,truth⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_2_CountableCaptureHull

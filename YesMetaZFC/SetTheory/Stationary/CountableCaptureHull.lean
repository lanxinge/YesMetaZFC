import YesMetaZFC.SetTheory.Stationary.CountableTargetHull
import YesMetaZFC.SetTheory.Notation.Predicate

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
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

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
  obtain ⟨B,join⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) A t
  obtain ⟨s,single⟩ := KP.exists_singleton (ZF.modelsKP Z) b
  obtain ⟨P,joinP⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) B s
  have tU : M.MemberSubset t U := transU b hbU t htb |> transU t
  have bP : M.mem b P := (joinP b).mpr (Or.inr ((single b).mpr rfl))
  have aP : M.MemberSubset A P := fun x hx => (joinP x).mpr (Or.inl ((join x).mpr (Or.inl hx)))
  have tP : M.MemberSubset t P := fun x hx => (joinP x).mpr (Or.inl ((join x).mpr (Or.inr hx)))
  have pU : M.MemberSubset P U := fun x hx => ((joinP x).mp hx).elim
    (fun h => ((join x).mp h).elim (hAU x) (tU x)) (fun h => (single x).mp h ▸ hbU)
  have pX : M.MemberSubset P X := fun x hx => ((joinP x).mp hx).elim
    (fun h => ((join x).mp h).elim (hAX x) (hit.1 x)) (fun h => (single x).mp h ▸ hbX)
  obtain ⟨o,_,ho⟩ := hω.1.1
  obtain ⟨k,kf,_⟩ := ZF.exists_constantFunction Z I (source := s) ho
  have smalls : M.CardinalLessOrEqual I s ω := ⟨k,kf,fun x y _ hx hy =>
    ((single x).mp (kf.input_mem_of_pairMember hx)).trans ((single y).mp (kf.input_mem_of_pairMember hy)).symm⟩
  have smallP := ZF.countable_union_two_l I Z hω
    (ZF.countable_union_two_l I Z hω smallA smallt join) smalls joinP
  obtain ⟨Y,a,W,g,sy,ey,py,yx,hYN,hgN,gi,_,_,internal⟩ :=
    ch_target_hull_l hZFC hω regular above hH model sub elem hwX strong hUN target skolem hDX hFX pU pX smallP
  have hitY : Ch_hit_d b Y t := ⟨fun x hx => py x (tP x hx),hit.2.1,
    fun z hz x hx hxy => hit.2.2 z hz x hx (yx x hxy)⟩
  obtain ⟨n,mn⟩ := strong.target
  have capture : Ch_capture_d E Y := ⟨b,hbE,py b bP,t,htb,hitY⟩
  let ρ : Env M 2 := ⟨Fin.cases Y (fun _ => E),fun _ => Y⟩
  have captureTruth := (ch_capture_sat_l ρ (.bound 1) .newest).mpr capture
  have truth := (rr_truth_mem_l I strong.transitive mn (ch_capture_m (d := 2) (.bound 1) .newest)
    (ch_capture_delta_l ..) (Fin.cases Y (fun _ => E))).mpr
      ⟨Fin.cases hYN (fun _ => hEN),captureTruth⟩
  exact ⟨Y,a,W,g,sy,ey,fun x hx => py x (aP x hx),yx,hYN,hgN,gi,py b bP,hitY,internal,truth⟩

end YesMetaZFC.SetTheory.Stationary

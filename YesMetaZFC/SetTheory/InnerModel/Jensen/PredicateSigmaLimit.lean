import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLiminf
import YesMetaZFC.Model.SetTheory.Internal.SigmaOneDirected
import YesMetaZFC.SetTheory.FinitaryDirected

/-! # 稳定极限的内部 Σ₁ 真值

收集真正的稳定初段载体。有限参数同时进入一个初段，存在见证再回到
一个更大的稳定初段；反向沿同一谓词迹传递真值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

theorem Ra_liminf_d.predicate_subset_l (Z : M.Models ZF) {θ F δ Y P : M.Domain}
    (h : Ra_liminf_d θ F δ Y P) : M.MemberSubset P Y := by
  intro x hx
  obtain_dep ⟨β, X, A, stable, hxA⟩ := (h.2.2.2 x).mp hx
  obtain_dep ⟨lt, hX, cut⟩ := (h.2.2.1 β X A).mp stable
  exact ja_value_mono_l (ZF.models_kpi_l Z) (h.1.transitive β lt) hX h.2.1 x (cut.1 x hxA).1

private set_predicate Ra_prior_level_d / ra_prior_level_m (P δ X) in M :=
  ⟪∃ β ∈ δ, Ja_value_d(P, β, X)⟫

/-- 合法内部有限参数给出同一个赋值图。极限中为真的 Σ₁ 公式恰在某个稳定初段中为真。 -/
theorem Ra_liminf_d.sigma1_l (Z : M.Models ZF) {θ F δ Y P ω a n G r m s u f : M.Domain}
    (h : Ra_liminf_d θ F δ Y P) (lim : M.IsLimitOrdinal δ) (hw : M.IsOmega ω)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n G r) (hm : M.mem m ω)
    (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s m Y) (hu : M.mem u Y)
    (hf : Senv_fill_d (kp_pair_l (ZF.modelsKP Z)) ω u m s f) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ c R, Spred_d I c Y P R ∧ (Satisfies_d I ω c a f ↔ ∃ β X A d S,
      Ra_stable_d θ F β X A ∧ M.mem u X ∧ M.IsSetFunctionFromTo I s m X ∧
      Spred_d I d X A S ∧ Satisfies_d I ω d a f) := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  obtain_dep ⟨c, R, hc⟩ := spred_exists_l I Z ⟨u, hu⟩ (h.predicate_subset_l Z)
  let φ : UnarySchema 2 := { code := closedₛ ra_prior_level_m (.bound 2) (.bound 1) .newest }
  let ρ : Env M 2 := ⟨fun i => [δ, P].get i, fun _ => Y⟩
  have sat X : φ.denote ρ X ↔ Ra_prior_level_d P δ X := by
    simp only [φ, schema_read, ra_prior_level_sat_l]; rfl
  obtain_dep ⟨D, hD⟩ := ZF.separation_exists_d Z φ ρ Y
  have fam X : M.mem X D ↔ ∃ β, M.mem β δ ∧ Ja_value_d P β X :=
    ((hD X).trans (and_congr_right fun _ => sat X)).trans ⟨And.right,
      fun ⟨β, hb, hX⟩ => ⟨ja_value_mem_l K hb hX h.2.1, β, hb, hX⟩⟩
  have union : M.IsUnionOf Y D := by
    intro x
    constructor
    · rintro hx
      obtain_dep ⟨β, hb, X, hX, hx⟩ := (ja_limit_l K lim h.2.1 x).mp hx
      exact ⟨X, (fam X).mpr ⟨β, hb, hX⟩, hx⟩
    · rintro ⟨X, hx, hmem⟩
      obtain_dep ⟨β, hb, hX⟩ := (fam X).mp hx
      exact (ja_limit_l K lim h.2.1 x).mpr ⟨β, hb, X, hX, hmem⟩
  have tr X (hx : M.mem X D) : M.TransitiveSet X := ((fam X).mp hx).elim fun _ h => ja_value_trans_l K h.2
  have dir X V (hx : M.mem X D) (hv : M.mem V D) :
      ∃ B, M.mem B D ∧ M.MemberSubset X B ∧ M.MemberSubset V B := by
    obtain_dep ⟨β, hb, hX⟩ := (fam X).mp hx
    obtain_dep ⟨γ, hg, hV⟩ := (fam V).mp hv
    rcases lim.1.compare_eq_l Z.1 hb hg with rfl | lt | lt
    · exact ⟨V, hv, ja_value_mono_l K (fun _ h => h) hX hV, fun _ h => h⟩
    · exact ⟨V, hv, ja_value_mono_l K ((lim.1.mem hg).transitive β lt) hX hV, fun _ h => h⟩
    · exact ⟨X, hx, fun _ h => h, ja_value_mono_l K ((lim.1.mem hb).transitive γ lt) hV hX⟩
  refine ⟨c, R, hc, ?_, ?_⟩
  · intro p
    obtain_dep ⟨V, hv, hVu⟩ := (union u).mp hu
    obtain_dep ⟨B, hb, sB⟩ := ZF.fc_directed_fseq_l I Z hw ⟨V, hv⟩ union dir m hm s hs
    obtain_dep ⟨W, hW, vw, bw⟩ := dir V B hv hb
    obtain_dep ⟨X, hx, wx, d, A, S, hd, cut, q⟩ := ha.reflect_l I Z hc union tr dir hW
      (hf.function_l I (sB.mono_target_l I bw) (vw u hVu)) p
    obtain_dep ⟨β, hβ, hX⟩ := (fam X).mp hx
    have hA : Ra_cut_d P X A := ra_cut_iff_l.mpr fun x =>
      ⟨fun ax => ⟨hd.2.1 x ax, (cut x (hd.2.1 x ax)).mp ax⟩, fun ⟨hx, px⟩ => (cut x hx).mpr px⟩
    exact ⟨β, X, A, d, S, (h.2.2.1 β X A).mpr ⟨hβ, hX, hA⟩,
      wx u (vw u hVu), sB.mono_target_l I (fun x hx => wx x (bw x hx)), hd, q⟩
  · rintro ⟨β, X, A, d, S, stable, huX, hsX, hd, q⟩
    obtain_dep ⟨hb, hX, cut⟩ := (h.2.2.1 β X A).mp stable
    exact ha.upward_l I Z hd hc (ja_value_trans_l K hX) (ja_value_mono_l K (lim.1.transitive β hb) hX h.2.1)
      (fun x hx => ((ra_cut_iff_l.mp cut) x).trans (and_iff_right hx)) (hf.function_l I hsX huX) q

end YesMetaZFC.SetTheory.InnerModel

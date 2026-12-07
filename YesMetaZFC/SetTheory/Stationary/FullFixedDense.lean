import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.FullyJonsson
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SourceProjection
import YesMetaZFC.SetTheory.Stationary.FullSupportDense

/-! # 上方全塔中大序数迹条件的实际稠密性

把旧条件的秩界与指定序数同时放到一个完全 Jónsson 基数 κ 以下，再用其大点集
加强原条件。可测高度和 Woodin 高度下都能取得这样的无界基数族。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 支撑为 Vκ，且每个点的 κ 迹与 κ 等势；κ 严格高于指定 β。 -/
set_predicate Ft_fixed_d / ft_fixed_m (m β b) in M using I :=
  ⟪∃ κ V,
    β ∈ κ ∧ κ ∈ m ∧ Formula.satisfies_isCardinal_iff(κ) ∧
    v_sat_l(κ, V) ∧ Formula.satisfies_isUnion_iff(V, b) ∧
    (∀ z, z ∈ b → ∃ q, Sp_inter_d(κ, z, q) ∧ Formula.satisfies_equinumerous_iff(q, κ))⟫

noncomputable def Ft_jonsson_d (ω m : M.Domain) : Prop :=
  ∀ β, M.mem β m → ∃ κ, M.mem β κ ∧ M.mem κ m ∧ FullyJonsson_d I ω κ

end YesMetaZFC.SetTheory.Stationary

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

theorem ft_jonsson_measurable_l {ω m : M.Domain} (hω : M.IsOmega ω) (hm : Measurable_d I m) :
    Ft_jonsson_d I ω m := by
  obtain_dep ⟨_, _, C, _, _, _, _, _, points, unbounded⟩ := measurable_fully_jonsson_reflect_l hZFC I hω hm
  intro β hβ
  obtain_dep ⟨κ, hκ, hβκ⟩ := unbounded β hβ
  exact ⟨κ,hβκ,(points κ).mp hκ⟩

theorem ft_jonsson_woodin_l {ω m : M.Domain} (hω : M.IsOmega ω) (hm : Woodin_d I m) :
    Ft_jonsson_d I ω m := by
  intro β hβ
  obtain_dep ⟨κ,hβκ,hκm,hκ⟩ := woodin_measurable_above_l I Z hm hβ
  exact ⟨κ,hβκ,hκm,measurable_fully_jonsson_l hZFC hω hκ⟩

/-- 取严格高于秩界的完全 Jónsson 点，构造保留原条件的平稳大迹。 -/
theorem ft_fixed_refine_l {m ω V β a : M.Domain} (hω : M.IsOmega ω)
    (limit : M.IsLimitOrdinal m) (cofinal : Ft_jonsson_d I ω m) (rank : V_d I m V) (hβ : M.mem β m)
    (ha : Ft_cond_d I ω V a) :
    ∃ b, Ft_cond_d I ω V b ∧ Ft_le_d (M := M) b a ∧ Ft_fixed_d I m β b := by
  obtain_dep ⟨haV, X, S, unionX, stationary⟩ := ha
  obtain_dep ⟨γ, W, hγ, rankW, haW⟩ := (ZF.v_limit_mem_l I Z rank limit.2.2 a).mp haV
  have upper : ∃ δ, M.mem δ m ∧ (β = δ ∨ M.mem β δ) ∧ (γ = δ ∨ M.mem γ δ) := by
    rcases limit.1.wellOrder.linear.compare β hβ γ hγ with eq | lt | gt
    · exact ⟨γ, hγ, .inl (Z.1.eq_of_same_members β γ eq), .inl rfl⟩
    · exact ⟨γ, hγ, .inr lt, .inl rfl⟩
    · exact ⟨β, hβ, .inl rfl, .inr gt⟩
  obtain_dep ⟨δ, hδ, hβδ, hγδ⟩ := upper
  obtain_dep ⟨κ, hδκ, hκm, jonsson⟩ := cofinal δ hδ
  have card := jonsson.2.2.1.isCardinal
  have hβκ : M.mem β κ := hβδ.elim (fun eq => eq.symm ▸ hδκ)
    (fun lt => card.1.transitive δ hδκ β lt)
  have hγκ : M.mem γ κ := hγδ.elim (fun eq => eq.symm ▸ hδκ)
    (fun lt => card.1.transitive δ hδκ γ lt)
  obtain_dep ⟨K, rankK⟩ := ZF.v_exists_l I Z card.1
  have haK := ZF.v_mono_l I Z rankW rankK (card.1.transitive γ hγκ) a haW
  obtain_dep ⟨T, b, large, positive⟩ := jonsson.2.2.2.2 K a X S rankK haK stationary
  have unionK := positive.union_l I Z hω
  have hKV := ZF.v_mem_l I Z rankK rank hκm
  obtain_dep ⟨Q, power⟩ := ZF.exists_powerSet Z K
  have hbV := v_subset_mem_l I rank (v_power_mem_l I rank limit hKV power)
    (fun z hz => (power z).mpr ((large z).mp hz).1)
  have hXK := ft_support_mem_l I Z rankK haK unionX
  refine_pack ⟨b, ⟨hbV, K, T, unionK, positive⟩,
    ⟨K, X, unionK, unionX, (v_transitive_l I rankK) X hXK, ?_⟩,
    κ, K, hβκ, hκm, card, rankK, unionK, ?_⟩
  · intro z hz
    obtain_dep ⟨_, t, q, trace, ht, _, _⟩ := (large z).mp hz
    exact ⟨t, ht, trace⟩
  · intro z hz
    obtain_dep ⟨_, _, q, _, _, trace, size⟩ := (large z).mp hz
    exact ⟨q, trace, size⟩

end YesMetaZFC.SetTheory.Stationary

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 大迹加强组成一张真实地面集合，包含与原条件的加强关系。 -/
theorem ft_fixed_set_l (hZF : M.Models ZF) (P m β a : M.Domain) : ∃ D,
    ∀ b, M.mem b D ↔ M.mem b P ∧ Ft_le_d (M := M) b a ∧
      Ft_fixed_d (kp_pair_l (ZF.modelsKP hZF)) m β b := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  let ρ : Env M 3 := ⟨Fin.cases a (Fin.cases β (fun _ => m)), fun _ => P⟩
  let φ : UnarySchema 3 := {
    code := closedₛ .conj (ft_le_m .newest (.bound 1))
      (ft_fixed_m (𝒞 := kpair_convention_l) (.bound 3) (.bound 2) .newest) }
  obtain_dep ⟨D, sep⟩ := ZF.separation_exists_d hZF φ ρ P
  refine ⟨D, fun b => (sep b).trans (and_congr_right fun _ => ?_)⟩
  simp only [schema_read, φ, Formula.satisfies_conj_iff, ft_le_sat_l, ft_fixed_sat_l I hZF.1]
  rfl

/-- 泛型实际命中大迹稠密集，给定旧条件与界后取得相应加强。 -/
theorem ft_generic_fixed_l (hZFC : M.Models ZFC) {m ω V P R β a : M.Domain}
    (hω : M.IsOmega ω) (limit : M.IsLimitOrdinal m)
    (cofinal : Ft_jonsson_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω m)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m V)
    (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
    (order : ∀ b c, Entry_d M b c R ↔ M.mem b P ∧ M.mem c P ∧ Ft_le_d (M := M) b c)
    {G : M.Domain → Prop} (generic : Generic_d M P R P G) (ha : G a) (hβ : M.mem β m) :
    ∃ b, G b ∧ Ft_le_d (M := M) b a ∧
      Ft_fixed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m β b := by
  let hZF := ZFC.models_zf_l hZFC
  obtain_dep ⟨D, read⟩ := ft_fixed_set_l hZF P m β a
  have dense : Dense_d M P R P (fun b => M.mem b D) a := by
    intro q hq
    obtain_dep ⟨b, hb, bq, fixed⟩ := ft_fixed_refine_l hZFC hω limit cofinal rank hβ ((carrier q).mp hq.1)
    have hbP := (carrier b).mpr hb
    have qa := ((order q a).mp hq.2.2).2.2
    exact ⟨b, ⟨hbP, fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) P (eq ▸ hbP),
      (order b q).mpr ⟨hbP, hq.1, bq⟩⟩,
      (read b).mpr ⟨hbP, ft_le_trans_l hZF.1 bq qa, fixed⟩⟩
  obtain_dep ⟨b, hb, hD⟩ := generic.meets a ha D dense
  exact ⟨b, hb, ((read b).mp hD).2⟩

end YesMetaZFC.SetTheory.Stationary

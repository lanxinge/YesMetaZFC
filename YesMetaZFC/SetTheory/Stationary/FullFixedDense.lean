import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.FullyJonsson
import YesMetaZFC.SetTheory.Stationary.FullSupportDense

/-! # 上方全塔中大序数迹条件的实际稠密性

从原可测性取得完全 Jónsson 点的真实无界集合。对任何旧条件，先把其秩界
和指定序数同时放到某个完全 Jónsson κ 以下，再用其大点集实际加强。条件的
秩、支撑、全部 κ 迹大小与泛型命中均在此证明；尚不把嵌入固定 κ 当作输入。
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

end YesMetaZFC.SetTheory.Stationary

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

/-- 原可测性直接产生指定条件以下、指定序数以上的大迹加强。 -/
theorem ft_fixed_refine_l {m ω V β a : M.Domain} (hω : M.IsOmega ω)
    (measurable : Measurable_d I m) (rank : V_d I m V) (hβ : M.mem β m)
    (ha : Ft_cond_d I ω V a) :
    ∃ b, Ft_cond_d I ω V b ∧ Ft_le_d (M := M) b a ∧ Ft_fixed_d I m β b := by
  obtain ⟨full, _, C, _, _, _, _, _, points, unbounded⟩ :=
    measurable_fully_jonsson_reflect_l hZFC I hω measurable
  have hm := full.2.2.1.isCardinal.1
  have limit := full.2.2.1.isLimitOrdinal
  obtain ⟨haV, X, S, unionX, stationary⟩ := ha
  obtain ⟨γ, W, hγ, rankW, haW⟩ := (ZF.v_limit_mem_l I Z rank limit.2.2 a).mp haV
  have upper : ∃ δ, M.mem δ m ∧ (β = δ ∨ M.mem β δ) ∧ (γ = δ ∨ M.mem γ δ) := by
    rcases hm.wellOrder.linear.compare β hβ γ hγ with eq | lt | gt
    · exact ⟨γ, hγ, .inl (Z.1.eq_of_same_members β γ eq), .inl rfl⟩
    · exact ⟨γ, hγ, .inr lt, .inl rfl⟩
    · exact ⟨β, hβ, .inl rfl, .inr gt⟩
  obtain ⟨δ, hδ, hβδ, hγδ⟩ := upper
  obtain ⟨κ, hκC, hδκ⟩ := unbounded δ hδ
  obtain ⟨hκm, jonsson⟩ := (points κ).mp hκC
  have card := jonsson.2.2.1.isCardinal
  have hβκ : M.mem β κ := hβδ.elim (fun eq => eq.symm ▸ hδκ)
    (fun lt => card.1.transitive δ hδκ β lt)
  have hγκ : M.mem γ κ := hγδ.elim (fun eq => eq.symm ▸ hδκ)
    (fun lt => card.1.transitive δ hδκ γ lt)
  obtain ⟨K, rankK⟩ := ZF.v_exists_l I Z card.1
  have haK := ZF.v_mono_l I Z rankW rankK (card.1.transitive γ hγκ) a haW
  obtain ⟨T, b, large, positive⟩ := jonsson.2.2.2.2 K a X S rankK haK stationary
  have unionK := positive.union_l I Z hω
  have hKV := ZF.v_mem_l I Z rankK rank hκm
  obtain ⟨Q, power⟩ := ZF.exists_powerSet Z K
  have hbV := v_subset_mem_l I rank (v_power_mem_l I rank limit hKV power)
    (fun z hz => (power z).mpr ((large z).mp hz).1)
  have hXK := ft_support_mem_l I Z rankK haK unionX
  refine ⟨b, ⟨hbV, K, T, unionK, positive⟩,
    ⟨K, X, unionK, unionX, (v_transitive_l I rankK) X hXK, ?_⟩,
    κ, K, hβκ, hκm, card, rankK, unionK, ?_⟩
  · intro z hz
    obtain ⟨_, t, q, trace, ht, _, _⟩ := (large z).mp hz
    exact ⟨t, ht, trace⟩
  · intro z hz
    obtain ⟨_, _, q, _, _, trace, size⟩ := (large z).mp hz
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
  obtain ⟨D, sep⟩ := ZF.separation_exists_d hZF φ ρ P
  refine ⟨D, fun b => (sep b).trans (and_congr_right fun _ => ?_)⟩
  simp only [schema_read, φ, Formula.satisfies_conj_iff, ft_le_sat_l, ft_fixed_sat_l I hZF.1]
  rfl

/-- 泛型实际命中大迹稠密集，给定旧条件与界后取得相应加强。 -/
theorem ft_generic_fixed_l (hZFC : M.Models ZFC) {m ω V P R β a : M.Domain}
    (hω : M.IsOmega ω) (measurable : Measurable_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m V)
    (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
    (order : ∀ b c, Entry_d M b c R ↔ M.mem b P ∧ M.mem c P ∧ Ft_le_d (M := M) b c)
    {G : M.Domain → Prop} (generic : Generic_d M P R P G) (ha : G a) (hβ : M.mem β m) :
    ∃ b, G b ∧ Ft_le_d (M := M) b a ∧
      Ft_fixed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m β b := by
  let hZF := ZFC.models_zf_l hZFC
  obtain ⟨D, read⟩ := ft_fixed_set_l hZF P m β a
  have dense : Dense_d M P R P (fun b => M.mem b D) a := by
    intro q hq
    obtain ⟨b, hb, bq, fixed⟩ := ft_fixed_refine_l hZFC hω measurable rank hβ ((carrier q).mp hq.1)
    have hbP := (carrier b).mpr hb
    have qa := ((order q a).mp hq.2.2).2.2
    exact ⟨b, ⟨hbP, fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) P (eq ▸ hbP),
      (order b q).mpr ⟨hbP, hq.1, bq⟩⟩,
      (read b).mpr ⟨hbP, ft_le_trans_l hZF.1 bq qa, fixed⟩⟩
  obtain ⟨b, hb, hD⟩ := generic.meets a ha D dense
  exact ⟨b, hb, ((read b).mp hD).2⟩

end YesMetaZFC.SetTheory.Stationary

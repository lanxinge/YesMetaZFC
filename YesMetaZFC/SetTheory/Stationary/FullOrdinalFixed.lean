import YesMetaZFC.SetTheory.Stationary.FullOrdinalSeed
import YesMetaZFC.SetTheory.Stationary.FullFixedDense

/-! # 大序数迹条件给出实际固定点

条件上每个 κ 迹与 κ 等势时，其真正序型逐点等于 κ。已经构造的序型代表
遂成为 κ 的常值代表；同一商对象同时是 J(κ) 和 κ 的规范低序数副本。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω δ V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω)
  (hV : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ V)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
local notation "N" => ft_structure_l Z order generic
include hω hV carrier order generic

theorem ft_trace_fixed_l {A Y κ : M.Domain} (hA : G A) (hY : M.IsUnionOf Y A)
    (hκ : M.IsCardinal I κ) (sub : M.MemberSubset κ Y)
    (traces : ∀ z, M.mem z A → ∃ X, Sp_inter_d κ z X ∧ M.Equinumerous I X κ)
    {q : (N).Domain} (image : Ft_image_d Z order generic κ q) :
    Ft_ordinal_d hZFC order generic κ q := by
  obtain ⟨t, hTA, graph, copy⟩ := ft_ordinal_rep_l hZFC hω hV carrier order generic hA hY hκ.1 sub
  have constant : Ft_const_d I κ t := by
    intro z hz
    obtain ⟨α, edge⟩ := (t.domain z).mp hz
    obtain ⟨_, X, cap, type⟩ := (graph z α).mp edge
    obtain ⟨Y', cap', size⟩ := traces z (hTA ▸ hz)
    cases cap'.unique_l Z.1 cap
    have eq := type.cardinal_l Z hκ (fun x hx => ((cap x).mp hx).2) size
    exact eq ▸ edge
  have imageT : Ft_image_d Z order generic κ (ft_class_l Z order generic t) := ⟨t, constant, rfl⟩
  exact (ft_image_eq_l Z order generic (fun _ hq => ft_generic_point_l Z carrier generic hq) imageT image).mpr rfl ▸ copy

/-- 实际大迹条件的固定点结论；稠密性证明不再承担任何额外语义假设。 -/
theorem ft_fixed_ordinal_l {m β b : M.Domain} (hb : G b) (fixed : Ft_fixed_d I m β b) :
    ∃ κ, M.mem β κ ∧ M.mem κ m ∧ ∀ q : (N).Domain,
      Ft_image_d Z order generic κ q → Ft_ordinal_d hZFC order generic κ q := by
  obtain ⟨κ, W, above, below, card, rank, union, traces⟩ := fixed
  exact ⟨κ, above, below, fun q image => ft_trace_fixed_l hZFC hω hV carrier order generic hb union card
    (ZF.v_ordinal_subset_l I Z rank) traces image⟩

end YesMetaZFC.SetTheory.Stationary

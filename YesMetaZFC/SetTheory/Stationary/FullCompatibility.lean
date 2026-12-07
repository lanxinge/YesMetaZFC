import YesMetaZFC.SetTheory.Stationary.FullSupportDense
import YesMetaZFC.SetTheory.Stationary.CountableWindow

/-! # 全塔预稠密性与秩窗口内的条件绝对性 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
section
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Ft_compatible_d / ft_compatible_m (ω V a b) in M using I :=
  ⟪∃ c, Ft_cond_d(ω, V, c) ∧ Ft_le_d(c, a) ∧ Ft_le_d(c, b)⟫

set_predicate Ft_predense_d / ft_predense_m (ω V D) in M using I :=
  ⟪∀ a, Ft_cond_d(ω, V, a) → ∃ b ∈ D, Ft_cond_d(ω, V, b) ∧ Ft_compatible_d(ω, V, a, b)⟫

/-- 实际全塔载体是预稠密性的直接实例。 -/
theorem ft_predense_carrier_l {ω V Q : M.Domain} (carrier : Ft_carrier_d I ω V Q) :
    Ft_predense_d I ω V Q := by
  intro a ha
  have ⟨_,_,_,u,_⟩ := ha
  exact_pack ⟨a,(carrier a).mpr ha,ha,a,ha,ft_le_refl_l u,ft_le_refl_l u⟩

end
variable {M : Structure.{u}} (hZF : M.Models ZF) {N : M.Domain}
  (trans : M.TransitiveSet N) (nn : Nonempty {x // M.mem x N})
  (native : (rt_model_l N nn).Models ZF)
local_alias "𝒩" => rt_model_l N nn
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
local_alias "J" => kp_pair_l (ZF.modelsKP native)
include hZF trans native

theorem ft_le_native_l (a b : (𝒩).Domain) : Ft_le_d (M := 𝒩) a b ↔ Ft_le_d (M := M) a.val b.val := by
  have cap (U z t : (𝒩).Domain) : Sp_inter_d U z t ↔ Sp_inter_d U.val z.val t.val := by
    let ρ : Env 𝒩 3 := ⟨Fin.cases t (Fin.cases z (fun _ => U)),fun _ => U⟩
    exact (sp_inter_sat_l ρ (.bound 2) (.bound 1) .newest).symm.trans
      (fj_inter_absolute_l trans nn ρ (.bound 2) (.bound 1) .newest)
  have unionMem (a : (𝒩).Domain) {U : M.Domain} (hu : M.IsUnionOf U a.val) : M.mem U N := by
    obtain_dep ⟨v,hv⟩ := KP.exists_union (ZF.modelsKP native) a
    exact ((rt_union_l trans nn v a).mp hv).eq hZF.1 hu ▸ v.property
  constructor
  · rintro ⟨X,Y,ux,uy,sub,all⟩
    refine_pack ⟨X.val,Y.val,(rt_union_l trans nn X a).mp ux,(rt_union_l trans nn Y b).mp uy,
      (rt_member_subset_l trans nn Y X).mp sub,fun z hz => ?_⟩
    obtain_dep ⟨t,ht,trace⟩ := all ⟨z,trans a.val a.property z hz⟩ hz
    exact ⟨t.val,ht,(cap Y _ t).mp trace⟩
  · rintro ⟨X,Y,ux,uy,sub,all⟩
    have hx := unionMem a ux
    have hy := unionMem b uy
    refine_pack ⟨⟨X,hx⟩,⟨Y,hy⟩,(rt_union_l trans nn _ a).mpr ux,(rt_union_l trans nn _ b).mpr uy,
      (rt_member_subset_l trans nn _ _).mpr sub,fun z hz => ?_⟩
    obtain_dep ⟨t,ht,trace⟩ := all z.val hz
    exact ⟨⟨t,trans b.val b.property t ht⟩,ht,(cap _ z _).mpr trace⟩

variable {ℓ V : M.Domain} (limit : M.IsLimitOrdinal ℓ)
  (rank : V_d (kp_pair_l (ZF.modelsKP hZF)) ℓ V) (cover : M.MemberSubset V N)
include limit rank cover

theorem ft_cond_native_l (w W a : (𝒩).Domain) (hω : M.IsOmega w.val)
    (hw : M.mem w.val V) (ha : M.mem a.val V) :
    Ft_cond_d J w W a ↔ Ft_cond_d I w.val W.val a.val := by
  have stationary (U S : (𝒩).Domain) (union : M.IsUnionOf U.val a.val) :
      Fs_stationary_d J w U S a ↔ Fs_stationary_d I w.val U.val S.val a.val := by
    let ρ : Env 𝒩 4 := ⟨Fin.cases a (Fin.cases S (Fin.cases U (fun _ => w))),fun _ => w⟩
    exact (fs_stationary_sat_l J native.1 ρ (.bound 3) (.bound 2) (.bound 1) .newest).symm.trans
      (cw_stationary_absolute_l hZF limit rank cover trans nn hω hw ρ (.bound 3) (.bound 2) (.bound 1) .newest rfl
        (ft_support_mem_l I hZF rank ha union))
  constructor
  · rintro ⟨haW,U,S,union,stat⟩
    have union' := (rt_union_l trans nn U a).mp union
    exact ⟨haW,U.val,S.val,union',(stationary U S union').mp stat⟩
  · rintro ⟨haW,U,S,union,stat⟩
    have hUV := ft_support_mem_l I hZF rank ha union
    have hSV := ZF.v_fseq_mem_l I hZF rank limit hω hw hUV stat.1
    exact ⟨haW,⟨U,cover U hUV⟩,⟨S,cover S hSV⟩,(rt_union_l trans nn _ a).mpr union,
      (stationary _ _ union).mpr stat⟩

end YesMetaZFC.SetTheory.Stationary

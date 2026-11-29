import YesMetaZFC.SetTheory.Stationary.CountableCompatibility
import YesMetaZFC.SetTheory.Stationary.CountableWindow

/-! # 低秩相容性与实际共同加强的绝对性

完整条件判据由支撑的真实秩界和 club 量词覆盖读取；加强序只涉及已有集合的成员。
共同加强属于指定低秩塔，因而其存在性也能双向运输。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF) {N : M.Domain}
  (trans : M.TransitiveSet N) (nn : Nonempty {x // M.mem x N})
  (native : (rt_model_l N nn).Models ZF)
local notation "𝒩" => rt_model_l N nn
local notation "I" => kp_pair_l (ZF.modelsKP hZF)
local notation "J" => kp_pair_l (ZF.modelsKP native)
include hZF trans native

theorem ct_le_native_l (a b : (𝒩).Domain) : Ft_le_d (M := 𝒩) a b ↔ Ft_le_d (M := M) a.val b.val := by
  have cap (U z t : (𝒩).Domain) : Sp_inter_d U z t ↔ Sp_inter_d U.val z.val t.val := by
    let ρ : Env 𝒩 3 := ⟨Fin.cases t (Fin.cases z (fun _ => U)),fun _ => U⟩
    exact (sp_inter_sat_l ρ (.bound 2) (.bound 1) .newest).symm.trans
      (fj_inter_absolute_l trans nn ρ (.bound 2) (.bound 1) .newest)
  have unionMem (a : (𝒩).Domain) {U : M.Domain} (hu : M.IsUnionOf U a.val) : M.mem U N := by
    obtain ⟨v,hv⟩ := KP.exists_union (ZF.modelsKP native) a
    exact ((rt_union_l trans nn v a).mp hv).eq hZF.1 hu ▸ v.property
  constructor
  · rintro ⟨X,Y,ux,uy,sub,all⟩
    refine ⟨X.val,Y.val,(rt_union_l trans nn X a).mp ux,(rt_union_l trans nn Y b).mp uy,
      (rt_member_subset_l trans nn Y X).mp sub,fun z hz => ?_⟩
    obtain ⟨t,ht,trace⟩ := all ⟨z,trans a.val a.property z hz⟩ hz
    exact ⟨t.val,ht,(cap Y _ t).mp trace⟩
  · rintro ⟨X,Y,ux,uy,sub,all⟩
    have hx := unionMem a ux
    have hy := unionMem b uy
    refine ⟨⟨X,hx⟩,⟨Y,hy⟩,(rt_union_l trans nn _ a).mpr ux,(rt_union_l trans nn _ b).mpr uy,
      (rt_member_subset_l trans nn _ _).mpr sub,fun z hz => ?_⟩
    obtain ⟨t,ht,trace⟩ := all z.val hz
    exact ⟨⟨t,trans b.val b.property t ht⟩,ht,(cap _ z _).mpr trace⟩

variable {ℓ V : M.Domain} (limit : M.IsLimitOrdinal ℓ)
  (rank : V_d (kp_pair_l (ZF.modelsKP hZF)) ℓ V) (cover : M.MemberSubset V N)
include limit rank cover

theorem ct_cond_native_l (w W a : (𝒩).Domain) (hω : M.IsOmega w.val)
    (hw : M.mem w.val V) (ha : M.mem a.val V) :
    Ct_cond_d J w W a ↔ Ct_cond_d I w.val W.val a.val := by
  have count (z : (𝒩).Domain) (hz : M.mem z.val a.val) :
      (𝒩).CardinalLessOrEqual J z w ↔ M.CardinalLessOrEqual I z.val w.val := by
    let ρ : Env 𝒩 2 := ⟨Fin.cases z (fun _ => w),fun _ => w⟩
    exact (Formula.satisfies_cardinalLessOrEqual_iff J native.1 ρ .newest (.bound 1)).symm.trans
      (cw_countable_absolute_l hZF limit rank cover trans nn ρ .newest (.bound 1)
        (v_transitive_l I rank a.val ha z.val hz) hw)
  have stationary (U S : (𝒩).Domain) (union : M.IsUnionOf U.val a.val) :
      Fs_stationary_d J w U S a ↔ Fs_stationary_d I w.val U.val S.val a.val := by
    let ρ : Env 𝒩 4 := ⟨Fin.cases a (Fin.cases S (Fin.cases U (fun _ => w))),fun _ => w⟩
    exact (fs_stationary_sat_l J native.1 ρ (.bound 3) (.bound 2) (.bound 1) .newest).symm.trans
      (cw_stationary_absolute_l hZF limit rank cover trans nn hω hw ρ (.bound 3) (.bound 2) (.bound 1) .newest rfl
        (ft_support_rank_l I hZF rank ha union))
  constructor
  · rintro ⟨⟨haW,U,S,union,stat⟩,small⟩
    have union' := (rt_union_l trans nn U a).mp union
    exact ⟨⟨haW,U.val,S.val,union',(stationary U S union').mp stat⟩,fun z hz =>
      (count ⟨z,trans a.val a.property z hz⟩ hz).mp (small _ hz)⟩
  · rintro ⟨⟨haW,U,S,union,stat⟩,small⟩
    have hUV := ft_support_rank_l I hZF rank ha union
    have hSV := ZF.v_fseq_mem_l I hZF rank limit hω hw hUV stat.1
    exact ⟨⟨haW,⟨U,cover U hUV⟩,⟨S,cover S hSV⟩,(rt_union_l trans nn _ a).mpr union,
      (stationary _ _ union).mpr stat⟩,fun z hz => (count z hz).mpr (small z.val hz)⟩

/-- 对任意给定低秩塔，目标的相容性见证就是背景中的真实共同加强。 -/
theorem ct_compatible_native_l (w W a b : (𝒩).Domain) (hω : M.IsOmega w.val)
    (hw : M.mem w.val V) (hW : M.mem W.val V) :
    Ct_compatible_d J w W a b ↔ Ct_compatible_d I w.val W.val a.val b.val := by
  constructor
  · rintro ⟨c,hc,ca,cb⟩
    exact ⟨c.val,(ct_cond_native_l hZF trans nn native limit rank cover w W c hω hw
      (v_transitive_l I rank W.val hW c.val hc.1.1)).mp hc,
      (ct_le_native_l hZF trans nn native c a).mp ca,(ct_le_native_l hZF trans nn native c b).mp cb⟩
  · rintro ⟨c,hc,ca,cb⟩
    have hcV := v_transitive_l I rank W.val hW c hc.1.1
    exact ⟨⟨c,cover c hcV⟩,(ct_cond_native_l hZF trans nn native limit rank cover w W _ hω hw hcV).mpr hc,
      (ct_le_native_l hZF trans nn native _ a).mpr ca,(ct_le_native_l hZF trans nn native _ b).mpr cb⟩

end YesMetaZFC.SetTheory.Stationary

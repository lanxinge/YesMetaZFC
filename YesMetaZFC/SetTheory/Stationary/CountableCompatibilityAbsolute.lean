import YesMetaZFC.SetTheory.Stationary.CountableCompatibility
import YesMetaZFC.SetTheory.Stationary.FullCompatibility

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
  have full := ft_cond_native_l hZF trans nn native limit rank cover w W a hω hw ha
  exact and_congr full ⟨fun h z hz => (count ⟨z,trans a.val a.property z hz⟩ hz).mp (h _ hz),
    fun h z hz => (count z hz).mpr (h z.val hz)⟩

/-- 对任意给定低秩塔，目标的相容性见证就是背景中的真实共同加强。 -/
theorem ct_compatible_native_l (w W a b : (𝒩).Domain) (hω : M.IsOmega w.val)
    (hw : M.mem w.val V) (hW : M.mem W.val V) :
    Ct_compatible_d J w W a b ↔ Ct_compatible_d I w.val W.val a.val b.val := by
  constructor
  · rintro ⟨c,hc,ca,cb⟩
    exact ⟨c.val,(ct_cond_native_l hZF trans nn native limit rank cover w W c hω hw
      (v_transitive_l I rank W.val hW c.val hc.1.1)).mp hc,
      (ft_le_native_l hZF trans nn native c a).mp ca,(ft_le_native_l hZF trans nn native c b).mp cb⟩
  · rintro ⟨c,hc,ca,cb⟩
    have hcV := v_transitive_l I rank W.val hW c hc.1.1
    exact ⟨⟨c,cover c hcV⟩,(ct_cond_native_l hZF trans nn native limit rank cover w W _ hω hw hcV).mpr hc,
      (ft_le_native_l hZF trans nn native _ a).mpr ca,(ft_le_native_l hZF trans nn native _ b).mpr cb⟩

end YesMetaZFC.SetTheory.Stationary

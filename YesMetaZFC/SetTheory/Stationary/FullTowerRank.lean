import YesMetaZFC.SetTheory.Stationary.FullTower
import YesMetaZFC.SetTheory.CumulativeClosure

/-! # 秩截断全塔的真实条件及平稳加强

任意极限秩层都给出非空全塔；这里不消耗可测性。可测性只应在后续固定点
与良基片段的证明中使用。平稳子条件保留同一支撑，其秩界由真实子集封闭给出。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 任意 X∈Vδ 的完整幂集都是全塔的真实条件。 -/
theorem ft_power_condition_l (hZF : M.Models ZF) {ω δ V X}
    (hω : M.IsOmega ω) (hδ : M.IsLimitOrdinal δ) (hV : V_d I δ V) (hX : M.mem X V) :
    ∃ A, M.IsPowerSetOf A X ∧ Ft_cond_d I ω V A := by
  obtain_dep ⟨S, A, power, stationary⟩ := fs_all_exists_l I hZF hω X
  exact_pack ⟨A, power, v_power_mem_l I hV hδ hX power,
    X, S, stationary.union_l I hZF hω, stationary⟩

/-- 平稳子集以同一并支撑成为加强；无额外投影或正规性假设。 -/
theorem ft_stationary_refine_l (hZF : M.Models ZF) {ω δ V A T X S}
    (hω : M.IsOmega ω) (hV : V_d I δ V) (hA : Ft_cond_d I ω V A)
    (union : M.IsUnionOf X A) (sub : M.MemberSubset T A)
    (stationary : Fs_stationary_d I ω X S T) :
    Ft_cond_d I ω V T ∧ Ft_le_d (M := M) T A := by
  have hT := stationary.union_l I hZF hω
  refine_pack ⟨⟨v_subset_mem_l I hV hA.1 sub, X, S, hT, stationary⟩,
    X, X, hT, union, fun _ h => h, ?_⟩
  intro z hz
  exact ⟨z, sub z hz, fun x => ⟨fun hx => ⟨hx, stationary.2.1 z hz x hx⟩, And.left⟩⟩

omit I in
/-- 实际极限秩层中的全塔非空，并携带已构造的内部加强序。 -/
theorem ft_rank_exists_l (hZF : M.Models ZF) {ω δ V}
    (hω : M.IsOmega ω) (hδ : M.IsLimitOrdinal δ)
    (hV : V_d (kp_pair_l (ZF.modelsKP hZF)) δ V) : ∃ P R,
    Ft_carrier_d (kp_pair_l (ZF.modelsKP hZF)) ω V P ∧
    (∀ a b, YesMetaZFC.Model.Forcing.Internal.Entry_d M a b R ↔
      M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b) ∧
    YesMetaZFC.Model.Forcing.Internal.Cond_order_d M P R P ∧
    (∃ a, M.mem a P) := by
  obtain_dep ⟨P, R, carrier, order, valid, _⟩ := ft_exists_l hZF ω V
  obtain ⟨α, hα⟩ := hδ.2.1
  have ha := ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP hZF)) hZF hV hα
  obtain_dep ⟨A, _, condition⟩ := ft_power_condition_l (kp_pair_l (ZF.modelsKP hZF)) hZF hω hδ hV ha
  exact_pack ⟨P, R, carrier, order, valid, A, (carrier A).mpr condition⟩

end YesMetaZFC.SetTheory.Stationary

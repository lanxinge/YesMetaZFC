import YesMetaZFC.SetTheory.Stationary.FullTowerRank
import YesMetaZFC.SetTheory.Stationary.FullFine

/-! # 全塔泛型实际命中的单点细锥

每个旧条件的加强都能在同一支撑上取实际平稳细锥。将这些加强分离为内部
稠密集，再由原泛型命中；所得精细性不是预先添加的超滤字段。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 指定点属于旧支撑时，每个加强都有包含该点的实际平稳子条件。 -/
theoremₛ ft_fine_refine_l (hZF : M.Models ZF) {ω δ V A X x q}
    (hω : M.IsOmega ω) (hV : V_d I δ V) (hX : M.IsUnionOf X A) (hx : M.mem x X)
    (hq : Ft_cond_d I ω V q) (below : Ft_le_d (M := M) q A) :
    ∃ T, Ft_cond_d I ω V T ∧ M.MemberSubset T q ∧ Ft_le_d (M := M) T q ∧
      ∀ z, M.mem z T → M.mem x z := by
  obtain_dep ⟨hqV, Y, S, hY, stationary⟩ := hq
  obtain ⟨sub, _⟩ := ft_le_read_l hZF.1 hY hX below
  obtain_dep ⟨T, hT, fine⟩ := fs_fine_l I hZF hω stationary (sub x hx)
  have subT : M.MemberSubset T q := fun z hz => ((fine z).mp hz).1
  obtain ⟨condition, belowT⟩ := ft_stationary_refine_l I hZF hω hV
    ⟨hqV, Y, S, hY, stationary⟩ hY subT hT
  exact ⟨T, condition, subT, belowT, fun z hz => ((fine z).mp hz).2⟩

omit I in
/-- 单点细锥加强组成一个实际内部集合。 -/
theoremₛ ft_fine_set_l (hZF) (P A x : M.Domain) : ∃ D,
    ∀ T, M.mem T D ↔ M.mem T P ∧ Ft_le_d (M := M) T A ∧ ∀ z, M.mem z T → M.mem x z := by
  obtainₛ D, sep := ⟪T ∈ P | Ft_le_d(T, A) ∧ ∀ y ∈ T, x ∈ y⟫
  exact ⟨D, sep⟩

omit I in
/-- 细锥加强只需载体对原条件的同支撑平稳子集封闭。 -/
theoremₛ ft_generic_fine_l (hZF) {ω δ V P R A X x}
    (hω) (hV : V_d (kp_pair_l (ZF.modelsKP hZF)) δ V)
    (carrier : Ft_refines_d (kp_pair_l (ZF.modelsKP hZF)) ω V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    {G} (generic : Generic_d M P R P G) (hA : G A)
    (hX hx) :
    ∃ T, G T ∧ Ft_le_d (M := M) T A ∧ ∀ z, M.mem z T → M.mem x z := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain ⟨D, read⟩ := ft_fine_set_l hZF P A x
  have dense : Dense_d M P R P (fun T => M.mem T D) A := by
    intro q hq
    have qA := ((order q A).mp hq.2.2).2.2
    obtain_dep ⟨T, hT, sub, below, fine⟩ := ft_fine_refine_l I hZF hω hV hX hx (carrier.valid q hq.1) qA
    have hTP := carrier.subset q T hq.1 sub hT
    exact ⟨T, ⟨hTP, fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) P (eq ▸ hTP),
      (order T q).mpr ⟨hTP, hq.1, below⟩⟩,
      (read T).mpr ⟨hTP, ft_le_trans_l hZF.1 below qA, fine⟩⟩
  obtain_dep ⟨T, hT, hTD⟩ := generic.meets A hA D dense
  exact ⟨T, hT, ((read T).mp hTD).2⟩

end YesMetaZFC.SetTheory.Stationary

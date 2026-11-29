import YesMetaZFC.SetTheory.Pmax.Hull.WeakGround
import YesMetaZFC.SetTheory.Ideal.PartitionSequence

/-! # 实际遗传坍塌中的 Jech–Prikry 分割列 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel Ideal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 在扩壳给出的传递坍塌中实际构造整列细化分割。幂集、分离和序数枚举都沿原坍塌取得。 -/
theorem mh_collapse_part_seq_l {ω θ K c R N d S j : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (strong : M.IsStrongLimitCardinal I θ)
    (hK : H_d I θ K) (dst : Smem_d I c K R) (src : Smem_d I d N S) (tr : M.TransitiveSet N)
    (map : Smap_d I ω d c N K j) :
    let L := smdl_structure_l I (R := S) src.1.2.1
    let kp := mh_collapse_kp_l CM hw lim wθ hK dst src tr map
    ∀ {w D J B Q P H : L.Domain}, L.IsOmega w → L.IsPowerSetOf P Q → Id_pos_carrier_d D J Q → L.mem B Q →
      L.IsSetFunctionFromTo (kp_pair_l kp) H w P →
      (∀ n E, L.mem n w → Rd_entry_d n E H → ∀ a, L.mem a Q → L.MemberSubset a B →
        ∃ b, L.mem b E ∧ L.MemberSubset b a) →
      ∃ F, Id_part_seq_d w D J B F ∧
        ∀ n W E, L.mem n w → Rd_entry_d n W F → Rd_entry_d n E H → L.MemberSubset W E := by
  dsimp only
  intro w D J B Q P H wL hP hQ hB fn dense
  let kp := mh_collapse_kp_l CM hw lim wθ hK dst src tr map
  have weak := mh_collapse_weak_ground_l CM hw lim wθ strong hK dst src tr map
  exact id_part_seq_of_dense_l kp weak.sep weak.power weak.enum wL hP hQ hB fn dense

end YesMetaZFC.SetTheory.Pmax

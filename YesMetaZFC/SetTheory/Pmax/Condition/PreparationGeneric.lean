import YesMetaZFC.SetTheory.Pmax.Condition.SeedGeneric
import YesMetaZFC.SetTheory.Pmax.Hull.HereditaryCollapse

/-! # 遗传小壳和外壳共用同一个实际准备泛型 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

/-- 外壳全局稠密集都是准备偏序的子集，沿实际回嵌回到小壳。
    因此枚举小壳产生的原滤子已经对外壳泛型。 -/
theorem co_preparation_generic_l {ω χ H d S N c R j C a b P Q T p : M.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (lim : M.IsLimitOrdinal χ) (hC : H_d I χ C)
    (outer : Smem_d I d H S) (trH : M.TransitiveSet H)
    (src : Smem_d I c N R) (trN : M.TransitiveSet N) (map : Smap_d I ω c d N H j)
    (aC : Rd_entry_d a C j) (small : Smem_d I b a P) (tra : M.TransitiveSet a)
    (ka : (smdl_structure_l I (R := P) small.1.2.1).Models KP)
    (kN : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (count : M.CardinalLessOrEqual I a ω) (qa : M.mem Q a) (ta : M.mem T a)
    (O : Cond_order_d M Q T Q) (pq : M.mem p Q) :
    let qN := trN a (map.1.1.input_mem_of_pairMember aC) Q qa
    let tN := trN a (map.1.1.input_mem_of_pairMember aC) T ta
    ∃ U, M.mem p U ∧ Gset_d Q T Q a U ∧
      Generic_d (smdl_structure_l I (R := P) small.1.2.1) ⟨Q,qa⟩ ⟨T,ta⟩ ⟨Q,qa⟩ (fun x => M.mem x.val U) ∧
      Generic_d (smdl_structure_l I (R := R) src.1.2.1) ⟨Q,qN⟩ ⟨T,tN⟩ ⟨Q,qN⟩ (fun x => M.mem x.val U) := by
  dsimp only
  have subsets := mh_hereditary_subsets_l Z hw lim hC outer trH src trN map aC Q qa
  obtain ⟨U,pu,g,gs⟩ := co_seed_generic_l Z hw dc tra small ka count qa ta O pq
  let L := smdl_structure_l I (R := R) src.1.2.1
  let e : L.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I src trN
  have ord := co_cond_order_native_l Z trN src kN (trN a (map.1.1.input_mem_of_pairMember aC) Q qa)
    (trN a (map.1.1.input_mem_of_pairMember aC) T ta) (trN a (map.1.1.input_mem_of_pairMember aC) Q qa) O
  exact ⟨U,pu,g,gs,Gset_d.ground_global_kp_l Z.1 e ei full kN ord (fun D dense =>
    subsets D.val D.property (fun x hx => (image_global_dense_kp_l Z.1 e ei full kN dense).1 x hx |>.1)) g⟩

end YesMetaZFC.SetTheory.Pmax

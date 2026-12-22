import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight

/-! # 有界嵌入保持序数截面 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (k : M.Models KP) {X Y j U V a b : M.Domain}

variable (l : M.Models KP) in
set_predicate Ra_height_part_d / ra_height_part_m (a U) in M using l :=
  ⟪(∀ x ∈ a, x ∈ U ∧ KP.ord0_sat_l(x)) ∧ (∀ x ∈ U, KP.ord0_sat_l(x) → x ∈ a)⟫

theoremₛ ra_height_part_delta_l {n} (a U : Term n) : (ra_height_part_m a U).IsDelta0 :=
  .conj (.forallMem _ (.conj (.mem ..) (KP.ord0_delta_l ..)))
    (.forallMem _ (.imp (KP.ord0_delta_l ..) (.mem ..)))

theoremₛ ra_height_part_iff_l : Ra_height_part_d a U ↔ Ra_height_d a U :=
  ⟨fun q x => ⟨q.1 x,fun h => q.2 x h.1 h.2⟩,
    fun h => ⟨fun x => (h x).mp,fun x hx o => (h x).mpr ⟨hx,o⟩⟩⟩

theoremₛ Ra_delta_map_d.height_l (emb : Ra_delta_map_d k X Y j)
    (ab : Rd_entry_d a b j) (uv : Rd_entry_d U V j) (ht : Ra_height_d a U) : Ra_height_d b V := by
  have p : Ra_height_part_d a U := ra_height_part_iff_l.mpr ht
  have q : Ra_height_part_d b V := by
    transferₛ from p via emb.delta using [ab,uv,k,ra_height_part_delta_l] reading ra_height_part_sat_l
  exact ra_height_part_iff_l.mp q

end YesMetaZFC.SetTheory.InnerModel

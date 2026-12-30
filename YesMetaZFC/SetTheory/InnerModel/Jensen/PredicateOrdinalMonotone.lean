import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalImage
import YesMetaZFC.SetTheory.MembershipInduction

/-! # 有界初等图在序数上不降 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {X j : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 只需传递源和序数、隶属的保持性。 -/
theoremₛ Ra_delta_map_d.ordinal_le_l {a b Y} (f : Ra_delta_map_d k X Y j)
    (tx : M.TransitiveSet X) (ab : Rd_entry_d a b j) (oa : M.IsOrdinal a) : M.MemberSubset a b := by
  let φ : UnarySchema 1 := ⟨closedₛ .imp (KP.ord0_m .newest) (.forallE
    (.imp (rd_entry0_m (.bound 1) .newest (.bound 2)) (Formula.subset (.bound 1) .newest)))⟩
  let ρ : Env M 1 := ⟨fun _ => j,fun _ => j⟩
  have read x : φ.denote ρ x ↔ M.IsOrdinal x → ∀ y, Rd_entry_d x y j → M.MemberSubset x y := by
    simp only [φ,schema_eval,Formula.satisfies_imp_iff,KP.ord0_sat_l k,
      Formula.satisfies_forall_iff,rd_entry0_sat_l Z.1,Formula.satisfies_subset_iff]
    rfl
  apply (read a).mp (ZF.mem_ind_l M Z I φ ρ ?_ a) oa b ab
  intro x ih
  apply (read x).mpr
  intro ox y xy z zx
  haveₛ⟨w,_,zw⟩ := f.inject.1.2.2 z (tx x (f.inject.1.input_mem_of_pairMember xy) z zx)
  have oy : M.IsOrdinal y := by transferₛ from ox via f.delta using [xy] reading KP.ord0_sat_l
  have wy : M.mem w y := by transferₛ from zx via f.delta using [zw,xy] reading Formula.satisfies_mem_iff
  exact KP.ordinal_mem_transitive_of_subset_l k (ox.mem zx) (oy.mem wy)
    ((read z).mp (ih z zx) (ox.mem zx) _ zw) oy.transitive wy

end YesMetaZFC.SetTheory.InnerModel

import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalImage

/-! # 有界初等图值域中的传递集
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X Y f x y z D v w U K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 一个传递集合若包含在有界初等图的值域中，便逐点固定。
取最小的不动性反例，比较原像和它的全部成员。 -/
theoremₛ Ra_delta_map_d.fixed_range_l
    (map : Ra_delta_map_d k X Y f) (tx : M.TransitiveSet X) (tu : M.TransitiveSet U)
    (cover : ∀ z, M.mem z U → ∃ x, Rd_entry_d x z f) :
    ∀ z, M.mem z U → Rd_entry_d z z f := by
  obtainₛ D,read := ⟪z ∈ U | ¬ rd_entry0_sat_l(z,z,f)⟫
  intro z zu
  apply Classical.byContradiction
  intro no
  haveₛ⟨y,yd,least⟩ := KP.mem_minimal_exists_d k ⟨z,(read z).mpr ⟨zu,no⟩⟩
  obtain ⟨yu,miss⟩ := (read y).mp yd
  have fixed w (wy : M.mem w y) : Rd_entry_d w w f :=
    Classical.byContradiction fun bad => least w ((read _).mpr ⟨tu _ yu _ wy,bad⟩) wy
  haveₛ⟨x,xy⟩ := cover y yu
  have inside := tx _ (map.inject.1.input_mem_of_pairMember xy)
  have mem {v w} (vw : Rd_entry_d v w f) : M.mem v x ↔ M.mem w y := by
    transferₛ via map.delta using [vw,xy] reading Formula.satisfies_mem_iff
  have eq : x = y := by
    refine Z.1.eq_of_same_members _ _ fun v => ⟨fun vx => ?_,fun vy => (mem (fixed v vy)).mpr vy⟩
    haveₛ⟨w,_,vw⟩ := map.inject.1.2.2 _ (inside _ vx)
    have wy := (mem vw).mp vx
    exact (map.inject.2 _ _ _ vw (fixed _ wy)).symm ▸ wy
  exact miss (eq ▸ xy)

end YesMetaZFC.SetTheory.InnerModel

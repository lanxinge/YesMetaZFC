import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftTrace
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedRigidity
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedSingleton

/-! # 由支撑确定实际边的唯一移位 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j d f i x a b V F u L s U π z τ : M.Domain}
variable {v y n δ : M.Domain}
variable {F' L' j' τ' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (src : Eg_edge_d k ω X U j d L F)
    (map : M.IsSetFunctionFromTo I π X Y) (vert : Ra_delta_map_d k U V τ)
    (sq : ∀ x u y v, Rd_entry_d x u j → Rd_entry_d x y π → Rd_entry_d u v τ → Rd_entry_d y v j')
include Z hw src vert

/-- 每个坐标均由单点支撑读出。只需支撑界以下的点在 U 中，
界本身不必是 U 的元素。 -/
theoremₛ Eg_edge_d.seed_point_l (inj : Co_inj0_d L L' s)
    (seed : ∀ n a b, M.mem n ω → Co_inj0_d n L a → Cp0_d n L L' a s b → Rd_entry_d a b τ)
    (il : M.mem i L) (iy : Rd_entry_d i y s) : Rd_entry_d i y τ := by
  haveₛ⟨z,zero,zw⟩ := hw.1.1
  haveₛ⟨n,su,nw⟩ := hw.1.2 _ zw
  haveₛ⟨a,ha,zi⟩ := eg_single_support_l Z zero su il
  haveₛ⟨b,ab⟩ := cp0_exists_l k ha.1 inj.1
  have key := seed n a b nw ha ab
  have zz := vert.natural_l Z hw src.target zw (src.hull.closed.naturals_l Z hw (src.hull.low _ il) _ zw)
  haveₛ⟨v,_,iv⟩ := vert.inject.1.2.2 i (src.hull.low _ il)
  have zv : Rd_entry_d z v b := by
    transferₛ from zi via vert.delta using [zz,iv,key,rd_entry0_delta_l] reading rd_entry0_sat_l
  have zy := (ab.value_l ha.1 inj.1 zi).mpr iy
  exact (fn0_function_l k ab.1).1.2 _ _ _ zv zy ▸ iv

include map sq in
/-- 由方块和支撑限制唯一确定上方的图。交换律给出 j(f) 上的像，
单点支撑给出每个坐标，有限支撑生成性再决定其余所有值。 -/
theoremₛ Eg_edge_d.shift_unique_l (inj : Co_inj0_d L L' s) (res : M.IsRestrictionOf I s τ L)
    (other : Ra_delta_map_d k U V τ')
    (diag : ∀ x y u v, Rd_entry_d x y π → Rd_entry_d x u j → Rd_entry_d y v j' → Rd_entry_d u v τ')
    (seed : ∀ n a b, M.mem n ω → Co_inj0_d n L a → Cp0_d n L L' a s b → Rd_entry_d a b τ') :
    τ = τ' := by
  apply src.hull.rigidity_l Z hw src.target src.map vert other
  · intro x u v xu uv
    haveₛ⟨y,_,xy⟩ := map.2.2 _ (src.map.inject.1.input_mem_of_pairMember xu)
    exact diag x y u v xy xu (sq x u y v xu xy uv)
  intro i y il iy
  exact src.seed_point_l Z hw other inj seed il ((res.2 _ _).mpr ⟨il,iy⟩)

end YesMetaZFC.SetTheory.LargeCardinal

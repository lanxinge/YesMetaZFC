import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreOperations
import YesMetaZFC.Model.SetTheory.LevyReflection.SmallImage

/-! # 对固定指标集的逆坍塌拉回下降关系

只需两个函数在同一张图中有原像。用于比较两项的关系表本身不必在图的值域中。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ α β B j R f g F G : M.Domain} {Φ : List Lr_formula} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
variable (hw : M.IsOmega ω) (m : Lr_map_d k ω B j Φ)
include hw m

theoremₛ dj_ordinal_preimage_l (ba : Rd_entry_d β α j) (oa : M.IsOrdinal α) :
    β = α ∨ M.mem β α := by
  obtain_dep ⟨_,_,_,_,_,tr,src,dst,map,_⟩ := m.graph
  have ord := m.delta_l Z hw (KP.ord0_m (.newest : Term 1)) (by simp -implicitDefEqProofs)
    (KP.ord0_delta_l ..) ⟨fun _ => β,fun _ => β⟩ ⟨fun _ => α,fun _ => α⟩ (fun _ => ba)
  have ob : M.IsOrdinal β := (KP.ord0_sat_l k ..).mp (ord.mpr ((KP.ord0_sat_l k ..).mpr oa))
  rcases KP.ordinal_trichotomy_l k ob oa with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  · exact (KP.mem_irrefl_d k α (map.ordinal_le_l Z hw m.trans tr src dst ba ob α gt)).elim

theoremₛ dj_order_preimage_l (fix : ∀ i, M.mem i κ → Rd_entry_d i i j)
    (ba : Rd_entry_d β α j) (kk : Rd_entry_d κ κ j) (ff : Rd_entry_d f F j) (gg : Rd_entry_d g G j)
    (fn : Fn0_d κ α F) (gn : Fn0_d κ α G)
    (lt : ∀ u, M.mem u κ → ∀ v, M.mem v κ → Rd_entry_d u v R →
      ∃ c d, Rd_entry_d u c G ∧ Rd_entry_d v d F ∧ M.mem c d) :
    ∀ u, M.mem u κ → ∀ v, M.mem v κ → Rd_entry_d u v R →
      ∃ c d, Rd_entry_d u c g ∧ Rd_entry_d v d f ∧ M.mem c d := by
  obtain_dep ⟨_,_,_,_,_,tr,src,dst,map,_⟩ := m.graph
  have lowF := (map.function_l Z hw m.trans tr src dst kk ba ff).mpr fn
  have lowG := (map.function_l Z hw m.trans tr src dst kk ba gg).mpr gn
  intro u uk v vk uv
  obtain_dep ⟨c',d',uc',vd',less⟩ := lt u uk v vk uv
  obtain_dep ⟨c,cb,uc⟩ := lowG.2.1 u uk
  obtain_dep ⟨d,db,vd⟩ := lowF.2.1 v vk
  obtain_dep ⟨w,cw⟩ := m.value_l (m.trans β (m.src_l ba) c cb)
  obtain_dep ⟨z,dz⟩ := m.value_l (m.trans β (m.src_l ba) d db)
  have wc := (fn0_function_l k gn).1.2 u w c' ((m.entry_l Z hw (fix u uk) cw gg).mp uc) uc'
  have zd := (fn0_function_l k fn).1.2 v z d' ((m.entry_l Z hw (fix v vk) dz ff).mp vd) vd'
  exact ⟨c,d,uc,vd,(m.mem_l Z hw cw dz).mpr (wc.symm ▸ zd.symm ▸ less)⟩

end YesMetaZFC.SetTheory.InnerModel

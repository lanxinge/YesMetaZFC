import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedModels
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CompleteReflection

/-! # 完整反射从索引层返回临界点层
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j i x r δ D u v E ρ σ K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z in
/-- 从像层中的同一闭句回到临界点层。这里不把目标塔的高度当作
逐点像来回拉，反射之后的高度和载体都是源层自己给出的。 -/
theoremₛ Ek_total_d.reflect_l (map : Ra_delta_map_d k X Y j)
    (td : M.TransitiveSet D) (te : M.TransitiveSet E) (de : Rd_entry_d D E j)
    (nd : Nonempty {x // M.mem x D}) (ne : Nonempty {x // M.mem x E})
    (l : (rt_model_l D nd).Models KP) (r : (rt_model_l E ne).Models KP)
    (total : Ek_total_d ω δ C E) : Ek_complete_d (M := rt_model_l D nd) := by
  refine nd.elim fun u => ne.elim fun v => ?_
  let ρ : Env (rt_model_l D nd) 0 := ⟨Fin.elim0,fun _ => u⟩
  let σ : Env (rt_model_l E ne) 0 := ⟨Fin.elim0,fun _ => v⟩
  have law := map.relative_l k td te nd ne de ek_complete_m (by closedₛ) ρ σ (fun i => i.elim0)
  exact (ek_complete_sat_l l ρ).mp
    (law.mpr ((ek_complete_sat_l r σ).mpr (total.read_l Z te ne r)))

end YesMetaZFC.SetTheory.LargeCardinal

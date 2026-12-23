import YesMetaZFC.SetTheory.LargeCardinal.Extender.HeightReflection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRelativeImage

/-! # 保持反射高度的初等延拓
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c j d i x b δ h D u w m E ρ σ C ℓ : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

include CM in
/-- 把原层 D 中的具体反射高度送到足够高的像层 E。
d 以下的序数逐点不动，故见证的高度仍小于外部基数 ℓ。 -/
theoremₛ Ek_complete_d.lift_l (map : Ra_delta_map_d k X Y j)
    (td : M.TransitiveSet D) (hd : Ra_height_d d D) (de : Rd_entry_d D E j)
    (db : Rd_entry_d d b j) (fix : ∀ i, M.mem i d → Rd_entry_d i i j)
    (card : M.IsCardinal I ℓ) (low : M.MemberSubset d ℓ) (high : M.MemberSubset ℓ b)
    (nd : Nonempty {x // M.mem x D}) (m : (rt_model_l D nd).Models ZFC)
    (all : Ek_complete_d (M := rt_model_l D nd)) : Im_woodin_d Z := by
  have te : M.TransitiveSet E := by transferₛ from td via map.delta using [de]
  have ht := map.height_l k db de hd
  have sub : M.MemberSubset ℓ E := fun i h => ((ht _).mp (high _ h)).1
  have kD := ZF.modelsKP (ZFC.models_zf_l m)
  haveₛ⟨δ,proof⟩ := all
  haveₛ⟨w,c,tower,_⟩ := id proof
  have od : M.IsOrdinal δ.val := (KP.kp_ord_image_l kD k Subtype.val
    (fun _ _ h => Subtype.ext h) (rt_model_full_l td nd)).mp tower.limit.1
  have lt := (hd δ.val).mpr ⟨δ.property,od⟩
  have dt := low _ lt
  have ne : Nonempty {x // M.mem x E} := ⟨⟨δ.val,sub _ dt⟩⟩
  have mE := map.models_l k td te nd ne de Z.1 m
  have kE := ZF.modelsKP (ZFC.models_zf_l mE)
  let u : (rt_model_l E ne).Domain := ⟨δ.val,sub _ dt⟩
  let ρ : Env (rt_model_l D nd) 1 := ⟨fun _ => δ,fun _ => δ⟩
  let σ : Env (rt_model_l E ne) 1 := ⟨fun _ => u,fun _ => u⟩
  have iff' := map.relative_l k td te nd ne de (ek_complete_at_m .newest)
    (by closedₛ) ρ σ (fun _ => fix _ lt)
  have up : Ek_complete_at_d (M := rt_model_l E ne) u :=
    (ek_complete_at_sat_l kE σ .newest).mp (iff'.mp ((ek_complete_at_sat_l kD ρ .newest).mpr proof))
  haveₛ⟨ω,C,full,pass⟩ := up
  exact ek_high_l CM te ne mE card sub dt full pass

end YesMetaZFC.SetTheory.LargeCardinal

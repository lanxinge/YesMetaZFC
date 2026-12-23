import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.Coherence

/-! # 附加支撑和已知大集的同时实现
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e d P a b r V n t h H F m J T U ℓ : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
include CM in
/-- 满足任一支撑测试的同时，可以再要求一个给定支撑上的值递增且在 H 内。
两个支撑相交时也只取一份赋值。 -/
theoremₛ Eo_family_d.along_l (hw : M.IsOmega ω) (ol : M.IsOrdinal ℓ)
    (base : Eo_seed_d I ω d X U) (fam : Eo_family_d k ω d ℓ X U F)
    {φ : M.Domain → Prop} (big : Ew_big_d ω d ℓ F φ) (hu : M.mem H U)
    (nw : M.mem n ω) (fa : Fn0_d n ℓ a) :
    ∃ e, Eo_on_d d ℓ H a e ∧ φ e := by
  haveₛ⟨m,b,V,P,mw,fb,bv,pv,force⟩ := big
  haveₛ⟨_,_,J,ju,hit⟩ := (fam.read mw fb.1 bv P).mp pv
  haveₛ⟨T,tu,th,tj⟩ := base.base.meet _ _ hu ju
  haveₛ⟨r,c,rw,fc,ac,bc⟩ := eg_joint_l Z hw nw mw fa fb.1
  haveₛ⟨e,h⟩ := base.sample.on_l CM hw ol rw fc.1 tu
  haveₛ⟨t,ct⟩ := cp0_exists_l k fb.1 h.1
  exact ⟨e,(h.restrict_l ac).mono_l th,
    force e h.1 t ct (hit e ((h.restrict_l bc).mono_l tj) t ct)⟩

end YesMetaZFC.SetTheory.LargeCardinal

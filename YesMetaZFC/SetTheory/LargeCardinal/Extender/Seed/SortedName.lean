import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.Comparison

/-! # 有限支撑名的递增表示
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X d f g i x a b n h p m B K ℓ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z in
/-- 在支撑的递增枚举上重写名字。新代表函数仍取自 X，且对每份赋值保值。 -/
theoremₛ Eg_word_d.sorted_l (hw : M.IsOmega ω) (ol : M.IsOrdinal ℓ)
    (src : Eg_source_d ω d X) (dx : M.mem d X) (node : Eg_word_d ω X d ℓ X p) :
    ∃ n a f, M.mem n ω ∧ Co_inj0_d n ℓ a ∧
      M.IsIncreasingOrdinalSequence I a n ∧ Ew_rep_d d ℓ X X p n a f := by
  haveₛ⟨m,b,g,tag,mw,inj,gx,fg⟩ := node
  haveₛ⟨n,a,q,nw,fa,inc,fq,cp,_⟩ := eo_sort_l Z hw ol mw inj.1
  have cover : Eg_sub_d (M := M) b a := fun i x ix =>
    ((cp.entry_l fq fa.1).mp ix).imp fun _ h => h.2
  haveₛ⟨f,rep⟩ := (Ew_rep_d.self_l tag gx fg ℓ).refine_l Z hw src dx mw nw inj fa cover
  exact ⟨n,a,f,nw,fa,inc,rep⟩

end YesMetaZFC.SetTheory.LargeCardinal

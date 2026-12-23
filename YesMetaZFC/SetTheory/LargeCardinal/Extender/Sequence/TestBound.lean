import YesMetaZFC.SetTheory.LargeCardinal.Extender.TestSegment
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.TestLevel

/-! # 供体后继界与长度层测试界一致
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {X d γ f i a h H D B L U N θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 较高供体算出的 d⁺ 也是长度层的测试界。只需长度在较高层中
不能压到 d，即使长度本身就是该界也可以。 -/
theoremₛ Eg_floor_d.bound_l (floor : Eg_floor_d D B N d a U θ H)
    (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d B γ N)
    (ol : M.IsOrdinal L) (lx : InnerModel.Ja_value_d B L X) (ht : Ra_height_d L X)
    (inside : M.mem L N) (large : ¬ Ra_number_d d N L) :
    Eg_test_bound_d d L X θ := by
  have pos : θ = L ∨ M.mem θ L := by
    rcases KP.ordinal_trichotomy_l k floor.limit.1 ol with eq | lt | gt
    · exact .inl eq
    · exact .inr lt
    haveₛ⟨f,fh,inj⟩ := floor.size L gt
    exact (large ⟨f,floor.low.sub _ fh,inj⟩).elim
  have sub : M.MemberSubset θ L := pos.elim (fun eq => eq ▸ fun _ h => h) (ol.transitive θ)
  have hx := ja_value_mono_l K sub floor.owner lx
  refine ⟨floor.above,sub,?_,?_⟩
  · intro i it
    haveₛ⟨f,fh,inj⟩ := floor.size i it
    exact ⟨f,hx _ fh,inj⟩
  rcases pos with eq | lt
  · exact .inl eq
  haveₛ⟨_,xn⟩ := ht.inside_l Z ol lx ol og ln inside
  refine .inr ⟨((ht _).mp lt).1,floor.limit.1,fun i it => ?_⟩
  rintro ⟨f,fx,inj⟩
  exact floor.card.2.2 _ it ⟨f,ja_value_trans_l K ln _ xn _ fx,inj⟩

end YesMetaZFC.SetTheory.LargeCardinal

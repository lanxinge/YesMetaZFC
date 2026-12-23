import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMissingPairLimit
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedGeneration

/-! # 高一行最早缺失对的存在与唯一性
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R P b A n t h D p α m E B Q ζ ρ σ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω)
include Z hw

/-- 在一份给定的真实理论行后接上下一行，保留内部行号和实际投射。 -/
theoremₛ Rth_level_d.next_l (ot : M.IsOrdinal θ) (lev : Rth_level_d k ω c X θ n D ρ) :
    ∃ m E σ, M.SuccessorOf m n ∧ Rth_level_d k ω c X θ m E σ ∧ Rth_next_d k ω c X θ D ρ E := by
  haveₛ⟨m,succ,mw⟩ := hw.1.2 _ lev.unfold_l.1
  haveₛ⟨E,σ,layer⟩ := rth_level_exists_l Z hw ot c X m mw
  haveₛ⟨_,_,prev,next⟩ := layer.prev_l hw succ
  obtain ⟨rfl,rfl⟩ := prev.unique_l Z hw ot lev
  exact ⟨m,E,σ,succ,layer,next⟩

/-- 末行由 h 本级生成时，高一行有唯一的最早缺表对。
空参数在 ρ 处的缺失由对角化保证，末界为极限且所有高位见证齐备。 -/
theoremₛ Rk_prev_d.first_pair_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ht : Ra_height_d θ X) (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    (layer : Rg_level_d k ω c X θ n D ρ) {g : Ru_kind M}
    (prior : Rk_prev_d k ω c X θ D g) (row : Rth_next_d k ω c X θ D ρ E)
    (hx : M.mem h X) (gen : Rp_gen_d ω ρ hs g h) :
    ∃ P ζ, Rmp_first_d k ω ρ E h P ζ ∧ M.IsLimitOrdinal ζ ∧ Rp_solid_d E P h ∧
      ∀ Q b, Rmp_first_d k ω ρ E h Q b → P = Q ∧ ζ = b := by
  haveₛ⟨_,_,_,lb,lu,hu,_⟩ := layer.initial
  have lim := hu.nonempty_limit_l Z lb.1 lu ((hu _).mp layer.wide).1
  haveₛ⟨o,empty,ow⟩ := hw.1.1
  have ox := ja_nat_subset_l Z hw lx hx _ ow
  haveₛ⟨p,px,key⟩ := cl.1.pair_l k ox hx
  have no := prior.next_missing_l Z hw oa lx hs cl px layer key row gen
  have ok : Rmp_valid_d k ω ρ o ρ :=
    ⟨⟨⟨ZF.finite_empty_l I Z hw empty,fun _ t => (empty _ t).elim,fun _ t => (empty _ t).elim⟩,
      lim.1,lim.2.1,fun _ t => t⟩,hw.subset_limitOrdinal k lim⟩
  haveₛ⟨P,ζ,first,_,unique⟩ := rmp_least_l Z hw lim.1 ok no
  exact ⟨P,ζ,first,first.limit_l Z hw oa lx ht hs cl layer row,first.solid_l Z hw lim.1,unique⟩

end YesMetaZFC.SetTheory.InnerModel

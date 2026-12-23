import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.PairImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMissingPairOrigin

/-! # 同一末模型的来源与低支撑表示
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P x y b r δ A V n h D u β E B : M.Domain}
variable {J L s U W ρ τ θ h' p' q' K l ζ' : M.Domain}

section
variable {l : M.Models KP} {hs : Spred_d (kp_pair_l l) c X B R} {sy : Spred_d (kp_pair_l l) b Y U S}

/-- 在实际的最早缺失对上识别来源。生成界只需不超过临界点，
本行投射可以严格低于此界。 -/
theoremₛ Eu_pairs_d.origin_l (data : Eu_pairs_d l ω d P L J j θ n A ρ β E τ D δ V h h' hs sy)
    (lim : M.IsLimitOrdinal r) (rd : M.MemberSubset r d) (hp : Rp_param_d l ω θ r W)
    (solid : Rp_solid_d D W h) (key : KPair_d M u W h) (gen : Rp_gen_d ω r hs (.step θ n A ρ) u) :
    Rmp_origin_d l ω β V h' r j sy (.step β n E τ) := by
  haveₛ⟨_,_,p',ζ',_,first,_,_,_,_,q',tag,range,_⟩ := data
  haveₛ⟨_,_,zr,same,_,eq⟩ := range.2.2 _ _ _ lim rd hp solid key gen
  exact ⟨p',ζ',q',first,same.symm ▸ zr,tag,eq⟩
end

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {hs : Spred_d I c X B R} {sy : Spred_d I b Y U S}
include Z

/-- 另一张来源图的界只要在本步支撑长度内，其值域便有低支撑表示。
最早性认回相同的高参数，不要求另一张图是单步，也不要求它移动 r。 -/
theoremₛ Eu_pairs_d.other_range_l (hw : M.IsOmega ω) (ob : M.IsOrdinal β)
    (data : Eu_pairs_d k ω d P L J j θ n A ρ β E τ D δ V h h' hs sy)
    (other : Rmp_origin_d k ω β V h' r j' sy (.step β n E τ))
    (rl : M.MemberSubset r L) (yy : M.mem y Y) (xy : Rd_entry_d x y j') :
    ∃ s, Rd_entry_d s y J ∧ Eg_word_d ω P d r X s := by
  haveₛ⟨_,_,_,_,_,first,_,_,_,_,_,tag,_,small,_⟩ := data
  haveₛ⟨_,_,_,next,_,key,read⟩ := other
  obtain ⟨rfl,rfl⟩ := first.unique_l Z hw ob next
  obtain rfl := I.unique tag key
  exact small r rl y yy ((read _ yy).mp ⟨x,xy⟩)

end YesMetaZFC.SetTheory.LargeCardinal

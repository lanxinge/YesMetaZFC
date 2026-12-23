import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.TraceOmission
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.PairComparison

/-! # 两张来源图在低界上的子集分离
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d γ P i x y b r δ A V n h H D F : M.Domain}
variable {p β E B J L Q T U W G N X' ρ τ θ h' K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act

/-- 两个来源到达同一末模型时，若第二张图逐点固定 r 以下的序数，
而第一张图的 r 片段已进入 r 可编号层 N，则 N 有第二个源所没有的 r 子集。
不要求第二张图也是一次超幂，不要求 r 严格低于支撑长度。 -/
theoremₛ Eu_action_d.separate_l (ob : M.IsOrdinal β)
    (data : Eu_pairs_d k ω d P L J j θ n A ρ β E τ D δ V h h' act.quot.source.model act.quot.target)
    (other : Rmp_origin_d k ω β V h' r j' act.quot.target (.step β n E τ))
    (map : Ra_delta_map_d k X' Y j') (fix : ∀ i, M.mem i r → Rd_entry_d i i j')
    (rl : M.MemberSubset r L) (hw : M.MemberSubset H W) (piece : Eg_piece_d ω r F W T)
    (lim : M.IsLimitOrdinal γ) (ln : InnerModel.Ja_value_d C γ N) (small : Ra_enumerable_d r N)
    (rn : M.mem r N) (hn : M.mem H N) (inside : M.mem T N) :
    ∃ x, M.mem x N ∧ M.MemberSubset x r ∧ ¬ M.mem x X' := by
  haveₛ⟨x,xn,xr,out⟩ := act.omitted_trace_l Z rl hw piece lim ln small rn hn inside
  refine ⟨x,xn,xr,fun xx => ?_⟩
  haveₛ⟨y,yy,xy⟩ := map.inject.1.2.2 _ xx
  haveₛ⟨p,py,low⟩ := data.other_range_l Z act.quot.source.omega ob other rl yy xy
  refine out p y py low fun i ir => ?_
  have ii := fix i ir
  have test := map.delta (φ := set! (i x) ⟪i ∈ x⟫) (.mem ..) (by closedₛ)
    envₛ[i,x] envₛ[i,y] (by rowₛ)
  exact ((Formula.satisfies_mem_iff ..).symm.trans (test.trans (Formula.satisfies_mem_iff ..))).symm

end YesMetaZFC.SetTheory.LargeCardinal

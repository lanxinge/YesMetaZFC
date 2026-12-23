import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.LowFragment
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.PassiveFragment
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratorSupport

/-! # 已完成行的基数截面
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j d γ f g i x y a b r A V n h H F F' α L : M.Domain}
variable {T U W N π K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 一条较早的行经后续图分解到当前图的低层限制，且后续图逐点固定 r。
在供体中直接读出较早的行，利用分解认回当前行的全部 r 支撑测试，
最后把片段降到 r 的后继层。 -/
theoremₛ Eg_record_d.slice_l (hw : M.IsOmega ω) (wr : M.mem ω r)
    (lim : M.IsLimitOrdinal L) (lx : InnerModel.Ja_value_d A L X)
    (ht : Ra_height_d L X) (acc : Ra_acceptable_d k A L)
    (bound : Eg_test_bound_d d L X b) (lh : InnerModel.Ja_value_d A b H)
    (dr : M.mem d r) (card : Ra_card_d r X)
    (row : Eg_record_d k ω A α d F' U) (al : M.mem α L)
    (edge : Eg_edge_d k ω H W π d α F') (ra : M.MemberSubset r α)
    (map : Ra_delta_map_d k W Y f) (comp : Cp0_d H W Y π f g)
    (fix : ∀ i, M.mem i r → Rd_entry_d i i f)
    (rest : M.IsRestrictionOf I g j H) (hs : M.MemberSubset H V)
    (trace : Eg_trace_d ω d L V j F) :
    Eg_cardinal_slice_d ω A L F X H r := by
  have rl := (ht _).mpr ⟨card.1,card.2.1⟩
  have hx := bound.nested_l Z lim.1 lh dr card lim.1 rl lx
  haveₛ⟨T,tx,old⟩ := row.fragment_l Z hw (fun i h => acc i (lim.1.transitive _ al _ h))
    lim.1 lx ((ht _).mp al).1 wr card.1 hx
  have part := edge.trace_factor_l Z map comp hw ra fix
  have piece : Eg_piece_d ω r F H T := by
    refine old.replace_l fun n nw a inj x xh => ?_
    have wide := (co_inj0_iff_l k).mpr ⟨fn0_function_l k
      (inj.1.mono_target_l (lim.1.transitive _ rl)),((co_inj0_iff_l k).mp inj).2⟩
    rw [part _ nw _ inj _ xh,trace _ nw _ wide _ (hs _ xh)]
    exact and_congr Iff.rfl (exists_congr fun y =>
      and_congr ((rest.2 x y).trans (and_iff_right xh)) Iff.rfl)
  haveₛ⟨γ,N,next,lg,ln,hn,same,inside,tn⟩ :=
    piece.successor_l Z hw wr lim lx ht acc bound lh dr card tx
  exact ⟨γ,N,T,next,lg,ln,hn,same,inside,tn,piece⟩

end YesMetaZFC.SetTheory.LargeCardinal

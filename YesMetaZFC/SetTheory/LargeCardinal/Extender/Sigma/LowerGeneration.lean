import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.SingleTerms

/-! # 严格低级的本级生成性逐点保持
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d g P i y b r A n H D F q p β m : M.Domain}
variable {E B J L Q U W G ρ σ τ θ p' K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j (.step θ m D σ))
include Z act

/-- 两边的行号相同，故若为后继，实际作为查询输入的行号也相同。
已经有的逐点真值定理于是能直接应用于这两份语言。 -/
theoremₛ Eu_action_d.paired_los_l (ht : Ra_height_d β Y) (nm : M.MemberSubset n m)
    {g tgt : Ru_kind M} (src : Ru_at_d k ω c X θ n g) (dst : Ru_at_d k ω b Y β n tgt) :
    Eu_pure_d ω d L F J act.quot.source.model act.quot.target g tgt := by
  cases g with
  | one =>
    change Num_d 0 n at src
    cases tgt with
    | one => exact act.quot.pure_one_l Z
    | step _ _ _ _ => exact (src _ dst.2.1.predecessor_mem).elim
  | step _ i _ _ =>
    obtain ⟨rfl,ni,left⟩ := src
    cases tgt with
    | one =>
      change Num_d 0 n at dst
      exact (dst i ni.predecessor_mem).elim
    | step _ r _ _ =>
      obtain ⟨rfl,nr,right⟩ := dst
      have oi := act.quot.source.omega.members_areOrdinals k i left.unfold_l.1
      obtain rfl := ni.predecessor_eq Z.1 oi nr
      exact act.pure_lower_l Z ht left (nm i ni.predecessor_mem) right

/-- 任取一个商元素，在源中逐点取低级名字。有限支持在目标中仍然有界，
而其唯一指称的商元素正是原对象。 -/
theoremₛ Eu_action_d.lower_generation_l (ht : Ra_height_d β Y)
    (lev : Rth_level_d k ω c X θ n A ρ) (nm : M.MemberSubset n m)
    (dst : Rth_level_d k ω b Y β n E τ)
    {g tgt : Ru_kind M} (src : Ru_at_d k ω c X θ n g) (out : Ru_at_d k ω b Y β n tgt)
    (prior : Rk_prev_d k ω c X θ A g) (pp : Rd_entry_d p p' j)
    (gen : Rp_gen_d ω ρ act.quot.source.model g p) :
    Rp_gen_d ω τ act.quot.target tgt p' := by
  have uq := act.quot
  have layer := act.lower_layer_l Z lev nm
  have img := act.image_l Z ht lev nm dst
  have los := act.paired_los_l Z ht nm src out
  have px := act.elementary.inject.1.input_mem_of_pairMember pp
  intro y yy
  haveₛ⟨r,_,ry⟩ := uq.collapse.onto _ yy
  haveₛ⟨q,W,qw,hit⟩ := uq.label_l Z layer nm prior px gen ry
  exact act.single_term_l Z los img pp ry qw hit

end YesMetaZFC.SetTheory.LargeCardinal

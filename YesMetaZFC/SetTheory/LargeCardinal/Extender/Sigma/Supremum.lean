import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Theory
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.FirstSeparation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeFullness

/-! # 正次数末行的逐点像上确界
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P i x y a b r δ A n z h H F q : M.Domain}
variable {p u β E B J L Q T U G ρ τ ν θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (top : Ru_top_d k ω c X θ d n A ρ kind)
include top

/-- 正次数的末行投射有极限的逐点像上确界。 -/
theoremₛ Eu_action_d.sup_l :
    ∃ ν, M.IsLimitOrdinal ν ∧ Ra_image_union_d j ρ ν ∧
      ∀ i y, M.mem i ρ → Rd_entry_d i y j → M.mem y ν := by
  have uq := act.quot
  haveₛ⟨_,_,_,lx,_⟩ := uq.order
  haveₛ⟨_,_,_,lb,lv,height,sub⟩ := top.layer.initial
  have low : M.MemberSubset ρ X := fun _ h => sub _ ((height _).mp h).1
  have lim := height.nonempty_limit_l Z lb.1 lv ((height _).mp top.low).1
  have fin := (act.elementary.s0_l I).fin_map_l k uq.source.model uq.target
    (ja_value_trans_l K lx) uq.collapse.transitive
  exact (act.bounded_l Z).limit_image_l Z fin lim low

/-- 上确界以下的每份理论都有零次名字。除实际的目标表外，
保留源的逐点真值及序数界的低性。 -/
theoremₛ Eu_action_d.sup_table_l (keep : Eu_preserve_d ω d L F J A θ E)
    (img : Ra_image_union_d j ρ ν) (av : M.mem a ν)
    (pa : Rd_entry_d p a J) (qx : Rd_entry_d q x J) :
    ∃ r T, Eg_word_d ω X d L X r ∧ Rd_entry_d r T J ∧ Rth_at_d E a x T ∧
      Eu_hit_d ω d L F A ρ p q r := by
  haveₛ⟨_,_,oa,lx,_⟩ := act.quot.order
  haveₛ⟨z,zx⟩ := act.quot.source.model.1.2.1
  have ot := (top.height.nonempty_limit_l Z oa lx zx).1
  have cut := keep.restrict_l (top.layer.theory.unfold_l.2.1.sub_l ot)
  haveₛ⟨δ,ds,u,du,au⟩ := (img a).mp av
  haveₛ⟨r,T,nr,rt,hit⟩ := act.table_rep_l Z top ds du (.inl au) pa qx
  exact ⟨r,T,nr,rt,cut _ _ _ _ _ _ pa qx rt hit,hit⟩

/-- 在作用次数本身，任意变参数在逐点像上确界以下均有完整表。
因此目标投射至少达到这个上确界。 -/
theoremₛ Eu_action_d.sup_le_l (ht : Ra_height_d β Y) (right : Rth_level_d k ω b Y β n E τ)
    (keep : Eu_preserve_d ω d L F J A θ E) (img : Ra_image_union_d j ρ ν) :
    M.MemberSubset ν τ := by
  have uq := act.quot
  intro i iv
  haveₛ⟨δ,dr,u,du,iu⟩ := (img i).mp iv
  have iy := uq.collapse.transitive _ (act.elementary.inject.1.output_mem_of_pairMember du) _ iu
  haveₛ⟨p,_,pi⟩ := uq.collapse.onto _ iy
  have full : Rth_full_d Y E i := by
    intro x xy
    haveₛ⟨q,_,qx⟩ := uq.collapse.onto _ xy
    haveₛ⟨r,T,_,rt,hit,_⟩ := act.sup_table_l Z top keep img iv pi qx
    exact ⟨T,(uq.collapse.function.bound_l rt).2,hit⟩
  haveₛ⟨_,_,_,lx,_⟩ := uq.order
  haveₛ⟨_,_,_,lb,lv,height,vx⟩ := top.layer.initial
  have ord := (height.nonempty_limit_l Z lb.1 lv ((height _).mp dr).1).1
  have ou := ((act.elementary.s0_l I).ordinal_l k uq.source.model uq.target
    (ja_value_trans_l K lx) uq.collapse.transitive du).mp (ord.mem dr)
  haveₛ⟨⟨_,_,_,_,_,_,ob,ly⟩,_⟩ := uq.level_l Z
  have ww := (act.bounded_l Z).omega_l k Z uq.source.omega (vx _ ((height _).mp top.layer.wide).1)
  have wy := act.elementary.inject.1.output_mem_of_pairMember ww
  exact right.above_full_l Z uq.source.omega ob ly ht wy ((ht _).mpr ⟨iy,ou.mem iu⟩) full

end YesMetaZFC.SetTheory.LargeCardinal

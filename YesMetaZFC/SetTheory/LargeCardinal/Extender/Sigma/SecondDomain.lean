import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.LowerBound
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.FirstImage

/-! # 正次数商的第二行查询范围
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d P i x y a b r δ t H F q p u : M.Domain}
variable {B J L Q T U G ρ ν K : M.Domain}

/-- 第二行的查询范围。一级作用只取逐点像的并，更高次数取整个第一投射的像。 -/
abbrev Eu_cut_d (ω X Y d L F J j ρ ν : M.Domain) (kind : Ru_kind M) : Prop :=
  match kind with
  | .one => Ra_image_union_d j ρ ν
  | .step _ _ _ _ => Eu_image_d ω X Y d L F J j ρ ν

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (pr : Ra_pr1_d k ω c X ρ) (cut : Eu_cut_d ω X Y d L F J j ρ ν kind)
include cut

theoremₛ Eu_action_d.cut_sub_l : M.MemberSubset ν Y := by
  cases kind with
  | one =>
    intro i low
    haveₛ⟨_,_,_,dd,id'⟩ := (cut i).mp low
    exact act.quot.collapse.transitive _ (act.elementary.inject.1.output_mem_of_pairMember dd) _ id'
  | step _ _ _ _ => exact (show Eu_image_d ω X Y d L F J j ρ ν from cut).sub

include pr

theoremₛ Eu_action_d.cut_image_l (ir : M.mem i ρ) (ia : Rd_entry_d i a j) : M.mem a ν := by
  cases kind with
  | one =>
    have uq := act.quot
    have hw := uq.source.omega
    haveₛ⟨_,_,oa,lx,_⟩ := uq.order
    have tr := ja_value_trans_l K lx
    haveₛ⟨_,other,sub⟩ := ra_pr1_exists_l Z hw uq.source.model tr
    have sx : M.MemberSubset ρ X := other.unique_l k pr ▸ sub
    haveₛ⟨δ,dr,id'⟩ := (ja_pr1_limit_l Z hw oa lx sx pr).2.2 _ ir
    haveₛ⟨u,_,du⟩ := act.elementary.inject.1.2.2 _ (sx _ dr)
    have fin := (act.elementary.s0_l I).fin_map_l k uq.source.model uq.target tr uq.collapse.transitive
    exact (cut _).mpr ⟨δ,dr,u,du,(fin.member ia du).mp id'⟩
  | step _ _ _ _ =>
    have img : Eu_image_d ω X Y d L F J j ρ ν := cut
    haveₛ⟨p,pa,cp⟩ := act.diagonal ia
    have np := (act.quot.raw.node _).mp (act.quot.collapse.function.bound_l pa).1
    exact (img.read p a pa).mpr (act.quot.measures.all_l Z act.quot.source.omega
      fun e fe y py => np.unique_l k fe (cp e fe) py ▸ ir)

/-- 目标查询界内的任意完整理论都有逐点正确的名字。
一级作用用常值像作上界，高次作用直接取逐点理论。 -/
theoremₛ Eu_action_d.cut_table_l (av : M.mem a ν) (pa : Rd_entry_d p a J) (qx : Rd_entry_d q x J) :
    ∃ r T, Rd_entry_d r T J ∧ Ra_mc_d k ω b Y a x T ∧
      Ew_big_d ω d L F (fun e => ∀ i y t, Ew_value_d d L p e i →
        Ew_value_d d L q e y → Ew_value_d d L r e t → M.mem i ρ ∧ Ra_mc_d k ω c X i y t) := by
  cases kind with
  | one =>
    haveₛ⟨δ,dr,u,du,au⟩ := (cut _).mp av
    haveₛ⟨r,T,_,rt,tab,hit⟩ := act.bounded_table_l Z pr dr du (.inl au) pa qx
    exact ⟨r,T,rt,tab,hit⟩
  | step _ _ _ _ =>
    haveₛ⟨_,_,_,zero,lev,other,_,_⟩ := act.quot.base_l Z
    obtain rfl := other.unique_l k pr
    exact act.quot.first_table_l Z zero lev cut av pa qx

end YesMetaZFC.SetTheory.LargeCardinal

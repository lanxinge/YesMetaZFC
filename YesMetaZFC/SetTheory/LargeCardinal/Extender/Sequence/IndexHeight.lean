import YesMetaZFC.SetTheory.LargeCardinal.Extender.FullNamePresentation
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.PassiveFragment
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSuccessorCollapse

/-! # 较早行的索引超幂低于内部后继
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y R j d γ P i x y A h D F p v w α J U N K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 从较早的被动行中取出同一层内的域和关系。
它们的真实坍塌由给定行的索引超幂解释。 -/
theoremₛ Eg_record_d.presentation_l (hw : M.IsOmega ω)
    (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d A γ N) (acc : Ra_acceptable_d k A γ)
    (row : Eg_record_d k ω A w d F X) (edge : Eg_edge_d k ω X Y j d w F) (wn : M.mem w N) :
    ∃ D R J, M.mem D N ∧ M.MemberSubset D X ∧ M.mem R N ∧ M.IsSetRelationOn I R D ∧
      Wc_map_d D R Y J ∧ ∀ p y, Rd_entry_d p y J ↔ Eg_denote_d ω X j d w X p y := by
  haveₛ⟨ow,lx,ht,_⟩ := row.level_l Z
  haveₛ⟨wg,xn⟩ := ht.inside_l Z ow lx ow og ln wn
  haveₛ⟨_,crit,_⟩ := edge.critical
  have ww := ow.transitive _ edge.above _ (crit.above_omega_l Z hw edge.map)
  haveₛ⟨P,pn,piece⟩ := row.fragment_l Z hw (fun i h => acc i (og.transitive _ wg _ h))
    og ln wn ww wn xn
  exact edge.presentation_l Z hw lx ht og ln wn xn pn piece

/-- 不需要供体在 w 以上还有另一个基数。整个供体满足 KP 加分离时，
可直接在其中坍塌较早的行。 -/
theoremₛ Eg_record_d.index_inside_l (hw : M.IsOmega ω)
    (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d A γ N) (acc : Ra_acceptable_d k A γ)
    (ne : Nonempty {x // M.mem x N}) (kp : (rt_model_l N ne).Models KP)
    (sep : Sep_schema_d (rt_model_l N ne))
    (row : Eg_record_d k ω A w d F X) (edge : Eg_edge_d k ω X Y j d w F)
    (wn : M.mem w N) : M.mem Y N := by
  haveₛ⟨D,R,_,dn,_,rn,_,col,_⟩ := row.presentation_l Z hw og ln acc edge wn
  haveₛ⟨_,_,yn,_,local'⟩ := rt_relation_collapse_l Z.1 (ja_value_trans_l K ln) ne kp sep
    dn rn (col.well_founded_l k)
  exact local'.unique_l Z col ▸ yn

/-- 在供体中，若 α 是一个内部后继基数，则每个行号 w < α 对应的索引超幂
连同整张名字坍塌图都属于 J_α。特别地，α 本身不在这个超幂内。 -/
theoremₛ Eg_record_d.index_height_l (hw : M.IsOmega ω)
    (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d A γ N) (acc : Ra_acceptable_d k A γ)
    (row : Eg_record_d k ω A w d F X) (edge : Eg_edge_d k ω X Y j d w F)
    (wa : M.mem w α) (va : M.mem v α) (card : Ra_card_d α N) (size : Ra_local_size_d v α N) :
    (∃ U J, InnerModel.Ja_value_d A α U ∧ Ra_height_d α U ∧ M.mem Y U ∧ M.mem J U ∧
      ∀ p y, Rd_entry_d p y J ↔ Eg_denote_d ω X j d w X p y) ∧ ¬ M.mem α Y := by
  haveₛ⟨_,lx,_,_⟩ := row.level_l Z
  have wn := ja_value_trans_l K ln _ card.1 _ wa
  haveₛ⟨_,crit,_⟩ := edge.critical
  have ww := edge.length.transitive _ edge.above _ (crit.above_omega_l Z hw edge.map)
  haveₛ⟨D,R,J,dn,dx,rn,rel,col,read⟩ := row.presentation_l Z hw og ln acc edge wn
  haveₛ⟨U,lu,hu,yu,ju⟩ := card.small_collapse_l Z hw (card.2.1.transitive _ wa _ ww)
    og ln acc va size wa lx dn dx rn rel col
  refine ⟨⟨U,J,lu,hu,yu,ju,read⟩,fun ay => ?_⟩
  exact KP.mem_irrefl_d k _ ((hu _).mpr ⟨ja_value_trans_l K lu _ yu _ ay,card.2.1⟩)

end YesMetaZFC.SetTheory.LargeCardinal

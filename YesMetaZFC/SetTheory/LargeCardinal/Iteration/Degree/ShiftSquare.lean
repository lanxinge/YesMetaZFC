import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.ShiftSuccessor
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftRigidity

/-! # 有界交换方块的正次数提升 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d x A V F p u α β B L s : M.Domain}
variable {U π θ τ v q y n δ : M.Domain}
variable {A' B' F' L' R' S' c' d' e' j' α' τ' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {sx : Spred_d I c X A R} {sy : Spred_d I e Y B S}
    (su : Spred_d I c' U A' R') (sv : Spred_d I e' V B' S')
    (src : Ili_action_d k ω θ n c X A R d L F U c' A' R' j)
    (dst : Ili_action_d k ω β n e Y B S δ L' F' V e' B' S' j')
include Z su sv src dst

/-- 旧树若已经给出一个有界交换方块，直接在这张图上恢复正次数的复制条件。
本步不另给支撑图、种子像、测度相容性或上方的谓词保持。 -/
theoremₛ Ilc_stage_d.square_l (stage : Ilc_stage_d k ω n θ β p π sx sy)
    (edge : Eg_edge_d k ω X U j d L F) (edge' : Eg_edge_d k ω Y V j' δ L' F')
    (vert : Ra_delta_map_d k U V τ)
    (comm : ∀ x u y v, Rd_entry_d x u j → Rd_entry_d x y π → Rd_entry_d u v τ → Rd_entry_d y v j')
    (dd : Rd_entry_d d d' π) (sub : M.MemberSubset δ d')
    (bound : ∀ x y, M.mem x L → Rd_entry_d x y τ → M.mem y L') :
    ∃ α α' q, Rd_entry_d p q j ∧ Ild_degree_d k ω n θ α j sx su ∧
      Ilc_stage_d k ω n α α' q τ su sv ∧ Spred_s1map_d I c' R' e' S' τ su.1 sv.1 ∧
      Ra_cards_d U V τ := by
  haveₛ⟨_,_,_,_,_,_,_,act⟩ := id src
  have hw := act.quot.source.omega
  have fn := stage.map.inject.1
  haveₛ⟨s,inj,res,push⟩ := edge.square_push_l Z hw edge' fn vert comm bound
  haveₛ⟨α,α',τ',q,copy,pq,deg,next⟩ := stage.advance_l Z su sv src dst dd sub inj push
  obtain rfl := edge.shift_unique_l Z hw fn vert comm inj res next.map copy.diagonal copy.seed
  exact ⟨α,α',q,pq,deg,next,copy.first,copy.cards⟩

end YesMetaZFC.SetTheory.LargeCardinal

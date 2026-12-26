import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CopyTree
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CopyNice
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CrossingEdge
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Selected

/-! # 复制历史中的两个端点 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R d γ i a b r A V t H F p u α : M.Domain}
variable {β E B s T U W G N σ π ν O z τ v q l ξ : M.Domain}
variable {μ κ : M.Domain}
variable {F' G' K' O' T' d' q' κ' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (src : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
    (levels : ∀ i κ, Rd_entry_d i κ K' ↔ ∃ p d F, Rd_entry_d i p R ∧ It_payload_d p d κ F)
    (hist : Ic_history_d Z ω T O G R K' α H T' O' G')
include Z src models levels hist

/-- 已实施操作的支撑在所属站和下一站具有相同的像。
先由历史取共同层，再用传递呈示把两边的支撑端点认作同一序数。 -/
theoremₛ Ic_history_d.endpoint_l (first : Ic_at_d H i X A π z U γ) (last : Ic_at_d H t Y E τ e W β)
    (it : M.mem i t) (mark : Rd_entry_d i κ K') (image : Rd_entry_d κ μ π) :
    Rd_entry_d κ μ τ := by
  have unique s v (hs : Rd_entry_d i s K') (hv : Rd_entry_d i v K') : s = v := by
    haveₛ⟨p,d,F,ip,pay⟩ := (levels _ _).mp hs
    haveₛ⟨q,d',F',iq,other⟩ := (levels _ _).mp hv
    obtain rfl := src.move_function.2 _ _ _ ip iq
    exact (pay.unique_l other).2.1
  haveₛ past := hist.past .. first last it
  haveₛ⟨l,φ,_,_,_,_,_,_,_,_,ic,te,mx,my,same⟩ := past.active_l unique mark
  haveₛ⟨_,_,a,tx⟩ := models _ _ ic
  haveₛ⟨_,_,b,ty⟩ := models _ _ te
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I mx a.1
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I my b.1
  obtain rfl := same.common.mem_endpoint_l Z a b tx ty
  haveₛ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,map⟩ := hist.row_l Z first
  exact map.1.1.1.2 _ _ _ same.left_end image ▸ same.right_end

/-- 从原操作读出复制后的三元组。临界点由父站搬运，支撑由后继站搬运。
所属站可与父站不同。 -/
theoremₛ Ic_history_d.replay_l (first : Ic_at_d H i X A π z U γ) (last : Ic_at_d H t Y E τ e W β)
    (use : Itp_use_d T R t i ξ d κ F) :
    ∃ q d' κ' F', Ic_move_d H R ξ q ∧ It_payload_d q d' κ' F' ∧
      Rd_entry_d d d' π ∧ Rd_entry_d κ κ' τ := by
  have ta := use.index_l Z src
  haveₛ⟨su,pred,p,xp,pay⟩ := use
  have xa := src.diagram.order.ordinal.transitive t ta ξ su.predecessor_mem
  haveₛ⟨_,N,B,σ,b,V,ν,owner,_,_,row⟩ := hist.at_l Z xa
  haveₛ⟨d',κ',F',dd,kk,ff,_⟩ := hist.quality_l Z owner xp pay ta su (src.steps _ _ ta su)
  obtainₛ u from I.total κ' F'
  obtainₛ q from I.total d' u
  have moved : It_payload_d q d' κ' F' := ⟨u,hq,hu⟩
  have move : Ic_move_d H R ξ q := ⟨N,B,σ,b,V,ν,p,d,κ,F,d',κ',F',owner,xp,pay,dd,kk,ff,moved⟩
  refine ⟨q,d',κ',F',move,moved,?_,hist.endpoint_l Z src models levels owner last su.predecessor_mem
    ((levels _ _).mpr ⟨p,d,F,xp,pay⟩) kk⟩
  haveₛ⟨r,_,_,_,_,q',prev,xc,ic,_,_,xq,step⟩ := src.steps _ _ ta su
  obtain rfl := pred.unique_l Z src.diagram.order prev ta
  obtain rfl := src.move_function.2 _ _ _ xp xq
  rcases step with pad | active
  · haveₛ⟨v,vp⟩ := pay.nonempty_l
    exact (pad.1 _ vp).elim
  have before : i = ξ ∨ M.mem i ξ :=
    ((su i).mp pred.1).symm.imp_left (Z.1.eq_of_same_members _ _)
  haveₛ⟨_,_,dep,top,_⟩ := hist.literal_read_l Z src.diagram first owner
    (models _ _ ic) (models _ _ xc) before ic xc pay active
  haveₛ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,map⟩ := row
  exact map.1.1.1.2 _ _ _ top dd ▸ dep

end YesMetaZFC.SetTheory.LargeCardinal

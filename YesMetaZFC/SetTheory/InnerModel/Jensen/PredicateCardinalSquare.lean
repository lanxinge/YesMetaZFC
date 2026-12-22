import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCardinalTest
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaReflection

/-! # 共尾图的交换方块保持基数

横向为 π 与 τ，纵向为两张成员共尾的有界初等图。若 π 把真基数送到真基数，
则 τ 也如此。只需右上源层可接受，两个下方目标的可接受性均不参与证明。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

def Ra_cards_d (X Y j : M.Domain) : Prop :=
  ∀ ⦃x y⦄, Rd_entry_d x y j → Ra_card_d x X → Ra_card_d y Y

theoremₛ Ra_delta_map_d.cards_l (tx : M.TransitiveSet X) (map : Ra_delta_map_d k X Y j)
    (co : Ra_cofinal_d Y j) : Ra_cards_d X Y j :=
  fun _ _ h => map.card_l Z tx co h

variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ob : M.IsOrdinal β) (ly : Ja_value_d B β Y) (acc : Ra_acceptable_d k B β)
    (tu : M.TransitiveSet U) (tv : M.TransitiveSet V)
    (top : Ra_delta_map_d k X Y π) (fin : Ra_fin_map_d k X A Y B π)
    (left : Ra_delta_map_d k X U j) (cu : Ra_cofinal_d U j)
    (right : Ra_delta_map_d k Y V j') (cv : Ra_cofinal_d V j')
    (bottom : Ra_delta_map_d k U V τ)
    (sq : ∀ x y u v, Rd_entry_d x y π → Rd_entry_d x u j → Rd_entry_d y v j' → Rd_entry_d u v τ)
include hw oa lx ob ly acc tu tv top fin left cu right cv bottom sq

theoremₛ ra_card_square_l : Ra_cards_d X Y π ↔ Ra_cards_d U V τ := by
  have tx := ja_value_trans_l K lx
  have ty := ja_value_trans_l K ly
  constructor
  · intro keep γ γ' gg card
    have gv := bottom.inject.1.output_mem_of_pairMember gg
    obtain_dep ⟨c,t,cc,ct,bd⟩ := left.card_bound_l Z oa lx cu hw tu card
    obtain_dep ⟨c',_,move⟩ := top.inject.1.2.2 c cc.1
    have high := keep move cc
    obtain_dep ⟨t',_,edge⟩ := right.inject.1.2.2 c' high.1
    have tt := sq c c' t t' move ct edge
    rcases bd with rfl | gt
    · exact bottom.inject.1.1.2 _ _ _ tt gg ▸ right.card_l Z ty cv edge high
    by_cases wc : M.mem ω c
    · obtain_dep ⟨a,T,ax,la,lt,ht⟩ := cc.level_l Z hw oa lx wc
      have old := ja_value_mem_l K ax lt lx
      obtain_dep ⟨b,_,ab⟩ := top.inject.1.2.2 a (ja_value_ordinals_l K oa lx _ ax)
      obtain_dep ⟨T',inY,img⟩ := top.inject.1.2.2 T old
      obtain_dep ⟨_,_,_,hist,_⟩ := top.history_l Z fin (ja_value_trans_l K lx)
        (ja_value_closed_l K oa lx) la.1 lt ab img
      have lb : M.IsLimitOrdinal b := by
        transferₛ from la via top.delta using [ab,k,KP.limit0_delta_l] reading KP.limit0_sat_l
      have pool := high.pool_l Z hw ob ly acc lb (ra_history_sound_l Z hist).1 (top.height_l k move img ht) inY
      obtain_dep ⟨P,pu,tp⟩ := left.inject.1.2.2 T old
      obtain_dep ⟨Q,qv,tq⟩ := right.inject.1.2.2 T' inY
      have pq := sq T T' P Q img tp tq
      have test := pool.image_l Z ty right cv edge tq
      have lt' : M.mem γ' t' := by
        transferₛ from gt via bottom.delta using [gg,tt] reading Formula.satisfies_mem_iff
      have og : M.IsOrdinal γ' := by
        transferₛ from card.2.1 via bottom.delta using [gg,k,KP.ord0_delta_l] reading KP.ord0_sat_l
      apply (test.test_l tv qv lt' gv og).mpr
      have oldTest : Ra_no_drop_d γ P := fun i ig f fp hi => card.2.2 i ig ⟨f,tu P pu f fp,hi⟩
      transferₛ from oldTest via bottom.delta using [gg,pq,ra_no_drop_delta_l] reading ra_no_drop_sat_l
    · have gw : M.mem γ ω := by
        rcases KP.ordinal_trichotomy_l k cc.2.1 (hw.isOrdinal k) with rfl | cw | bad
        · exact left.inject.1.1.2 _ _ _ ct (left.omega_l k Z hw cc.1) ▸ gt
        · exact (hw.isOrdinal k).transitive c cw γ
            (left.inject.1.1.2 _ _ _ ct (left.natural_l Z hw tx cw cc.1) ▸ gt)
        · exact (wc bad).elim
      obtain rfl := bottom.inject.1.1.2 _ _ _ (bottom.natural_l Z hw tu gw card.1) gg
      exact ⟨gv,(hw.isOrdinal k).mem gw,fun i ig ⟨f,_,inj⟩ =>
        ZF.finite_ordinal_not_le_l I Z hw _ gw _ ig ⟨f,(co_inj0_iff_l k).mp inj⟩⟩
  · intro keep x y xy card
    obtain_dep ⟨u,_,xu⟩ := left.inject.1.2.2 x card.1
    obtain_dep ⟨v,_,yv⟩ := right.inject.1.2.2 y (top.inject.1.output_mem_of_pairMember xy)
    exact right.reflect_card_l Z ty yv (keep (sq _ _ _ _ xy xu yv) (left.card_l Z tx cu xu card))

end YesMetaZFC.SetTheory.InnerModel

import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedFloor
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ActiveUnanswered
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAmenableImage

/-! # 实际后继索引行在共尾像中的测试域

以 j 计算原始扩张子，以另一张图 j₀ 沿各有界截面搬运原始活动码。
在目标中，测试恰好可做到 sup j₀[b] 以下。由目标中一元空间上的对角化，
完整应答等价于 j₀ 在原临界点的内部后继 b 处连续。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}

variable (hw : M.IsOmega ω) (oy : M.IsOrdinal α) (ly : InnerModel.Ja_value_d A α Y)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
    (cb : M.mem χ β) (card : Ra_card_d β Y) (small : Ra_local_size_d χ β Y)
    (emb : Ra_delta_map_d k X Y j) (fin : Ra_fin_map_d k X A Y A j)
    (crit : Wd_crit_d I X j d d') (span : Eg_hull_d ω X j d β Y)
    (dc : M.mem d χ) (bound : Eg_bound_d ω X j d β χ)
include hw oy ly lx acc cb card small emb fin crit span dc bound
variable (trace : Eg_trace_d ω d β X j F)
include trace

theoremₛ Eg_hull_d.indexed_domain_l (gap : ¬ Ra_number_d d X χ)
    (tz : M.TransitiveSet X') (map : Ra_delta_map_d k X X' j₀)
    (pass : Ra_fin_map_d k X A X' A' j₀) (co : Ra_cofinal_d X' j₀) :
    ∃ b V H d₀ b' V' H' ρ W, M.mem d b ∧ M.MemberSubset b χ ∧ Ra_card_d b X ∧ Ra_local_size_d d b X ∧
      InnerModel.Ja_value_d A b V ∧ Eg_active_d ω A X d b χ β F H ∧ Ra_closed_d H X ∧
      Rd_entry_d d d₀ j₀ ∧ Rd_entry_d b b' j₀ ∧ Rd_entry_d V V' j₀ ∧
      Ra_card_d b' X' ∧ Ra_local_size_d d₀ b' V' ∧ InnerModel.Ja_value_d A' b' V' ∧
      Ra_height_d b' V' ∧ Ra_agree_d d₀ V' X' ∧
      Ra_closed_d H' X' ∧ Ra_fin_map_d k X H X' H' j₀ ∧ Spred_s1_emb_d I X H X' H' j₀ ∧
      (∀ G, M.MemberSubset G X' → Ra_fin_map_d k X H X' G j₀ → G = H') ∧
      M.IsLimitOrdinal ρ ∧ M.MemberSubset ρ b' ∧ Ra_image_union_d j₀ b ρ ∧
      InnerModel.Ja_value_d A' ρ W ∧ Ra_image_union_d j₀ V W ∧ Eg_domain_d ω d₀ X' H' W ∧
      (Eg_total_d ω d₀ X' H' ↔ ρ = b') := by
  have ob := card.2.1
  obtain_dep ⟨lim,ht,bd,_,same,C,E,lc,ce,xe⟩ :=
    span.indexed_floor_l Z hw oy ly lx acc cb card small emb fin crit dc bound
  obtain_dep ⟨b,V,db,bc,bcx,size,lb,lv,hv,num,agree⟩ := crit.test_level_l Z hw lx acc cb emb ob ht gap
  have cv := ja_value_mem_l K db lc lv
  have sub := ja_value_ordinals_l K crit.ordinal lc
  have bb := KP.ordinal_mem_transitive_of_subset_l k lb.1 (ob.mem cb) bc ob.transitive cb
  have vx := ja_value_mem_l K bb lv lx
  have ty := ja_value_trans_l K ly
  have below : M.MemberSubset χ d' := fun x h => bd x (ob.transitive χ cb x h)
  obtain_dep ⟨H,act⟩ := eg_active_exists_l Z ω A X d b χ β F
  have cl := act.amenable_l Z hw lim lx ht oy ly same lb lv bb agree cv sub ce xe emb crit below cb bound span trace
  have upper := act.response_bound_l Z hw lim lx ht ty same lb lv bb agree cv sub ce xe emb crit below cb bound span trace
  have ready := act.ready_l Z hw emb crit bd trace lim lx ht oy ly same cb lb lv hv bb agree
  obtain_dep ⟨d₀,_,dd⟩ := map.inject.1.2.2 d crit.source
  obtain_dep ⟨b',_,bb'⟩ := map.inject.1.2.2 b bcx.1
  obtain_dep ⟨V',_,vv⟩ := map.inject.1.2.2 V vx
  obtain ⟨lb',lv',hv',num',agree'⟩ :=
    map.successor_image_l Z pass ob lx lb lv bb' hw tz co db dd vv hv num agree
  have card' := map.card_l Z (ja_value_trans_l K lx) co bb' bcx
  obtain_dep ⟨ρ,W,lr,low,lw,domain⟩ := map.initial_limit_l Z pass ob lx lb lv agree.sub
  have rb := low.sub_l Z pass lb'.1 bb'
  obtain_dep ⟨H',hz,cl',fin',s1,unique⟩ := map.expansion_l Z co cl ob lx tz ⟨d,crit.source⟩
    (fun p h => ((act p).mp h).1)
  have exact' := ready.domain_l Z hw lim lx lb lv vx agree.index map pass bb' dd domain tz co cl fin' hz upper
    (ja_value_closed_l K lr.1 lw).1
  exact ⟨b,V,H,d₀,b',V',H',ρ,W,db,bc,bcx,size,lv,act,cl,dd,bb',vv,card',num',lv',hv',agree',
    cl',fin',s1,unique,lr,rb,low,lw,domain,exact',exact'.total_iff_l Z hw lb' lv' hv'
      ((pass.member dd bb').mp db) num' agree' cl'.1 lr rb lw⟩

end YesMetaZFC.SetTheory.LargeCardinal

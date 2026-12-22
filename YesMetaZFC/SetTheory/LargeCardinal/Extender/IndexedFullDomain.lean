import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedDomain
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SuccessorContinuity

/-! # 有限支撑商的活动测试不缺失的情形

当输入基数 μ ≤ d，所有源内代表在 b=(d⁺)ˣ 以下的值有界于 b。
因此共尾像测试域是完整的 J_{j₀(b)}。这里 j 解释原行，j₀ 形成新商。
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

theoremₛ Eg_hull_d.indexed_total_l (gap : ¬ Ra_number_d d X χ)
    (tz : M.TransitiveSet X') (map : Ra_delta_map_d k X X' j₀)
    (om : M.IsOrdinal μ) (md : M.MemberSubset μ d) (hull : Eg_hull_d ω X j₀ μ L X') :
    ∃ b H d₀ b' V' H', M.mem d b ∧ M.MemberSubset b χ ∧ Ra_card_d b X ∧ Ra_local_size_d d b X ∧
      Eg_active_d ω A X d b χ β F H ∧ Ra_closed_d H X ∧
      Rd_entry_d d d₀ j₀ ∧ Rd_entry_d b b' j₀ ∧ Ra_image_union_d j₀ b b' ∧
      Ra_card_d b' X' ∧ Ra_height_d b' V' ∧ Ra_agree_d d₀ V' X' ∧
      Ra_closed_d H' X' ∧ Ra_fin_map_d k X H X' H' j₀ ∧ Spred_s1_emb_d I X H X' H' j₀ ∧
      Eg_domain_d ω d₀ X' H' V' ∧ Eg_total_d ω d₀ X' H' := by
  obtain_dep ⟨A',_,pass⟩ := map.trace_l Z tz A
  have co := hull.member_cofinal_l Z lx map
  obtain_dep ⟨b,V,H,d₀,b',V',H',ρ,W,db,bc,bcx,num,_,act,cl,dd,bb,_,card',_,lv',ht,agree,
      cl',lift,s1,_,_,_,sup,lw,_,dom,total⟩ :=
    span.indexed_domain_l Z hw oy ly lx acc cb card small emb fin crit dc bound trace gap tz map pass co
  have mb := KP.ordinal_mem_transitive_of_subset_l k om crit.ordinal md bcx.2.1.transitive db
  have full := hull.successor_continuous_l Z hw card.2.1 lx acc (crit.limit_l Z emb) db bcx num mb map tz bb
  have eq := Z.1.eq_of_same_members ρ b' fun x => (sup x).trans (full x).symm
  have same := ja_value_unique_l K (eq ▸ lw) lv'
  exact ⟨b,H,d₀,b',V',H',db,bc,bcx,num,act,cl,dd,bb,full,card',ht,agree,cl',lift,s1,same ▸ dom,total.mpr eq⟩

end YesMetaZFC.SetTheory.LargeCardinal

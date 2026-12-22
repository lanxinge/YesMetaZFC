import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedIndex
import YesMetaZFC.SetTheory.LargeCardinal.Extender.FragmentPredicate

/-! # 内部后继索引处的活动片段

两侧沿用同一被动层级，以目标模型中 χ 的后继 β 为行号。
从生成元无界性和索引本身得出源模型中 d 的后继 b、两处子集一致性、
各有界片段及带高度询问的存在读法。全程无需比较两侧对 d 的后继的计算。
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
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

variable {ξ : M.Domain}

theoremₛ Eg_hull_d.indexed_fragments_l (hw : M.IsOmega ω) (oy : M.IsOrdinal α)
    (ly : InnerModel.Ja_value_d A α Y) (acc : Ra_acceptable_d k A α)
    (lx : InnerModel.Ja_value_d A β X) (cb : M.mem χ β) (card : Ra_card_d β Y)
    (small : Ra_local_size_d χ β Y) (emb : Ra_delta_map_d k X Y j)
    (crit : Wd_crit_d I X j d d') (span : Eg_hull_d ω X j d β Y)
    (dc : M.mem d χ) (high : Eg_cofinal_d ω X j d χ) (bound : Eg_bound_d ω X j d β χ)
    (trace : Eg_trace_d ω d β X j F) :
    Ra_card_d χ X ∧ Ra_agree_d χ X Y ∧ Ra_local_size_d χ β X ∧ ∃ b V, M.mem d b ∧ M.mem b χ ∧
      Ra_card_d b X ∧ Ra_local_size_d d b X ∧ M.IsLimitOrdinal b ∧
      InnerModel.Ja_value_d A b V ∧ Ra_height_d b V ∧ Ra_agree_d d V X ∧
      (∀ z, M.mem z β → ∀ T, M.mem T V → ∃ P, M.mem P X ∧ Eg_piece_d ω z F T P) ∧
      ∀ n, M.mem n ω → ∀ a, Co_inj0_d n β a → ∀ x, M.mem x V → Eg_arity_d d n x →
        (Eg_hit_d F a x ↔ ∃ ξ γ, Eg_star_d ω A A d b χ β F ξ γ a x) := by
  have ob := card.2.1
  have oc := ob.mem cb
  obtain_dep ⟨ba,lim,W,lw,ht,low,cut⟩ :=
    card.successor_level_l Z hw (high.limit_l oc dc) oy ly cb small acc
  obtain rfl := ja_value_unique_l K lx lw
  have same := cut.agree_l Z hw lim lx ht cb low
  have base := ja_generated_source_l Z hw ob lx crit.source
  have cy := span.cardinal_l Z hw base emb crit (ja_value_trans_l K ly) high ob cb bound
  have cx : Ra_card_d χ X := by
    refine ⟨same.index,oc,?_⟩
    rintro i ic ⟨f,fx,num⟩
    exact cy.2.2 i ic ⟨f,same.sub _ fx,num⟩
  obtain_dep ⟨b,db,_,bc,size⟩ :=
    ja_internal_next_l Z ob lx crit.ordinal crit.source oc cx.1 (cx.2.2 d dc)
  have ax : Ra_acceptable_d k A β := fun i ib => acc i (oy.transitive β ba i ib)
  have gap := crit.natural_above_l Z emb hw ob lx ax db bc size oc dc high
  obtain_dep ⟨_,lb,V,lv,hv,loc,s⟩ := bc.successor_level_l Z hw (crit.limit_l Z emb) ob lx db size ax
  have agree := s.agree_l Z hw lb lv hv db loc
  refine ⟨cx,same,low,b,V,db,gap,bc,size,lb,lv,hv,agree,?_,?_⟩
  · exact fun z zb _ tv => trace.piece_l Z emb crit hw lim lx oy ly same ((ht z).mp zb).1
      (ob.transitive z zb) agree.sub agree.small tv
  · exact fun _ nw _ inj _ xv => trace.star_iff_l Z hw emb crit lim lx ht oy ly same
      (ob.transitive χ cb) lb lv hv agree nw inj xv

end YesMetaZFC.SetTheory.LargeCardinal

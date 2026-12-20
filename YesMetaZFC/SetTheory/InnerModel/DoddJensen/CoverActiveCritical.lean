import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveCounting

/-! # 早期临界点在提升下的大小和共尾性

较早层 A 上的短函数在其临界点 c 以下有界。从终点截回 A 后，
这同时给出 j*(c) 的大小上界以及 j* 在 c 处的连续性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} {ω θ μ τ d X U i c A P T V R η L a W N j Ξ b : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
variable (t : Dj_collapse_m k R η L a W N j Ξ)
include t

/-- 任一点在源端的所有低输出若有共同界，商点也在该界的像以下。 -/
theoremₛ Dj_collapse_m.continuous_l (cb : Rd_entry_d c b t.g)
    (bounded : ∀ ⦃v f⦄, M.mem v η → M.mem f Ξ → Fn0_d v W f →
      ∃ u, M.mem u c ∧ ∀ i y, Rd_entry_d i y f → M.mem y c → M.mem y u) :
    ∀ z, M.mem z b → ∃ u w, M.mem u c ∧ Rd_entry_d u w t.g ∧ M.mem z w := by
  intro z zb
  obtain_dep ⟨s,f,fw,fz⟩ := t.onto_l Z
    (t.iso.transitive b (t.map.inject.1.output_mem_of_pairMember cb) z zb)
  let x : Dj_val_m s := ⟨f,z,fw,fz⟩
  obtain ⟨fn,fa⟩ := (s.win.pool f).mp fw
  obtain_dep ⟨u,uc,all⟩ := bounded s.low fa fn
  have uw := ja_value_trans_l (ZF.models_kpi_l Z) t.family.level c
    (t.map.inject.1.input_mem_of_pairMember cb) u uc
  obtain_dep ⟨w,_,edge⟩ := t.map.inject.1.2.2 u uw
  have both := s.win.inter_l Z (x.below_l Z cb zb) (t.at_constant_l Z x edge)
  obtain_dep ⟨l,lv,small,read⟩ := s.win.realize_l Z (s.win.principal_l Z s.coord) both
  obtain_dep ⟨y,_,ly⟩ := x.row_l lv
  exact ⟨u,w,uc,edge,(read y ly).mp (all l y ly (small y ly))⟩

theoremₛ Dj_collapse_m.ord_l (cb : Rd_entry_d c b t.g) (oc : M.IsOrdinal c) : M.IsOrdinal b := by
  transferₛ from oc via t.map.delta using [cb] reading KP.ord0_sat_l

theoremₛ Dj_collapse_m.mem_l {x y} (xy : Rd_entry_d x y t.g) (cb : Rd_entry_d c b t.g)
    (xc : M.mem x c) : M.mem y b := by
  transferₛ from xc via t.map.delta using [xy,cb] reading Formula.satisfies_mem_iff

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (wt : M.mem ω θ) (reg : M.IsRegularCardinal I θ)
  (run : Dj_iterate_d k d X U θ θ T V)
include hw wt reg run

theoremₛ Dj_iterate_d.small_club_l (mt : M.mem μ θ) (size : M.CardinalLessOrEqual I X μ) :
    ∃ E, Oc_club_d θ E ∧ ∀ i, M.mem i E → ∃ A P, Dj_iterate_d k d X U i i A P ∧
      ∃ ν, M.mem ν θ ∧ M.CardinalLessOrEqual I A ν := by
  obtain_dep ⟨α,L,Q,G,K,F,_,_,_,rec',last⟩ := run
  have h := (dj_history0_iff_l k).mp rec'
  obtain_dep ⟨E,cl,fix⟩ := h.fixed_club_l Z hw wt reg last.1
  refine ⟨E,cl,fun i ie => ?_⟩
  obtain_dep ⟨A,P,_,_,si⟩ := h.at_index_l (fix i ie)
  exact ⟨A,P,h.iterate_l Z si,h.small_stage_l C hw wt reg mt size (cl.1.1 i ie) si⟩

theoremₛ Dj_collapse_m.critical_l (t : Dj_collapse_m k R η L a W N j Ξ)
    (sub : M.MemberSubset Ξ T) (it : M.mem i θ) (early : Dj_iterate_d k d X U i c A P)
    (ec : M.MemberSubset η c) (cb : Rd_entry_d c b t.g) (tt : M.mem τ θ)
    (coords : ∀ ⦃v e⦄, M.mem v η → Rd_entry_d v e j → M.MemberSubset e τ)
    (mt : M.mem μ θ) (size : M.CardinalLessOrEqual I A μ) :
    M.mem b θ ∧ ∀ z, M.mem z b → ∃ u w, M.mem u c ∧ Rd_entry_d u w t.g ∧ M.mem z w := by
  have clip {v f} (ve : M.mem v η) (fa : M.mem f Ξ) (fn : Fn0_d v W f) :=
    early.clip_l Z run it (ec v ve) (sub f fa) fn
  refine ⟨?_,t.continuous_l Z cb ?_⟩
  · obtainₛ Q,prod := ⟪A ×ₖ τ⟫
    obtain_dep ⟨_,cnt⟩ := t.count_l C cb prod coords fun _ _ => clip
    obtain_dep ⟨ν,nt,inf,⟨_,mn⟩,tn⟩ := ZF.common_cardinal_l I Z reg.isCardinal.1 wt mt tt
    obtain_dep ⟨_,am⟩ := size
    obtain_dep ⟨_,qn⟩ := ZF.infinite_product_l I Z hw inf (ZF.exists_compositionInjection Z I am mn) tn prod
    obtain_dep ⟨_,bn⟩ := ZF.exists_compositionInjection Z I cnt qn
    have ob := t.ord_l Z cb early.stage_l.ordinal
    have no (le : M.MemberSubset θ b) : False := by
      obtainₛ _,inc := ⟪θ ↪ b⟫ using I via le
      exact ZF.cardinal_not_le_member_l I Z reg.isCardinal nt (ZF.exists_compositionInjection Z I inc bn)
    rcases KP.ordinal_trichotomy_l k ob reg.isCardinal.1 with rfl | lt | gt
    · exact (no fun _ h => h).elim
    · exact lt
    · exact (no (ob.transitive _ gt)).elim
  · intro v f ve fa fn
    obtain_dep ⟨p,pa,val⟩ := clip ve fa fn
    exact val.bound_l Z early.stage_l (ec v ve) pa fn

end YesMetaZFC.SetTheory.InnerModel

import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedEdge
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedSpace
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalCardinal

/-! # 低层索引图实现的小值域分色
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e j d g P i a b r A n t h H D D' F p E B : M.Domain}
variable {L Q U U' ρ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

private set_predicate Eb_color_d / eb_color_m (D h i P) in M :=
  ⟪∀ t ∈ D, t ∈ P ↔ rd_entry0_sat_l(t,i,h)⟫

private theoremₛ eb_color_delta_l {l} (D h i P : Term l) : (eb_color_m D h i P).IsDelta0 :=
  .forallMem _ (.iff (.mem ..) (rd_entry0_delta_l ..))

include Z in
/-- 颜色数小于临界点时，支撑 a 在像中取得的颜色已被固定。
拉回该色类即得一个正集。分色函数只需在作用段中。 -/
theoremₛ Eg_edge_d.color_l (hw : M.IsOmega ω)
    (ob : M.IsOrdinal b) (lh : InnerModel.Ja_value_d A b H)
    (cl : Rd_closed_d X) (agree : Ra_agree_d d H X)
    (edge : Eg_edge_d k ω H Y j d L F) (fun' : Em_source_d ω d L X F)
    (nw : M.mem n ω) (inj : Co_inj0_d n L a) (au : Rd_entry_d a U F)
    (sp : Ep_space_d d n D) (rd : M.mem r d) (hx : M.mem h X) (fn : Fn0_d D r h) :
    ∃ i P, M.mem i r ∧ M.mem P U ∧ ∀ t, M.mem t P → Rd_entry_d t i h := by
  haveₛ⟨e,crit,sub⟩ := edge.critical
  have map := edge.map
  haveₛ⟨D',E,dh,sp',de,high⟩ := edge.src.spaces_l Z hw map crit.image nw
  have same := Z.1.eq_of_same_members D' D fun t => (sp' _).trans (sp _).symm
  subst D'
  have rh := edge.src.transitive _ agree.index _ rd
  haveₛ⟨B,bh,prod⟩ := ja_prod_l k edge.src.closed dh rh
  have hh := agree.subset_l k edge.src.closed cl bh hx fun p ph => (prod p).mpr (fn.1 _ ph)
  haveₛ⟨g,_,hg⟩ := map.inject.1.2.2 h hh
  have fg : Fn0_d E r g := by
    transferₛ from fn via map.delta using [de,crit.fixed _ rd,hg,fn0_delta_l] reading fn0_sat_l
  have ae := (high a).mpr (inj.1.mono_target_l sub)
  haveₛ⟨i,ir,ai⟩ := fg.2.1 _ ae
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ set! (t i h) ⟪⌜rd_entry0_m⌝ₚ(t,i,h)⟫
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ := envₛ[i,h]
  have ih := edge.src.transitive _ rh _ ir
  haveₛ⟨P,ph,read⟩ := ja_separation_l Z ob lh dh φ ρ (by rowₛ)
  have eq t : M.mem t P ↔ M.mem t D ∧ Rd_entry_d t i h :=
    (read t).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l Z.1 ..)
  have law : Eb_color_d D h i P := fun t td => (eq _).trans (and_iff_right td)
  haveₛ⟨Q,_,pq⟩ := map.inject.1.2.2 P ph
  have val : Eb_color_d E g i Q := by
    transferₛ from law via map.delta using [de,hg,crit.fixed _ (crit.ordinal.transitive _ rd _ ir),pq,
      eb_color_delta_l] reading eb_color_sat_l
  haveₛ⟨U',au',pu⟩ := (edge.trace n nw a inj P ph).mpr
    ⟨fun t tp => (sp _).mp ((eq _).mp tp).1,Q,pq,(val a ae).mpr ai⟩
  exact ⟨i,P,ir,fun'.function _ _ _ au' au ▸ pu,fun t tp => ((eq _).mp tp).2⟩

end YesMetaZFC.SetTheory.LargeCardinal

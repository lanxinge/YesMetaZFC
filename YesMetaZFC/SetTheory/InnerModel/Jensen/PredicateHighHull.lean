import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHighCollapse
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHullDerivation
import YesMetaZFC.SetTheory.Collapse.Mostowski

/-! # 在高共尾度层内作规范子壳和实际坍塌

较早的传递载体与谓词属于本层时，其规范良序属于本层。小种子的整个壳、
传递坍塌以及坍塌函数也留在本层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω κ F b B X V H Y f : M.Domain}

theorem Rd_closed_d.with_pred_l (k : M.Models KP) (cl : Rd_closed_d B) (vb : M.mem V B) :
    Ra_closed_d V B := by
  refine ⟨cl, fun x xb y cut => ?_⟩
  obtain_dep ⟨A, ab, diff⟩ := cl.exists_l k .diff xb vb xb
  apply cl .diff x A x xb ab xb y
  intro z
  refine (ra_cut_iff_l.mp cut z).trans ⟨fun p => ⟨p.1, fun za => ((diff z).mp za).2 p.2⟩, ?_⟩
  exact fun p => ⟨p.1, Classical.byContradiction fun n => p.2 ((diff z).mpr ⟨p.1, n⟩)⟩

theorem Ra_order_value_d.mem_l (K : M.Models KPi) {a L : M.Domain}
    (cl : Rd_closed_d B) (tr : M.TransitiveSet B) (vb : M.mem V B) (xb : M.mem X B)
    (oa : M.IsOrdinal a) (order : Ra_order_value_d V a X L) : M.mem L B := by
  obtain_dep ⟨p, rec', pair⟩ := order
  obtain_dep ⟨T, tb, tt, pt, _⟩ := ra_order_history_in_l K
    (cl.with_pred_l (KPi.models_iff_l.mp K).1 vb) tr xb oa rec' pair
  exact tr T tb L (po_pair_bound_l tt pt pair).2

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Ra_high_d
variable (h : Ra_high_d k κ F b B)
include h

theorem mostowski_l (ok : M.IsOrdinal κ) (hb : M.mem H B) (size : M.CardinalLessOrEqual I H κ)
    (ty : M.TransitiveSet Y) (g : Mc_map_d H Y f) : M.mem Y B ∧ M.mem f B := by
  obtain_dep ⟨R, rb, rel⟩ := (ja_value_closed_l K h.limit.1 h.level).1.exists_l k .mem hb hb hb
  have edge a c : Rd_entry_d a c R ↔ M.mem a H ∧ M.mem c H ∧ M.mem a c := by
    constructor
    · rintro ⟨p, tag, pr⟩
      obtain_dep ⟨x, y, xh, yh, xy, tag'⟩ := (rel p).mp pr
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag tag'
      exact ⟨xh, yh, xy⟩
    · intro s
      obtain_dep ⟨p, tag⟩ := I.total a c
      exact ⟨p, tag, (rel p).mpr ⟨a, c, s.1, s.2.1, s.2.2, tag⟩⟩
  have graph : Wc_graph_d H R f := by
    refine ⟨(fn0_function_l k g.function).1.1, ?_⟩
    intro a x ax
    obtain ⟨ah, xy⟩ := g.function.bound_l ax
    refine ⟨ah, fun c ch _ => (g.function.2.1 c ch).imp fun _ h => h.2, fun y => ⟨?_, ?_⟩⟩
    · intro yx
      obtain_dep ⟨c, cy⟩ := g.onto y (ty x xy y yx)
      have ch := (g.function.bound_l cy).1
      exact ⟨c, ch, (edge c a).mpr ⟨ch, ah, (g.member c a y x cy ax).mpr yx⟩, cy⟩
    · rintro ⟨c, _, ca, cy⟩
      exact (g.member c a y x cy ax).mp ((edge c a).mp ca).2.2
  balance [h.collapse_l, (wf_of_collapse_l Z g.function graph), g.function, g.onto]

theorem hull_l {α a L T : M.Domain} (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω κ)
    (wb : M.mem ω B) (vb : M.mem V B) (xb : M.mem X B) (tb : M.mem T B)
    (oa : M.IsOrdinal a) (lev : Ja_value_d V a X) (wx : M.MemberSubset ω X)
    (oα : M.IsOrdinal α) (ord : Ra_order_value_d V α X L)
    (tk : M.CardinalLessOrEqual I T κ) (hull : Ra_sw_hull_d k ω V X L T H) :
    M.mem H B ∧ M.CardinalLessOrEqual I H κ := by
  have lb := ord.mem_l K (ja_value_closed_l K h.limit.1 h.level).1 (ja_value_trans_l K h.level) vb xb oα
  obtain_dep ⟨_, _, _, _, fn, _, _, _, _, _, _, fc⟩ := hull.chain_l Z hw oα ord
  exact ⟨hull.inside_l Z hw oα ord h.limit.1 h.level wb vb xb lb tb (ja_value_trans_l K lev)
    (ja_value_closed_l K oa lev).1 wx, ZFC.fc_hull_bound_l I C hw inf fn inf.2 tk fc⟩

end Ra_high_d

end YesMetaZFC.SetTheory.InnerModel

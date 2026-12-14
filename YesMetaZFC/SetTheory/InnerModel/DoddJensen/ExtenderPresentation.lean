import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderCollapse
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureShift
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseKey

/-! # 迭代根箭头与落在 K 中的表示
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X U δ Y V j A G : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (l : M.Models KP) in
/-- 由实际历史读出首尾载体、测度和过渡图。 -/
set_predicate Dj_leg_d / dj_leg_m (κ X U δ Y V j) in M using l, l.1 :=
  ⟪∃ α L Q G K P o i c R d S, Dj_history0_d(κ,X,U,α,L,Q,G,K,P) ∧
    Formula.satisfies_isEmpty_iff(o) ∧ Dj_at_d(Q,K,P,o,κ,X,U,c,R) ∧
    Dj_at_d(Q,K,P,i,δ,Y,V,d,S) ∧ It_map_d(G,o,i,j)⟫

variable (l : M.Models KP) in
/-- 下一次扩张只需有界初等图，保留目标层和实际测度的 K 成员证书。 -/
set_predicate Dj_present_d / dj_present_m (ω κ X U δ Y V j A) in M using l, l.1 :=
  ⟪(∃ a, KP.ord0_sat_l(a) ∧ Ja_value_d(U,a,X)) ∧
    (∃ b, KP.ord0_sat_l(b) ∧ Ja_value_d(V,b,Y)) ∧ U ⊆ X ∧ V ⊆ Y ∧
    Dj_core_d(ω,Y) ∧ Dj_core_d(ω,V) ∧ Ra_fin_map0_d(X,U,Y,V,j) ∧ rd_entry0_sat_l(κ,δ,j) ∧
    (∀ x ∈ κ, rd_entry0_sat_l(x,x,j)) ∧ ∀ y, y ∈ A ↔ ∃ x, rd_entry0_sat_l(x,y,j)⟫

theoremₛ Dj_iterate_d.leg_l {i} (p : Dj_iterate_d k κ X U i δ Y V) :
    ∃ j, Dj_leg_d k κ X U δ Y V j := by
  obtain_dep ⟨α, L, Q, G, K', P, d, S, si, hist, last⟩ := p
  have h := (dj_history0_iff_l k).mp hist
  obtainₛ o, zero := ⟪∅[M]⟫
  have hi := si.predecessor_mem
  have ord := h.diagram.order.ordinal
  have ho := ord.empty_mem_of_nonempty k ⟨i, hi⟩ zero
  obtain_dep ⟨c, R, first⟩ := h.root_at_l ⟨i, hi⟩ zero
  obtain_dep ⟨f, fi⟩ := h.map_l ho hi ((ord.compare_eq_l Z.1 ho hi).imp_right fun t => t.resolve_right (zero i))
  exact ⟨f, α, L, Q, G, K', P, o, i, c, R, d, S, hist, zero, first, last, fi⟩

theoremₛ Dj_leg_d.base_l (leg : Dj_leg_d k κ X U δ Y V j) (ux : M.MemberSubset U X) :
    Dj_base_d k κ X U δ Y V j ∧ M.MemberSubset V Y ∧ Ra_level_d V Y ∧
      ∀ x, M.mem x κ → Rd_entry_d x x j := by
  obtain_dep ⟨_, _, _, _, _, _, o, i, c, R, d, S, hist, _, so, si, map⟩ := leg
  have h := (dj_history0_iff_l k).mp hist
  have src := h.trace_model_l Z ux so
  have dst := h.trace_model_l Z ux si
  have st := (h.stages o κ X U c R so).1
  have en := (h.stages i δ Y V d S si).1
  have g := (h.elementary_l Z).arrows o i j c X U R d Y V S map so.2.2.1 si.2.2.1 src.2 dst.2
  obtain_dep ⟨_, _, ly⟩ := en.level
  exact ⟨⟨st.level, ja_value_trans_l K ly, ⟨c, R, d, S, src.2, dst.2, g.s0_l I⟩,
    h.critical o i j κ δ map so.1 si.1⟩, dst.2.2.1, en.level, fun x xk => h.fixed_l Z map so.1 xk⟩

theoremₛ Dj_leg_d.present_l (leg ux)
    (cy : Dj_core_d k ω Y) (cv : Dj_core_d k ω V) :
    ∃ A, Dj_present_d k ω κ X U δ Y V j A := by
  obtain ⟨s, vy, ly, fixed⟩ := leg.base_l Z ux
  obtain_dep ⟨_, _, _, _, src, dst, g⟩ := s.graph
  obtain_dep ⟨_, _, lx⟩ := s.level
  obtainₛ A, ran := ⟪ranₛ(j)⟫ via g.inject.1
  exact ⟨A, s.level, ly, ux, vy, cy, cv,
    (ra_fin_map_iff_l k).mpr (g.fin_map_l k src dst (ja_value_trans_l K lx) s.trans), s.move, fixed, ran⟩

theoremₛ Dj_present_d.base_l (p : Dj_present_d k ω κ X U δ Y V j A) :
    Dj_base_d k κ X U δ Y V j ∧ Ra_level_d V Y ∧ Dj_core_d k ω Y ∧ Dj_core_d k ω V ∧
      (∀ x, M.mem x κ → Rd_entry_d x x j) ∧ (∀ y, M.mem y A ↔ ∃ x, Rd_entry_d x y j) := by
  obtain ⟨lx, ly, ux, vy, cy, cv, code, move, fix, ran⟩ := p
  have g := (ra_fin_map_iff_l k).mp code
  obtain_dep ⟨c, R, src⟩ := spred_exists_l I Z ⟨κ, g.inject.1.input_mem_of_pairMember move⟩ ux
  obtain_dep ⟨d, S, dst⟩ := spred_exists_l I Z ⟨δ, g.inject.1.output_mem_of_pairMember move⟩ vy
  have ty := ly.elim fun _ h => ja_value_trans_l K h.2
  exact ⟨⟨lx, ty, ⟨c, R, d, S, src, dst, g.s0_l Z lx ty src dst⟩, move⟩, ly, cy, cv, fix, ran⟩

end YesMetaZFC.SetTheory.InnerModel

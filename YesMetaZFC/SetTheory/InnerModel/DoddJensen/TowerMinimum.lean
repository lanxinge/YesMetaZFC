import YesMetaZFC.SetTheory.InnerModel.DoddJensen.TowerWitness

/-! # 存在投影的保真性与像内最小见证
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {Λ ω κ L U δ V j X Y H : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (e : Extensional M) in
/-- 关系复合中的中间项在指定载体中取值。 -/
set_predicate Dj_middle_d / dj_middle_m (D R S x y) in M using e :=
  ⟪∃ z ∈ D, rd_entry0_sat_l(x,z,R) ∧ rd_entry0_sat_l(z,y,S)⟫

theoremₛ dj_middle_delta_l {n} (D R S x y : Term n) : (dj_middle_m D R S x y).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))

structure Dj_minima_d (k : M.Models KP) (Λ D A P Q : M.Domain) : Prop where
  order : ∃ O, M.mem O Λ ∧ M.IsSetCodedWellOrder (kp_pair_l k) O D ∧
    ∀ x y, M.mem x A → M.mem y A → Dj_middle_d D P Q x y →
      ∃ u, M.mem u A ∧ Rd_entry_d x u P ∧ Rd_entry_d u y Q ∧
        ∀ v, M.mem v D → Rd_entry_d v u O → Rd_entry_d x v P → ¬ Rd_entry_d v y Q

namespace Dj_tower_d
variable (t : Dj_tower_d k Λ ω κ L U δ V j X Y H)
include t

variable {a b : Dj_node_m ω H} {R S P Q P' Q' : M.Domain} (ab : M.SuccessorOf b.i a.i)
  (l : Dj_transport_d a.p R P) (r : Dj_transport_d a.p S Q)
  (hl : Dj_law_d δ j a.G a.F P P') (hr : Dj_law_d δ j a.G a.F Q Q')
  (l' : Dj_transport_d b.p R P') (r' : Dj_transport_d b.p S Q')
include ab l r hl hr l' r'

theoremₛ middle_l {x y u v} (xu : Rd_entry_d x u b.p) (yv : Rd_entry_d y v b.p) :
    Dj_middle_d L R S x y ↔ Dj_middle_d b.D P' Q' u v := by
  constructor
  · rintro ⟨w, wl, xw, wy⟩
    obtain_dep ⟨z, zd, wz⟩ := ((t.base_l Z b).inject_l Z).1.2.2 w wl
    exact ⟨z, zd, (l' x w u z xu wz).mp xw, (r' w y z v wz yv).mp wy⟩
  · rintro ⟨z, zd, uz, zv⟩
    obtain_dep ⟨w, wl, xw, wy, _⟩ := t.reflect_l Z ab l r hl hr xu yv xu zd uz zv
    exact ⟨w, wl, xw, wy⟩

/-- 最小性只需在一个止于原像点的良序初段上检验。若目标有更小的解，
带初段限制的反射就会给出更小的原解。 -/
theoremₛ minima_l : Dj_minima_d k Λ b.D b.A P' Q' := by
  obtain ⟨p, lev, cd, cw, _, ran⟩ := (t.present_l Z b).base_l Z
  obtain_dep ⟨m, om, lm⟩ := p.level
  obtain_dep ⟨n, on', ln⟩ := lev
  obtain_dep ⟨α, B, oa, lb⟩ := ja_order_rep_l Z om lm
  obtain_dep ⟨β, O, ob, lo, co⟩ := t.host.order_l Z cd cw on' ln
  have wo := (ra_order_coherence_l K oa lb).2.1
  refine ⟨O, co, (ra_order_coherence_l K ob lo).2.1, ?_⟩
  intro u v ua va ex
  obtain_dep ⟨x, xu⟩ := (ran u).mp ua
  obtain_dep ⟨y, yv⟩ := (ran v).mp va
  have old := (t.middle_l Z ab l r hl hr l' r' xu yv).mpr ex
  obtainₛ A, read := ⟪w ∈ L | rd_entry0_sat_l(x, w, R) ∧ rd_entry0_sat_l(w, y, S)⟫ via₀ k
  obtain_dep ⟨w, wa, least⟩ := wo.least A (fun z za => ((read z).mp za).1) (old.imp fun z => (read z).mpr)
  obtain ⟨wl, xw, wy⟩ := (read w).mp wa
  obtain_dep ⟨z, _, wz⟩ := (p.inject_l Z).1.2.2 w wl
  refine ⟨z, (ran z).mpr ⟨w, wz⟩, (l' x w u z xu wz).mp xw, (r' w y z v wz yv).mp wy, ?_⟩
  intro z' zd lt uz zv
  obtain_dep ⟨D, E, de, first, last⟩ := p.predecessors_l Z om lm on' ln oa lb ob lo wz
  obtain_dep ⟨w', wl', xw', wy', below⟩ := t.reflect_l Z ab l r hl hr xu yv de zd uz zv
  have less := (first w').mp (below ((last z').mpr lt))
  rcases least w' ((read w').mpr ⟨wl', xw', wy'⟩) with eq | gt
  · exact wo.linear.2.1.1 w wl (Z.1.eq_of_same_members w w' eq ▸ less)
  · exact wo.linear.2.1.1 w wl (wo.linear.2.1.2 w wl w' wl' w wl gt less)

end Dj_tower_d

end YesMetaZFC.SetTheory.InnerModel

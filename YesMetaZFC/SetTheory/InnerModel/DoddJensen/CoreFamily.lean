import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreModel

/-! # 一族鼠模型在同一序数处的迭代

把历史送到传递模型外，用唯一性识别同一目标。这样能在只满足 ZF 的
相对类中同时收集所有目标及其测度，不需要假定两边的 club 滤子相同。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

theorem Dj_iterate_d.unique_l (Z : M.Models ZF) {D X U i a Y V b B W : M.Domain}
    (p : Dj_iterate_d (ZF.modelsKP Z) D X U i a Y V)
    (q : Dj_iterate_d (ZF.modelsKP Z) D X U i b B W) : a = b ∧ Y = B ∧ V = W := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨α, _, _, _, _, _, c, _, sa, h, x⟩ := p
  obtain_dep ⟨β, _, _, _, _, _, d, _, sb, g, y⟩ := q
  obtain rfl := sa.eq Z.1 sb
  have hp := (dj_history0_iff_l k).mp h
  obtain ⟨_, rfl, _, rfl, rfl⟩ := hp.unique_l Z ((dj_history0_iff_l k).mp g)
  obtain rfl := hp.diagram.model_function.2 i c d x.2.2.1 y.2.2.1
  exact ⟨hp.index_function.2 i a b x.1 y.1,
    (smdl_unique_l (kp_pair_l k) ((smdl0_iff_l k).mp x.2.2.2) ((smdl0_iff_l k).mp y.2.2.2)).1,
    hp.measure_function.2 i V W x.2.1 y.2.1⟩

theorem Dj_iterate_d.image_l (k : M.Models KP) (l : N.Models KP) (e : M.Domain → N.Domain)
    (ei : Function.Injective e) (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {D X U i a Y V : M.Domain} (p : Dj_iterate_d k D X U i a Y V) :
    Dj_iterate_d l (e D) (e X) (e U) (e i) (e a) (e Y) (e V) := by
  obtain_dep ⟨α, L, Q, G, K, T, c, R, sa, h, ia, iV, ic, mdl⟩ := p
  have entry {x y F : M.Domain} := (image_entry_iff_l e ei full (KP.exists_pair k) l.1 x y F).mp
  exact ⟨e α, e L, e Q, e G, e K, e T, e c, e R, (image_successor_iff_l k l.1 e ei full).mp sa,
    (dj_history0_iff_l l).mpr (((dj_history0_iff_l k).mp h).image_l k l e ei full),
    entry ia, entry iV, entry ic, (smdl0_iff_l l).mpr (image_smdl_l e ei full k l ((smdl0_iff_l k).mp mdl))⟩

variable (k : M.Models KP) in
set_predicate Dj_target_d / dj_target_m (i s Y V) in M using k, k.1 :=
  ⟪∃ D X U a, Rd_triple_d(s,D,X,U) ∧ Dj_iterate_d(D,X,U,i,a,Y,V)⟫

theorem Dj_target_d.unique_l (Z : M.Models ZF) {i s Y V B W : M.Domain}
    (p : Dj_target_d (ZF.modelsKP Z) i s Y V)
    (q : Dj_target_d (ZF.modelsKP Z) i s B W) : Y = B ∧ V = W := by
  obtain_dep ⟨_, _, _, _, sx, x⟩ := p
  obtain_dep ⟨_, _, _, _, sy, y⟩ := q
  obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l sx sy
  exact (x.unique_l Z y).2

theorem Dj_target_d.image_l (k : M.Models KP) (l : N.Models KP) (e : M.Domain → N.Domain)
    (ei : Function.Injective e) (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {i s Y V : M.Domain} (p : Dj_target_d k i s Y V) : Dj_target_d l (e i) (e s) (e Y) (e V) := by
  obtain_dep ⟨D, X, U, a, ⟨t, ht, gt⟩, h⟩ := p
  exact ⟨e D, e X, e U, e a, ⟨e t, image_kpair_l e full ht, image_kpair_l e full gt⟩,
    h.image_l k l e ei full⟩

variable (k : M.Models KP) in
private set_predicate Dj_iter_carrier_d / dj_iter_carrier_m (i s Y) in M using k :=
  ⟪∃ V, Dj_target_d(i,s,Y,V)⟫

variable (k : M.Models KP) in
private set_predicate Dj_iter_measure_d / dj_iter_measure_m (i s V) in M using k :=
  ⟪∃ Y, Dj_target_d(i,s,Y,V)⟫

section
variable (Z : M.Models ZF) {ω i A : M.Domain}
local_alias "k" => ZF.modelsKP Z

theorem Dj_mouse_code_d.target_l {s : M.Domain} (m : Dj_mouse_code_d k ω s) (oi : M.IsOrdinal i) :
    ∃ Y V, Dj_target_d k i s Y V := by
  obtain_dep ⟨D, X, U, code, mouse⟩ := m
  obtain_dep ⟨α, L, Q, G, K, T, suc, h⟩ := mouse.2.1.at_l oi
  obtain_dep ⟨a, Y, V, c, R, t⟩ := h.at_l suc.predecessor_mem
  exact ⟨Y, V, D, X, U, a, code, α, L, Q, G, K, T, c, R, suc, (dj_history0_iff_l k).mpr h, t⟩

/-- 在给定阶段分别收集载体并与测度并。 -/
theorem dj_target_unions_l (oi : M.IsOrdinal i) (fam : ∀ s, M.mem s A → Dj_mouse_code_d k ω s) :
    ∃ B W, (∀ x, M.mem x B ↔ ∃ s Y V, M.mem s A ∧ Dj_target_d k i s Y V ∧ M.mem x Y) ∧
      ∀ x, M.mem x W ↔ ∃ s Y V, M.mem s A ∧ Dj_target_d k i s Y V ∧ M.mem x V := by
  have total s hs := (fam s hs).target_l Z oi
  let ρ : Env M 1 := ⟨fun _ => i, fun _ => i⟩
  let φ : BinarySchema 1 := ⟨closedₛ dj_iter_carrier_m (.bound 2) (.bound 1) .newest⟩
  let ψ : BinarySchema 1 := ⟨closedₛ dj_iter_measure_m (.bound 2) (.bound 1) .newest⟩
  have left s Y : φ.denote ρ s Y ↔ ∃ V, Dj_target_d k i s Y V := readₛ dj_iter_carrier_sat_l k ..
  have right s V : ψ.denote ρ s V ↔ ∃ Y, Dj_target_d k i s Y V := readₛ dj_iter_measure_sat_l k ..
  obtain_dep ⟨P, hp⟩ := ZF.exists_functionalImageOn Z φ ρ A
    (fun s hs => (total s hs).imp fun Y => (left s Y).mpr) (by
      intro s _ Y B u v
      obtain_dep ⟨_, x⟩ := (left s Y).mp u
      obtain_dep ⟨_, y⟩ := (left s B).mp v
      exact (x.unique_l Z y).1)
  obtain_dep ⟨Q, hq⟩ := ZF.exists_functionalImageOn Z ψ ρ A (by
    intro s hs
    obtain_dep ⟨Y, V, t⟩ := total s hs
    exact ⟨V, (right s V).mpr ⟨Y, t⟩⟩) (by
      intro s _ V W u v
      obtain_dep ⟨_, x⟩ := (right s V).mp u
      obtain_dep ⟨_, y⟩ := (right s W).mp v
      exact (x.unique_l Z y).2)
  obtain_dep ⟨B, un⟩ := KP.exists_union k P
  obtain_dep ⟨W, uw⟩ := KP.exists_union k Q
  refine ⟨B, W, fun x => (un x).trans ⟨?_, ?_⟩, fun x => (uw x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨Y, yp, xy⟩
    obtain_dep ⟨s, sa, sy⟩ := (hp Y).mp yp
    obtain_dep ⟨V, t⟩ := (left s Y).mp sy
    exact ⟨s, Y, V, sa, t, xy⟩
  · rintro ⟨s, Y, V, sa, t, xy⟩
    exact ⟨Y, (hp Y).mpr ⟨s, sa, (left s Y).mpr ⟨V, t⟩⟩, xy⟩
  · rintro ⟨V, vq, xv⟩
    obtain_dep ⟨s, sa, sv⟩ := (hq V).mp vq
    obtain_dep ⟨Y, t⟩ := (right s V).mp sv
    exact ⟨s, Y, V, sa, t, xv⟩
  · rintro ⟨s, Y, V, sa, t, xv⟩
    exact ⟨V, (hq V).mpr ⟨s, sa, (right s V).mpr ⟨Y, t⟩⟩, xv⟩

end
end YesMetaZFC.SetTheory.InnerModel

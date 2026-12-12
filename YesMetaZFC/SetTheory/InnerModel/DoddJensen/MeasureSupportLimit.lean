import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureSupportEdge
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportClub

/-! # 有限支撑给出规范直极限良基

给原商类选一个阶段代表及其原层支撑项。比较两类时，把代表移到共同阶段，
原支撑项保持不变。共同阶段的真实隶属于是给出一条测度一集上的支撑边。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (Z : M.Models ZF) in
private set_predicate Dj_limit_label_d / dj_limit_label_m (ω κ X K G o q B t) in M using Z, Z.1 :=
  ⟪∃ u i x b p, Rd_entry_d(u,B,q) ∧ kpair0_sat_l(u,i,x) ∧ Rd_entry_d(i,b,K) ∧ It_map_d(G,o,i,p) ∧
    Dj_label_d(ω,κ,X,K,i,b,p,x,t)⟫

namespace Dj_history_d
variable (Z : M.Models ZFC)
local_alias "z" => ZFC.models_zf_l Z
local_alias "k" => ZF.modelsKP z
local_alias "I" => kp_pair_l k
variable {ω κ X U α L Q G K V o c₀ R₀ : M.Domain}
  (h : Dj_history_d k κ X U α L Q G K V)
  (hw : M.IsOmega ω) (sample : Nm_sample_d I ω κ U) (zero : ∀ x, ¬ M.mem x o)
  (so : Dj_at_d Q K V o κ X U c₀ R₀)
include h hw sample zero so

private theorem labeled_edge_l {i a Y N c R p x y t u : M.Domain} (si : Dj_at_d Q K V i a Y N c R)
    (op : It_map_d G o i p) (tx : Dj_label_d z ω κ X K i a p x t) (uy : Dj_label_d z ω κ X K i a p y u)
    (xy : M.mem x y) : ∃ H, M.mem H U ∧ Nm_edge_d z H t u := by
  obtain_dep ⟨n, hn, P, px, A, _, s, A', ts, sp, fa, ss, aa, sx⟩ := tx
  obtain_dep ⟨m, hm, D, dx, B, _, v, B', uv, sd, fb, vv, bb, vy⟩ := uy
  obtain_dep ⟨l, e, q, r, hl, seeds, fq, fr, cs, cv, cover⟩ :=
    ss.merge_l z hw (h.stages i a Y N c R si).1.ordinal hn hm vv
  exact h.measure_edge_l Z hw sample zero so si op hl hn hm sp sd px dx fa fb aa bb
    ts uv seeds.1 seeds.2.1 fq fr cs cv cover (.inl ⟨e, seeds, fun _ => ⟨s, v, x, y, cs, cv, sx, vy, xy⟩⟩)

theorem sample_limit_wf_l {A p H R q c C S E : M.Domain}
    (raw : Dj_limit_raw_d α L Q G A p H R q c C S E) : Wf_rel_d C E := by
  have sys := raw.1
  have lim := raw.2.1
  have ho := (h.index_domain o).mpr ⟨κ, so.1⟩
  have ord := h.diagram.order.ordinal
  have origin i (hi : M.mem i α) := h.map_l ho hi
    ((ord.compare_eq_l z.1 ho hi).imp_right fun t => t.resolve_right (zero i))
  obtain_dep ⟨D, hQ⟩ := it_model_family_l k h.diagram.model_function h.diagram.model_domain
  obtain_dep ⟨J, ran⟩ := ZF.exists_range_of_setFunction z I h.index_function h.index_domain
  obtain_dep ⟨ℓ, un⟩ := KP.exists_union k J
  have ol := Structure.IsOrdinal.of_union k un (fun a ha => by
    obtain_dep ⟨i, ia⟩ := (ran a).mp ha
    obtain_dep ⟨Y, N, d, T, si⟩ := h.at_index_l ia
    exact (h.stages i a Y N d T si).1.ordinal)
  let ρ : Env M 7 := ⟨fun i => [ω,κ,X,K,G,o,q].get i, fun _ => κ⟩
  let φ : BinarySchema 7 := ⟨closedₛ dj_limit_label_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest⟩
  have sat B t : φ.denote ρ B t ↔ Dj_limit_label_d z ω κ X K G o q B t := readₛ dj_limit_label_sat_l z ..
  refine nm_labeled_wf_l Z (X := X) hw ol sample φ ρ ?_ ?_ ?_
  · intro B bc
    obtain_dep ⟨u, ub⟩ := (lim.range B).mp bc
    obtain_dep ⟨i, x, hi, ux, d, Y, T, id, dy, xy⟩ := (sys.tags.nodes u).mp (lim.projection.bound_l ub).1
    obtain_dep ⟨a, Y', N, d', T', si⟩ := h.at_l hi
    have eq := h.diagram.model_function.2 i d d' id si.2.2.1
    subst d'
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M dy ((smdl0_iff_l k).mp si.2.2.2).1
    obtain_dep ⟨g, og⟩ := origin i hi
    obtain_dep ⟨t, tag⟩ := h.supported_l z hw zero si og xy
    exact ⟨t, (sat B t).mpr ⟨u, i, x, a, g, ub, ux, si.1, og, tag⟩⟩
  · intro B t bt
    obtain_dep ⟨_, i, _, a, _, _, _, ia, _, n, hn, P, _, f, _, s, _, tag, sp, ff, seeds, _⟩ := (sat B t).mp bt
    have sub : M.MemberSubset a ℓ := fun x hx => (un x).mpr ⟨a, (ran a).mpr ⟨i, ia⟩, hx⟩
    exact ⟨f, s, n, tag, hn, seeds.1.mono_target_l sub, fun w fw =>
      ff.2.1 w ((sp w).mpr (fn0_function_l k fw))⟩
  · intro B D t u bd bt du
    obtain_dep ⟨v, i, x, a, g, vb, vx, ia, og, tx⟩ := (sat B t).mp bt
    obtain_dep ⟨w, j, y, b, f, wd, wy, jb, of', uy⟩ := (sat D u).mp du
    obtain_dep ⟨l, v', w', vl, wl, vv, ww⟩ := sys.system.common_l
      (lim.projection.bound_l vb).1 (lim.projection.bound_l wd).1
    obtain_dep ⟨x', vx', _⟩ := sys.tags.label_l vl
    obtain_dep ⟨y', wy', _⟩ := sys.tags.label_l wl
    obtain_dep ⟨_, _, r, ir, xx⟩ := (sys.arrows v v' i l x x' vx vx').mp vv
    obtain_dep ⟨_, _, s, js, yy⟩ := (sys.arrows w w' j l y y' wy wy').mp ww
    have hl := (sys.tags.projection.bound_l vl).2
    obtain_dep ⟨a', Y, N, d, T, sl⟩ := h.at_l hl
    obtain_dep ⟨_, _, src⟩ := h.stages l a' Y N d T sl
    obtain_dep ⟨Y₁, N₁, d₁, T₁, si⟩ := h.at_index_l ia
    obtain_dep ⟨Y₂, N₂, d₂, T₂, sj⟩ := h.at_index_l jb
    obtain_dep ⟨p', op⟩ := origin l hl
    have atom := (di_mem_at_l sys.system lim raw.2.2.2.2.1 vb wd vl wl vv ww).mp bd
    have xy := (dj_tag_mem_l k sys.tags hQ sl.2.2.1 src.2 vx' wy' vl wl).mp atom
    balance [h.labeled_edge_l, h.label_image_l]

end Dj_history_d
end YesMetaZFC.SetTheory.InnerModel

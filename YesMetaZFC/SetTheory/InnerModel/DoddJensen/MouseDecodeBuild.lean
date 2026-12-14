import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseDecodeSound

/-! # 规范比较像在高共尾度层内给出完整记录

把程序、历史及坍塌所需的有限多个集合放入同一传递容器。用这一条记录
既能认出鼠模型，也能在不同的候选之间比较其排序数据。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ ζ θ F b B U s r d X V a ρ q z : M.Domain}
  (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

private theoremₛ dj_decode_order_l (L₀ : M.Models KPi) {A Y α L}
    (ob : M.IsOrdinal b) (lb : Ja_value_d F b B) (ab : M.mem A B) (yb : M.mem Y B)
    (oa : M.IsOrdinal α) (order : Ra_order_value_d A α Y L) :
    ∃ p W, M.mem α B ∧ M.mem L B ∧ M.mem p B ∧ M.mem W B ∧
      Ra_order_wit_d A α p W ∧ KPair_d M p Y L := by
  have tr := ja_value_trans_l L₀ lb
  have cl := (ja_value_closed_l L₀ ob lb).1.with_pred_l (KPi.models_iff_l.mp L₀).1 ab
  obtain_dep ⟨p, rec', pair⟩ := order
  obtain_dep ⟨W, wb, tw, pw, matrix⟩ := ra_order_history_in_l L₀ cl tr yb oa rec' pair
  let η := ra_order_env_l A
  obtain_dep ⟨D, _, cert, ad, _⟩ := (rc_matrix_sat_l L₀.1 ra_order_op_s η α p W).mp matrix
  exact ⟨p, W, tr W wb α (tw D cert.domain α ad), tr W wb L (po_pair_bound_l tw pw pair).2,
    tr W wb p pw, wb, (ra_order_wit_read_l η α p W).mpr matrix, pair⟩

variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω κ)
  (next : M.IsHartogsNumber I ζ κ) (zt : M.MemberSubset ζ θ) (level : Dj_high_level_d k κ θ F b B U)
include hw inf next zt level

theoremₛ Dj_key_d.record_l (rt' : M.mem r ζ) (short : Dj_short_d k ω r s)
    (code : Rd_triple_d s d X V) (m : Dj_mouse1_d k ω d X V)
    (key : Dj_key_d k ω θ F d X V a ρ q) (ab : M.mem a b) (sb : M.mem s B) (zb : M.mem z B) :
    ∃ E, M.mem E B ∧ M.TransitiveSet E ∧ M.mem z E ∧ M.mem s E ∧
      M.mem a E ∧ M.mem ρ E ∧ M.mem q E ∧ Dj_decode_d k ω θ r F E a ρ q s := by
  obtain_dep ⟨Y, A, ly, cut, move, rt, qy, orig⟩ := key.origin_l Z code m
  have tr := ja_value_trans_l K level.level
  have cl := ja_value_closed_l K level.limit.1 level.level
  have yb := ja_value_mem_l K ab ly level.level
  have pb := cl.2 Y yb A cut
  have st := move.stage_l
  have ty := ja_value_trans_l K ly
  have rr := next.1.mem rt'
  have wz := (next.2 ω (hw.isOrdinal k)).mpr inf.2
  have wt := zt ω wz
  obtain_dep ⟨H₀, hh⟩ := ZF.h_exists_l I Z (next.isCardinal Z I)
  have short' := short.mono_l (next.1.transitive r rt')
  have sm := (hh s).mp (short'.small_l C hw
    (ZFC.hartogs_regular_l I C hw inf next).isLimitOrdinal wz hh)
  have wy := ty θ st.index ω wt
  have nt := ty ω wy
  have lv := ja_value_trace_l K key.1 ly cut
  obtain_dep ⟨J, jb, hist⟩ := ra_history_local_l Z key.1 lv yb tr (cl.1.with_pred_l k pb)
  obtain_dep ⟨T, α, L, H, tb, hb, size, add, oa, order, hull⟩ :=
    orig.hull_l C hw inf next zt sm level.toRa_high_d st yb pb rt
  obtain_dep ⟨p, W, ob, lb, pt, wb, cert, pair⟩ := dj_decode_order_l K level.limit.1 level.level pb yb oa order
  obtain_dep ⟨_, _, _, g, tag, tx, fn, onto, rel, td, read⟩ := orig.collapse_l Z hw st oa order add hull
  obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l code tag
  have gb := (level.toRa_high_d.mostowski_l C inf.1.1 hb size tx (f := g) ⟨fn, onto, rel⟩).2
  obtain_dep ⟨n, nw, j, ji⟩ := key.2.1
  have jb' := rd_finite_graph_l Z hw cl.1 ⟨Y, yb⟩ (tr q (tr Y yb q qy))
    (tr n (tr Y yb n (nt n nw))) ⟨n, nw, j, ji⟩ ji.1
  let row : Fin 14 → {x // M.mem x B} := fun i =>
    [⟨z, zb⟩, ⟨s, sb⟩, ⟨a, ja_value_ordinals_l K level.limit.1 level.level a ab⟩, ⟨j, jb'⟩,
     ⟨Y, yb⟩, ⟨A, pb⟩, ⟨J, jb⟩, ⟨H, hb⟩, ⟨α, ob⟩, ⟨L, lb⟩, ⟨p, pt⟩, ⟨W, wb⟩, ⟨T, tb⟩, ⟨g, gb⟩].get i
  obtain_dep ⟨w, pack⟩ := rt_tuple_exists_l k (fun i => (row i).val)
  obtain_dep ⟨E, eb, te, we⟩ := ja_transitive_enclosure_l Z level.level
    (rd_tuple_mem_l k cl.1 pack (fun i => (row i).property))
  have hit := Rt_tuple_d.members_l pack te we
  have ye : M.mem Y E := hit 4
  have qe := te Y ye q qy
  have re := te θ (te Y ye θ st.index) ρ rt
  obtain_dep ⟨_, _, _, γ, σ, p', tag', _, sr, step, gen⟩ := short
  obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l code tag'
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, std, _⟩ := key.2.2.2
  have rs : M.MemberSubset ρ σ := (std.2.1 σ p' gen).elim (fun eq => eq ▸ fun _ h => h)
    ((rr.mem sr).transitive ρ)
  have pr : M.mem ρ r := (std.2.1 σ p' gen).elim (fun eq => eq.symm ▸ sr) (rr.transitive σ sr ρ)
  have seed : Dj_seed0_d ρ q T := ⟨fun x hx => (add x).mpr (.inl hx),
    (add q).mpr (.inr rfl), fun i => (add i).mp⟩
  have hc : Dj_decode_hull_d k ω E Y A ρ q H :=
    ⟨α, hit 8, L, hit 9, p, hit 10, W, hit 11, T, hit 12, oa, cert, pair, seed, hull.2.1.1,
      fun x _ => hull.proof_l Z hw ty (ja_value_closed_l K key.1 lv).1 nt oa order x⟩
  obtain ⟨de, xe, ve⟩ := rd_triple_mem_l code te (hit 1)
  have mc : Dj_decode_map_d θ E A ρ H s :=
    ⟨d, de, X, xe, V, ve, g, hit 13, code, std.1.1, tx, fn,
      fun x hx => (onto x hx).imp fun y yx => ⟨(fn.bound_l yx).1, yx⟩,
      fun u _ v _ x _ y _ => rel u v x y, td, m.2.2.1, fun x _ => read x⟩
  exact ⟨E, eb, te, hit 0, hit 1, hit 2, re, qe, pr, ⟨γ, rr.transitive σ sr γ step.predecessor_mem,
    σ, sr, step, rs⟩, ⟨n, nw, j, hit 3, Sc_index_d.of_injection_l k ((hw.isOrdinal k).mem nw) ji⟩,
    key.2.2.1, Y, ye, A, hit 5, J, hit 6, H, hit 7, hist, cut, st.index, qy, hc, mc⟩

end YesMetaZFC.SetTheory.InnerModel

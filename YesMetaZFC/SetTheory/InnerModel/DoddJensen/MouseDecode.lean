import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerHullRecovery
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseReadback

/-! # 鼠模型生成表示的有界判据

用同一传递集合约束层历史、规范良序、Skolem 推导和坍塌图的见证。
所有量词均有集合界。有限性由一个带有自然数上界的实际编号给出。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω θ r E F a ρ q Y V H s : M.Domain}

variable (e : Extensional M) in
set_predicate Dj_seed0_d / dj_seed0_m (ρ q T) in M using e :=
  ⟪ρ ⊆ T ∧ q ∈ T ∧ ∀ x ∈ T, x ∈ ρ ∨ esp_eq(x,q)⟫

theoremₛ dj_seed0_delta_l {n} (ρ q T : Term n) : (dj_seed0_m ρ q T).IsDelta0 :=
  .conj (.atom ..) (.conj (.mem ..) (.forallMem _ (.disj (.mem ..) (.atom ..))))

variable (k : M.Models KP) in
set_predicate Dj_decode_hull_d / dj_decode_hull_m (ω E Y V ρ q H) in M using k, k.1 :=
  ⟪∃ α ∈ E, ∃ L ∈ E, ∃ p ∈ E, ∃ W ∈ E, ∃ T ∈ E,
    KP.ord0_sat_l(α) ∧ Ra_order_wit_d(V,α,p,W) ∧ kpair0_sat_l(p,Y,L) ∧
    Dj_seed0_d(ρ,q,T) ∧ H ⊆ Y ∧ ∀ x ∈ Y, x ∈ H ↔ Ra_hproof_d(ω,V,Y,L,T,x)⟫

theoremₛ dj_decode_hull_delta_l {n} (ω E Y V ρ q H : Term n) :
    (dj_decode_hull_m ω E Y V ρ q H).IsDelta0 := by
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (KP.ord0_delta_l _) <| .conj (ra_order_wit_delta_l ..) <| .conj (kpair0_delta_l ..) <|
    .conj (dj_seed0_delta_l ..) <| .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (ra_hproof_delta_l ..)))

variable (e : Extensional M) in
set_predicate Dj_decode_map_d / dj_decode_map_m (θ E V ρ H s) in M using e :=
  ⟪∃ d ∈ E, ∃ X ∈ E, ∃ U ∈ E, ∃ g ∈ E,
    rd_triple0_sat_l(s,d,X,U) ∧ ρ ∈ d ∧ Formula.satisfies_isTransitive_iff(X) ∧
    Fn0_d(H,X,g) ∧ (∀ x ∈ X, ∃ y ∈ H, rd_entry0_sat_l(y,x,g)) ∧
    (∀ u ∈ H, ∀ v ∈ H, ∀ x ∈ X, ∀ y ∈ X,
      rd_entry0_sat_l(u,x,g) → rd_entry0_sat_l(v,y,g) → (u ∈ v ↔ x ∈ y)) ∧
    rd_entry0_sat_l(θ,d,g) ∧ U ⊆ X ∧
    ∀ x ∈ X, x ∈ U ↔ ∃ y ∈ V, rd_entry0_sat_l(y,x,g)⟫

theoremₛ dj_decode_map_delta_l {n} (θ E V ρ H s : Term n) :
    (dj_decode_map_m θ E V ρ H s).IsDelta0 := by
  repeat apply Formula.IsDelta0.existsMem
  refine .conj (rd_triple0_delta_l ..) <| .conj (.mem ..) <| .conj (Formula.isTransitive_delta0 _) <|
    .conj (fn0_delta_l ..) <| .conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))) <| .conj ?_ ?_
  · repeat apply Formula.IsDelta0.forallMem
    exact .imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.iff (.mem ..) (.mem ..)))
  · exact .conj (rd_entry0_delta_l ..) (.conj (.atom ..)
      (.forallMem _ (.iff (.mem ..) (.existsMem _ (rd_entry0_delta_l ..)))))

variable (k : M.Models KP) in
set_predicate Dj_decode_d / dj_decode_m (ω θ r F E a ρ q s) in M using k, k.1 :=
  ⟪ρ ∈ r ∧ (∃ γ ∈ r, ∃ σ ∈ r, KP.succ0_sat_l(σ,γ) ∧ ρ ⊆ σ) ∧
    Ra_indexed_d(ω,E,q) ∧ (∀ i ∈ q, KP.ord0_sat_l(i)) ∧
    ∃ Y ∈ E, ∃ V ∈ E, ∃ J ∈ E, ∃ H ∈ E,
      Ra_history_d(V,a,Y,J) ∧ Ra_cut_d(F,Y,V) ∧ θ ∈ Y ∧ q ∈ Y ∧
      Dj_decode_hull_d(ω,E,Y,V,ρ,q,H) ∧ Dj_decode_map_d(θ,E,V,ρ,H,s)⟫

theoremₛ dj_decode_delta_l {n} (ω θ r F E a ρ q s : Term n) :
    (dj_decode_m ω θ r F E a ρ q s).IsDelta0 := by
  refine .conj (.mem ..) <| .conj (.existsMem _ (.existsMem _ (.conj (KP.succ0_delta_l ..) (.atom ..)))) <|
    .conj (ra_indexed_delta_l ..) <| .conj (.forallMem _ (KP.ord0_delta_l _)) ?_
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (ra_history_delta_l ..) <| .conj (ra_cut_delta_l ..) <| .conj (.mem ..) <|
    .conj (.mem ..) (.conj (dj_decode_hull_delta_l ..) (dj_decode_map_delta_l ..))

theoremₛ Dj_decode_map_d.result_l (p : Dj_decode_map_d θ E V ρ H s) :
    Dj_result_d θ V H s ∧ ∃ d X U, Rd_triple_d s d X U ∧ M.mem ρ d := by
  obtain_dep ⟨d, _, X, _, U, _, g, _, code, lt, tx, fn, onto, rel, td, ux, test⟩ := p
  refine ⟨⟨d, X, U, g, code, tx, fn, fun x hx => (onto x hx).imp fun _ h => h.2,
    fun u v x y a b => rel u (fn.bound_l a).1 v (fn.bound_l b).1 x (fn.bound_l a).2 y (fn.bound_l b).2 a b,
    td, ?_⟩, d, X, U, code, lt⟩
  exact fun x => ⟨fun hx => (test x (ux x hx)).mp hx, fun h => (test x
    (h.elim fun _ z => (fn.bound_l z.2).2)).mpr h⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

theoremₛ Dj_decode_hull_d.read_l (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (ly : Ja_value_d V a Y)
    (wy : M.MemberSubset ω Y) (ry : M.MemberSubset ρ Y) (qy : M.mem q Y)
    (h : Dj_decode_hull_d k ω E Y V ρ q H) :
    ∃ α L T, M.IsOrdinal α ∧ Ra_order_value_d V α Y L ∧
      (∀ i, M.mem i T ↔ M.mem i ρ ∨ i = q) ∧ Ra_sw_hull_d k ω V Y L T H := by
  obtain_dep ⟨α, _, L, _, p, _, W, _, T, _, ord, wit, pair, seed, hy, read⟩ := h
  let η := ra_order_env_l V
  obtain_dep ⟨D, f, c, ha, hp⟩ := (rc_matrix_sat_l Z.1 ra_order_op_s η α p W).mp
    ((ra_order_wit_read_l η α p W).mp wit)
  have order : Ra_order_value_d V α Y L := ⟨p, (ra_order_rec_read_l k η α p).mp ⟨W, D, f, c, ha, hp⟩, pair⟩
  have ins i : M.mem i T ↔ M.mem i ρ ∨ i = q :=
    ⟨seed.2.2 i, fun h => h.elim (seed.1 i) (fun e => e.symm ▸ seed.2.1)⟩
  have ty := ja_value_trans_l K ly
  obtain_dep ⟨D', hull⟩ := ra_sw_hull_order_l Z hw ord order
    (fun i hi => ((ins i).mp hi).elim (ry i) (fun eq => eq.symm ▸ qy))
  have eq := Z.1.eq_of_same_members H D' fun x => by
    have iff' := hull.proof_l Z hw ty (ja_value_closed_l K oa ly).1 wy ord order x
    exact ⟨fun hx => iff'.mpr ((read x (hy x hx)).mp hx),
      fun hx => (read x (hull.2.1.1 x hx)).mpr (iff'.mp hx)⟩
  exact ⟨α, L, T, ord, order, ins, eq.symm ▸ hull⟩

end YesMetaZFC.SetTheory.InnerModel

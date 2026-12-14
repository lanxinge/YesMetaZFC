import YesMetaZFC.SetTheory.InnerModel.DoddJensen.TowerComposition

/-! # 按层进行有界二元分离并用替换收集全部结果
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ L U δ V j X Y H : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

def dj_row_env_l (D W R S c : M.Domain) : Env M 5 :=
  ⟨Fin.cases D (Fin.cases W (Fin.cases R (Fin.cases S (Fin.cases c Fin.elim0)))), fun _ => D⟩

variable (e : Extensional M) (φ : BinarySchema 5) in
set_predicate Dj_build_d / dj_build_m (H B C d i T) in M using e, φ :=
  ⟪∃ D W p A G F m R S c, Dj_record_d(H,i,D,W,p,A,G,F,m) ∧
    Dj_slot_d(i,R,B) ∧ Dj_slot_d(i,S,C) ∧ rd_entry0_sat_l(d,c,p) ∧
    ∀ z, z ∈ T ↔ ∃ x ∈ D, ∃ y ∈ D, kpair0_sat_l(z,x,y) ∧ binary_pred_anchor_l(rowₛ[D,W,R,S,c] ,x,y,D)⟫

theoremₛ Dj_batch_d.later_l {R n m B} (h : Dj_batch_d k ω δ j H R n B)
    (mw : M.mem m ω) (nm : M.MemberSubset n m) : Dj_batch_d k ω δ j H R m B :=
  ⟨mw, fun a no => h.row a (fun e => no (nm _ e))⟩

namespace Dj_tower_d
variable (t : Dj_tower_d k ω κ L U δ V j X Y H)
include t


theoremₛ align_l {R S} (r : Dj_good_d k ω δ j H R) (s : Dj_good_d k ω δ j H S) :
    ∃ n B C, Dj_batch_d k ω δ j H R n B ∧ Dj_batch_d k ω δ j H S n C := by
  obtain_dep ⟨n, B, l⟩ := (dj_good_iff_l Z).mp r
  obtain_dep ⟨m, C, h⟩ := (dj_good_iff_l Z).mp s
  have ow := t.omega.isOrdinal k
  rcases ow.compare_eq_l Z.1 l.start h.start with eq | lt | gt
  · subst m
    exact ⟨n, B, C, l, h⟩
  · exact ⟨m, B, C, l.later_l Z h.start ((ow.mem h.start).transitive n lt), h⟩
  · exact ⟨n, B, C, l, h.later_l Z l.start ((ow.mem l.start).transitive m gt)⟩

theoremₛ later_l {n b} (nw : M.mem n ω) {a : Dj_node_m ω H} (an : ¬ M.mem a.i n)
    (ba : M.SuccessorOf b a.i) : ¬ M.mem b n :=
  fun bn => an (((t.omega.isOrdinal k).mem nw).transitive b bn a.i ba.predecessor_mem)

theoremₛ previous_l {n m} (nw) (mn : M.SuccessorOf m n)
    {b : Dj_node_m ω H} (bm : ¬ M.mem b.i m) :
    ∃ a : Dj_node_m ω H, M.SuccessorOf b.i a.i ∧ ¬ M.mem a.i n := by
  have ow := t.omega.isOrdinal k
  have nb : M.mem n b.i := ((ow.compare_eq_l Z.1 nw b.iw).resolve_left fun e =>
    bm (e ▸ mn.predecessor_mem)).resolve_right fun h => bm ((mn b.i).mpr (.inl h))
  obtain_dep ⟨i, iw, bi⟩ := Structure.IsOmega.exists_predecessor_of_mem_of_nonempty Z t.omega b.iw ⟨n, nb⟩
  obtain_dep ⟨a, rfl⟩ := t.log.node_l Z iw
  refine ⟨a, bi, fun h => ?_⟩
  rcases (bi n).mp nb with lt | eq
  · exact KP.mem_irrefl_d k n (((ow.mem nw).transitive _ h) n lt)
  · exact KP.mem_irrefl_d k n (Z.1.eq_of_same_members n a.i eq ▸ h)

variable {n B C R S d : M.Domain} (l : Dj_batch_d k ω δ j H R n B) (r : Dj_batch_d k ω δ j H S n C)
  (dl : M.mem d L) (φ : Delta0BinarySchema 5)

/-- 成对分离给出的输出是规范的有序对集，因此可以沿整段取替换。 -/
private theoremₛ build_l (a : Dj_node_m ω H) {P Q c}
    (lp : Dj_slot_d a.i P B) (rq : Dj_slot_d a.i Q C) (dc : Rd_entry_d d c a.p) (T : M.Domain) :
    Dj_build_d φ.toBinarySchema H B C d a.i T ↔
      ∀ z, M.mem z T ↔ ∃ x, M.mem x a.D ∧ ∃ y, M.mem y a.D ∧ KPair_d M z x y ∧
        φ.denote (dj_row_env_l a.D a.W P Q c) x y := by
  constructor
  · rintro ⟨D, W, p, A, G, F, m, U, V, e, code, lu, rv, de, row⟩
    have eq := t.log.unique_l Z ⟨a.i, a.iw, D, W, p, A, G, F, m, code⟩ a rfl
    have ep := congrArg Dj_node_m.p eq
    have same := ((t.base_l Z a).inject_l Z).1.1.2 d e c (ep ▸ de) dc
    have ed : D = a.D := congrArg Dj_node_m.D eq
    have ew : W = a.W := congrArg Dj_node_m.W eq
    obtain rfl := lu.eq_l lp
    obtain rfl := rv.eq_l rq
    subst D W e
    exact row
  · intro h
    exact ⟨_, _, _, _, _, _, _, P, Q, c, a.code, lp, rq, dc, h⟩

include l r dl

theoremₛ rows_l :
    ∃ E, ∀ a : Dj_node_m ω H, ¬ M.mem a.i n → ∀ P Q c, Dj_slot_d a.i P B → Dj_slot_d a.i Q C →
      Rd_entry_d d c a.p → ∃ T, Dj_slot_d a.i T E ∧ Dj_core_d k ω T ∧
        ∀ x, M.mem x a.D → ∀ y, M.mem y a.D →
          (Rd_entry_d x y T ↔ φ.denote (dj_row_env_l a.D a.W P Q c) x y) := by
  let ψ : BinarySchema 4 := ⟨closedₛ dj_build_m φ.toBinarySchema (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 1) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [H,B,C,d].get i, fun _ => d⟩
  have read i T : ψ.denote ρ i T ↔ Dj_build_d φ.toBinarySchema H B C d i T := readₛ dj_build_sat_l Z.1 φ.toBinarySchema ..
  obtainₛ A, tail := ⟪z ∈ ω | z ∉ n⟫
  have ex i (ia : M.mem i A) : ∃ T, ψ.denote ρ i T ∧ Dj_core_d k ω T ∧ ∀ U, ψ.denote ρ i U → U = T := by
    obtain ⟨iw, hin⟩ := (tail i).mp ia
    obtain_dep ⟨a, rfl⟩ := t.log.node_l Z iw
    obtain_dep ⟨P, lp, cp, _⟩ := l.row a hin
    obtain_dep ⟨Q, rq, cq, _⟩ := r.row a hin
    obtain ⟨p, _, cd, cw, _⟩ := (t.present_l Z a).base_l Z
    obtain_dep ⟨c, ca, dc⟩ := (p.inject_l Z).1.2.2 d dl
    obtain_dep ⟨T, ct, out⟩ := cd.relation_l Z t.omega cd φ (dj_row_env_l a.D a.W P Q c)
      (Fin.cases cd (Fin.cases cw (Fin.cases cp (Fin.cases cq (Fin.cases (cd.transitive_l Z ca) (fun i => i.elim0))))))
    have spec := t.build_l Z φ a lp rq dc
    exact ⟨T, (read _ _).mpr ((spec T).mpr out), ct, fun U h => Z.1.eq_of_same_members U T fun z =>
      ((spec U).mp ((read _ _).mp h) z).trans (out z).symm⟩
  have total i ia := (ex i ia).imp fun _ h => h.1
  obtain_dep ⟨D, bound⟩ := ZF.collection_exists_d Z ψ ρ A total
  have single i (hi : M.mem i A) x y (hx : ψ.denote ρ i x) (hy : ψ.denote ρ i y) : x = y := by
    obtain_dep ⟨_, _, _, eq⟩ := ex i hi
    exact (eq x hx).trans (eq y hy).symm
  obtain_dep ⟨E, fn, spec⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ ρ (target := D) total single (by
    intro i T ia h
    obtain_dep ⟨U, ud, u⟩ := bound i ia
    exact single i ia U T u h ▸ ud)
  refine ⟨E, ?_⟩
  intro a an P Q c lp rq dc
  have ia := (tail _).mpr ⟨a.iw, an⟩
  obtain_dep ⟨T, h, ct, _⟩ := ex a.i ia
  have entry := (spec a.i T).mpr ⟨ia, h⟩
  have out := (t.build_l Z φ a lp rq dc T).mp ((read _ _).mp h)
  refine ⟨T, ⟨entry, fun U u => fn.1.2 a.i U T u entry⟩, ct, ?_⟩
  intro x xd y yd
  constructor
  · rintro ⟨z, xy, zt⟩
    obtain_dep ⟨_, _, _, _, tag, val⟩ := (out z).mp zt
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M xy tag
    exact val
  · intro h
    obtain_dep ⟨z, xy⟩ := I.total x y
    exact ⟨z, xy, (out z).mpr ⟨x, xd, y, yd, xy, h⟩⟩

end Dj_tower_d

end YesMetaZFC.SetTheory.InnerModel

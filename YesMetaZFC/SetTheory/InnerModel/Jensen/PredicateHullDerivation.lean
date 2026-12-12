import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHullQuery
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSeparation
import YesMetaZFC.SetTheory.FinitaryProof

/-! # 在后层恢复前层的整个规范壳

有限推导只列出节点、出现阶段及每次可用的此前节点。可靠性由阶段归纳给出，
完备性把实际壳的有限支撑搬到前层，因此无需后层拥有整个幂集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A C L T H E f x : M.Domain}

variable (k : M.Models KP) in
private set_predicate Ra_hrow_d / ra_hrow_m (ω A C L T E f y) in M using k, k.1 :=
  ⟪y ∈ T ∨ ∃ i ∈ ω, rd_entry0_sat_l(y,i,f) ∧ ∃ D ∈ C, D ⊆ E ∧
    (∀ z ∈ D, ∃ j ∈ i, rd_entry0_sat_l(z,j,f)) ∧ Ra_hquery_d(ω,A,C,L,D,y)⟫

private theorem ra_hrow_delta_l {n} (ω A C L T E f y : Term n) : (ra_hrow_m ω A C L T E f y).IsDelta0 :=
  .disj (.mem ..) (.existsMem _ (.conj (rd_entry0_delta_l ..) (.existsMem _ (.conj (.atom ..)
    (.conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))) (ra_hquery_delta_l ..))))))

variable (k : M.Models KP) in
set_predicate Ra_hproof_d / ra_hproof_m (ω A C L T x) in M using k, k.1 :=
  ⟪∃ E ∈ C, ∃ f ∈ C, E ⊆ C ∧ x ∈ E ∧ Fn0_d(E,ω,f) ∧ ∀ y ∈ E, Ra_hrow_d(ω,A,C,L,T,E,f,y)⟫

theorem ra_hproof_delta_l {n} (ω A C L T x : Term n) : (ra_hproof_m ω A C L T x).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (.atom ..) (.conj (.mem ..)
    (.conj (fn0_delta_l ..) (.forallMem _ (ra_hrow_delta_l ..))))))

variable (Z : M.Models ZF) (hw : M.IsOmega ω)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

include Z hw in
theorem rd_finite_graph_l {W : M.Domain} (cl : Rd_closed_d C) (ne : ∃ i, M.mem i C)
    (ec : M.MemberSubset E C) (wc : M.MemberSubset W C) (fe : Finite_d I ω E)
    (fn : M.IsSetFunctionFromTo I f E W) : M.mem f C := by
  obtain_dep ⟨R, ran⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  have fr : M.IsSetFunctionFromTo I f E R := ⟨fn.1, fn.2.1, fun a ha =>
    ((fn.2.1 a).mp ha).imp fun v h => ⟨(ran v).mpr ⟨a, h⟩, h⟩⟩
  have fin := ZF.finite_image_l I Z hw fe fr
    (fun v hv => ((ran v).mp hv).imp fun a av => ⟨fn.input_mem_of_pairMember av, av⟩)
  obtain_dep ⟨P, prod⟩ := KP.kprod_exists_l k E R
  have fp : M.MemberSubset f P := by
    intro p pf
    obtain_dep ⟨a, v, tag⟩ := fn.1.1 p pf
    have av : Rd_entry_d a v f := ⟨p, tag, pf⟩
    exact (prod p).mpr ⟨a, fn.input_mem_of_pairMember av, v, (ran v).mpr ⟨a, av⟩, tag⟩
  obtain_dep ⟨_, i⟩ := ne
  apply rd_finite_mem_l Z hw cl i (ZF.finite_subset_l I Z (ZF.finite_product_l I Z hw fe fin prod) fp)
  intro p pf
  obtain_dep ⟨a, v, tag⟩ := fn.1.1 p pf
  have av : Rd_entry_d a v f := ⟨p, tag, pf⟩
  have ac := ec a (fn.input_mem_of_pairMember av)
  balance [cl, (wc v (fn.output_mem_of_pairMember av)), (rd_opair_value_l Z.1 tag)]

variable (tr : M.TransitiveSet C) (cl : Rd_closed_d C) (nt : M.MemberSubset ω C)
  {G : M.Domain} (read : ∀ q y, Rd_entry_d q y G ↔ Ra_sw_eval_d k ω A C L q y)
include Z hw tr cl nt

include read in
private theorem ra_hrows_l (ec : M.MemberSubset E C)
    (rows : ∀ y, M.mem y E → Ra_hrow_d k ω A C L T E f y) :
    Fc_rows_d I ω ω G T E f := by
  intro y ye
  rcases rows y ye with yt | ⟨i, _, yi, D, _, de, lo, val⟩
  · exact .inl yt
  have dc : M.MemberSubset D C := fun z zd => ec z (de z zd)
  obtain_dep ⟨n, s, t, q, nw, fs, tw, tag, qy⟩ := (ra_sw_table_value_l Z hw read dc).mpr
    ((ra_hquery_l Z hw tr cl nt dc).mp val)
  exact .inr ⟨i, q, yi, n, s, t, nw, fs.mono_target_l I de, tw, tag, qy,
    fun _ z iz => lo z (fs.output_mem_of_pairMember iz)⟩

include read in
private theorem ra_hproof_build_l (fe : Finite_d I ω E) (ec : M.MemberSubset E C) (xe : M.mem x E)
    (fn : M.IsSetFunctionFromTo I f E ω) (rows : Fc_rows_d I ω ω G T E f) :
    Ra_hproof_d k ω A C L T x := by
  have xc := ec x xe
  refine ⟨E, rd_finite_mem_l Z hw cl xc fe ec, f, rd_finite_graph_l Z hw cl ⟨x, xc⟩ ec nt fe fn,
    ec, xe, fn0_of_function_l k fn, ?_⟩
  intro y ye
  rcases rows y ye with yt | ⟨i, q, yi, n, s, t, nw, fs, tw, tag, qy, lo⟩
  · exact .inl yt
  obtain_dep ⟨D, ran⟩ := ZF.exists_range_of_setFunction Z I fs.1 fs.2.1
  have de : M.MemberSubset D E := fun z zd => ((ran z).mp zd).elim fun _ iz => fs.output_mem_of_pairMember iz
  have dc : M.MemberSubset D C := fun z zd => ec z (de z zd)
  have fd : M.IsSetFunctionFromTo I s n D := ⟨fs.1, fs.2.1, fun a ha =>
    ((fs.2.1 a).mp ha).imp fun v h => ⟨(ran v).mpr ⟨a, h⟩, h⟩⟩
  have val := (ra_sw_table_value_l Z hw read dc).mp
    (show Fc_value_d I ω ω G D y from ⟨n, s, t, q, nw, fd, tw, tag, qy⟩)
  exact .inr ⟨i, fn.output_mem_of_pairMember yi, yi, D,
    rd_finite_mem_l Z hw cl xc (ZF.finite_subset_l I Z fe de) dc, de,
    fun z zd => ((ran z).mp zd).elim fun j jz => lo j z jz, (ra_hquery_l Z hw tr cl nt dc).mpr val⟩

theorem Ra_sw_hull_d.proof_l {a : M.Domain} (oa : M.IsOrdinal a) (order : Ra_order_value_d A a C L)
    (h : Ra_sw_hull_d k ω A C L T H) (x : M.Domain) :
    M.mem x H ↔ Ra_hproof_d k ω A C L T x := by
  obtain_dep ⟨D, G, _, _, _, table, _, fn, zero, step, un, hull⟩ := h.chain_l Z hw oa order
  constructor
  · intro hx
    obtain_dep ⟨E, f, fe, eh, xe, ff, rows⟩ := ZF.fc_chain_proof_l I Z hw fn zero step un x hx
    exact ra_hproof_build_l Z hw tr cl nt table fe (fun i hi => hull.2.1 i (eh i hi)) xe ff rows
  · rintro ⟨E, _, f, _, ec, xe, ff, rows⟩
    exact ZF.fc_rows_sound_l I Z hw (fn0_function_l k ff) (ra_hrows_l Z hw tr cl nt table ec rows)
      h.1 hull.2.2.1 x xe

omit tr cl nt in
theorem Ra_sw_hull_d.inside_l {a F b B : M.Domain}
    (oa : M.IsOrdinal a) (order : Ra_order_value_d A a C L) (h : Ra_sw_hull_d k ω A C L T H)
    (ob : M.IsOrdinal b) (lb : Ja_value_d F b B) (wb : M.mem ω B) (ab : M.mem A B)
    (cb : M.mem C B) (lb' : M.mem L B) (tb : M.mem T B)
    (tc : M.TransitiveSet C) (cc : Rd_closed_d C) (wc : M.MemberSubset ω C) : M.mem H B := by
  let ρ : Env M 5 := ⟨Fin.cases ω (Fin.cases A (Fin.cases C (Fin.cases L (fun _ => T)))), fun _ => B⟩
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ ra_hproof_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ ra_hproof_delta_l .. }
  have par : ∀ i, M.mem (ρ.bound i) B :=
    Fin.cases wb (Fin.cases ab (Fin.cases cb (Fin.cases lb' (fun _ => tb))))
  obtain_dep ⟨Y, yb, sep⟩ := ja_separation_l Z ob lb cb φ ρ par
  have eq : Y = H := Z.1.eq_of_same_members _ _ fun x => (sep x).trans
    ((and_congr_right fun _ => readₛ ra_hproof_sat_l k ..).trans
      ((and_congr_right fun _ => (h.proof_l Z hw tc cc wc oa order x).symm).trans
        (and_iff_right_of_imp (h.2.1.1 x))))
  exact eq ▸ yb

end YesMetaZFC.SetTheory.InnerModel

import YesMetaZFC.SetTheory.Combinatorics.IntervalPartition

/-! # 一个函数值覆盖相邻两个区间 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem ev_ord_le_lt_l {a b c : M.Domain} (co : M.IsOrdinal c)
    (ab : Ev_ord_le_d a b) (bc : M.mem b c) : M.mem a c :=
  ab.elim (fun h => co.transitive b bc a h) (fun e => e.symm ▸ bc)

theorem ev_lt_ord_le_l {a b c : M.Domain} (co : M.IsOrdinal c)
    (ab : M.mem a b) (bc : Ev_ord_le_d b c) : M.mem a c :=
  bc.elim (fun h => co.transitive b h a ab) (fun e => e ▸ ab)

private theorem ev_succ_le_l (h : M.Models ZF) {ω n m t} (hw : M.IsOmega ω)
    (mw : M.mem m ω) (tw : M.mem t ω) (nm : M.mem n m) (nt : M.SuccessorOf t n) : Ev_ord_le_d t m := by
  let K := ZF.modelsKP h
  let o := hw.isOrdinal K
  rcases o.compare_eq_l h.1 tw mw with e | lt | lt
  · exact Or.inr e
  · exact Or.inl lt
  · exact (((nt m).mp lt).elim (fun mn => KP.mem_irrefl_d K m ((o.mem mw).transitive n nm m mn))
      (fun eq => KP.mem_irrefl_d K n ((h.1.eq_of_same_members m n eq) ▸ nm))).elim

theorem ev_blocks_order_l (h : M.Models ZF) {ω h₀ a x y n m} (hw : M.IsOmega ω) (ha : Ev_bounds_d I ω h₀ a)
    (xy : Ev_ord_le_d x y) (hx : Ev_block_at_d I a x n) (hy : Ev_block_at_d I a y m) : Ev_ord_le_d n m := by
  let K := ZF.modelsKP h
  let o := hw.isOrdinal K
  obtain ⟨s, u, v, _, nu, _, ux, _⟩ := hx
  obtain ⟨t, u', v', mt, mu, tv, _, yv⟩ := hy
  rcases o.compare_eq_l h.1 (ha.1.input_mem_of_pairMember nu) (ha.1.input_mem_of_pairMember mu) with eq | lt | mn
  · exact Or.inr eq
  · exact Or.inl lt
  · have tn := ev_succ_le_l h hw (ha.1.input_mem_of_pairMember nu) (ha.1.input_mem_of_pairMember tv) mn mt
    have vu : Ev_ord_le_d v' u := tn.elim (fun lt => Or.inl (ha.2.1 t n v' u lt tv nu))
      (fun eq => Or.inr (ha.1.1.2 n v' u (eq ▸ tv) nu))
    have uw := ha.1.output_mem_of_pairMember nu
    have vw := ha.1.output_mem_of_pairMember tv
    have xu := ev_lt_ord_le_l (o.mem uw) (ev_ord_le_lt_l (o.mem vw) xy yv) vu
    exact (ux.elim (fun ux => KP.mem_irrefl_d K u ((o.mem uw).transitive x xu u ux))
      (fun e => KP.mem_irrefl_d K u (e.symm ▸ xu))).elim

/-- [x,h(x)] 只落在 x 所在区间及其右邻。 -/
theorem ev_block_window_l (h : M.Models ZF) {ω h₀ a x y n m b} (hw : M.IsOmega ω) (ha : Ev_bounds_d I ω h₀ a)
    (xy : Ev_ord_le_d x y) (hb : M.PairMember I x b h₀)
    (yb : Ev_ord_le_d y b) (hx : Ev_block_at_d I a x n) (hy : Ev_block_at_d I a y m) : n = m ∨ M.SuccessorOf m n := by
  let K := ZF.modelsKP h
  let o := hw.isOrdinal K
  have nm := ev_blocks_order_l I h hw ha xy hx hy
  rcases nm with nm | eq
  · obtain ⟨j, u, v, jn, nu, jv, _, xv⟩ := hx
    obtain ⟨k, kj, kw⟩ := hw.1.2 j (ha.1.input_mem_of_pairMember jv)
    obtain ⟨w, ww, kw'⟩ := ha.1.2.2 k kw
    obtain ⟨s, u', v', _, mu, _, uy, _⟩ := hy
    have jm := ev_succ_le_l h hw (ha.1.input_mem_of_pairMember mu) (ha.1.input_mem_of_pairMember jv) nm jn
    rcases jm with jm | eq
    · have km := ev_succ_le_l h hw (ha.1.input_mem_of_pairMember mu) kw jm kj
      have wu : Ev_ord_le_d w u' := km.elim (fun lt => Or.inl (ha.2.1 k m w u' lt kw' mu))
        (fun eq => Or.inr (ha.1.1.2 m w u' (eq ▸ kw') mu))
      have bw := ha.2.2.2 j k v w kj jv kw' x b (Or.inl xv) hb
      have yw' := ev_ord_le_lt_l (o.mem ww) yb bw
      have uw := ha.1.output_mem_of_pairMember mu
      have yu := ev_lt_ord_le_l (o.mem uw) yw' wu
      exact (uy.elim (fun uy => KP.mem_irrefl_d K u' ((o.mem uw).transitive y yu u' uy))
        (fun e => KP.mem_irrefl_d K u' (e.symm ▸ yu))).elim
    · exact Or.inr (eq ▸ jn)
  · exact Or.inl eq

end YesMetaZFC.SetTheory.Combinatorics

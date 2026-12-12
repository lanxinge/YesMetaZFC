import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProofCode
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSeparation
import YesMetaZFC.SetTheory.Card.FiniteImage

/-! # 相对构造推导在原层内存在

叶的层级历史在原层中取得。运算把有限多份行表取并后添一行；所用的
传递界、旧表和新表均属于原层。有限性是背景模型中的实际有限性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Ra_pc_local_d / ra_pc_local_m (ω A C c x) in M using k, k.1, (kp_pair_l k) :=
  ⟪∃ T ∈ C, ∃ F ∈ T, ∃ h ∈ T, ra_pc_cert_sat_l(A, F, T) ∧ Finite_d(ω, F) ∧ Pc_at_d(F, h, c, x)⟫

theorem Ra_pc_local_d.mono_l {k : M.Models KP} {ω A C D c x : M.Domain}
    (h : Ra_pc_local_d k ω A C c x) (le : M.MemberSubset C D) : Ra_pc_local_d k ω A D c x := by
  obtain_dep ⟨T, hT, F, hf, n, hn, hr, finite, hx⟩ := h
  exact ⟨T, le T hT, F, hf, n, hn, hr, finite, hx⟩

theorem Ra_pc_local_d.inside_l {k : M.Models KP} {ω A C c x : M.Domain}
    (h : Ra_pc_local_d k ω A C c x) (tr : M.TransitiveSet C) : M.mem c C ∧ M.mem x C := by
  obtain_dep ⟨T, hT, F, _, n, _, r, _, hx⟩ := h
  obtain_dep ⟨_, hc, hv, _, _⟩ := r.at_l hx
  exact ⟨tr T hT c hc, tr T hT x hv⟩

private theorem ra_pc_row_l {A F G T U p : M.Domain} (h : Ra_pc_cert_d A F T)
    (t : M.MemberSubset T U) (f : M.MemberSubset F G) (hp : M.mem p F) :
    ∃ n, M.mem n U ∧ ∃ c, M.mem c U ∧ ∃ x, M.mem x U ∧
      Rd_triple_d p n c x ∧ KP.N0_d n ∧ Ra_pc_step_d A U G n c x := by
  obtain_dep ⟨n, hn, c, hc, x, hx, tag, on, s⟩ := h.row p hp
  exact ⟨n, t n hn, c, t c hc, x, t x hx, tag, on, s.mono_l t f⟩

/-- 两张行表在原层内合并，原有行的高度、码及值均保持原样。 -/
private theorem ra_pc_union_l (Z : M.Models ZF) {ω A a C F G T U : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal a) (hC : Ja_value_d A a C) (ht : M.mem T C) (hu : M.mem U C)
    (h : Ra_pc_cert_d A F T) (g : Ra_pc_cert_d A G U)
    (ff : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω F) (fg : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω G) :
    ∃ V H, M.mem V C ∧ Ra_pc_cert_d A H V ∧ Finite_d (kp_pair_l (ZF.modelsKP Z)) ω H ∧
      M.MemberSubset F H ∧ M.MemberSubset G H := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K hC
  have cl := (ja_value_closed_l K oa hC).1
  obtain_dep ⟨H, hH, union⟩ := cl.union_l k (tr T ht F h.graph) (tr U hu G g.graph)
  obtain_dep ⟨V, hv, tv, tv', inside⟩ := rd_finite_enclosed_l k cl ht h.trans [U, H] (by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ja_transitive_enclosure_l Z hC hu
    · exact ja_transitive_enclosure_l Z hC hH)
  have uv := tv U (inside U (by simp))
  have f p hp := (union p).mpr (.inl hp)
  have e p hp := (union p).mpr (.inr hp)
  exact ⟨V, H, hv, ⟨tv, inside H (by simp), fun p hp => ((union p).mp hp).elim
    (ra_pc_row_l h tv' f) (ra_pc_row_l g uv e)⟩, ZF.finite_union_l (kp_pair_l k) Z hw ff fg union, f, e⟩

/-- 在原层里增加一行。新增规则可读取旧表中严格较低的行。 -/
private theorem ra_pc_append_l (Z : M.Models ZF) {ω A a C F T n c x : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal a) (hC : Ja_value_d A a C) (ht : M.mem T C)
    (h : Ra_pc_cert_d A F T) (ff : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω F)
    (on : KP.N0_d n) (hc : M.mem c C) (hx : M.mem x C)
    (L : List M.Domain) (hL : ∀ p ∈ L, M.mem p C)
    (step : ∀ V G, M.MemberSubset T V → M.MemberSubset F G →
      (∀ p ∈ L, M.mem p V) → Ra_pc_step_d A V G n c x) : Ra_pc_local_d (ZF.modelsKP Z) ω A C c x := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K hC
  have cl := (ja_value_closed_l K oa hC).1
  have hn := ja_natural_mem_l Z hC hx on
  obtain_dep ⟨r, hr⟩ := pc_triple_exists_l k n c x
  have hrC := cl .triple n c x hn hc hx r (rd_triple_value_l k.1 hr)
  obtain_dep ⟨G, hG, insert⟩ := rd_insert_closed_l k cl (tr T ht F h.graph) hrC
  obtain_dep ⟨V, hv, tv, tv', inside⟩ := rd_finite_enclosed_l k cl ht h.trans (G :: n :: c :: x :: L) (by
    intro t hh
    apply ja_transitive_enclosure_l Z hC
    simp only [List.mem_cons] at hh
    rcases hh with rfl | rfl | rfl | rfl | hh
    · exact hG
    · exact hn
    · exact hc
    · exact hx
    · exact hL t hh)
  have sub p hp := (insert p).mpr (.inl hp)
  have hGV := inside G (by simp)
  have hnV := inside n (by simp)
  have cert : Ra_pc_cert_d A G V := by
    refine ⟨tv, hGV, fun p hp => ?_⟩
    rcases (insert p).mp hp with hp | rfl
    · balance [ra_pc_row_l]
    · exact ⟨n, hnV, c, inside c (by simp), x, inside x (by simp), hr, on,
        step V G tv' sub (fun t ht => inside t (by simp [ht]))⟩
  exact ⟨V, hv, G, hGV, n, hnV, cert, ZF.finite_insert_l (kp_pair_l k) Z hw ff insert,
    r, (insert r).mpr (.inr rfl), hr⟩

theorem ra_pc_leaf_local_l (Z : M.Models ZF) {ω A a C b X : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal a) (hC : Ja_value_d A a C) (ob : M.IsOrdinal b) (hX : Ja_value_d A b X)
    (xC : M.mem X C) : ∃ c, Ra_pc_local_d (ZF.modelsKP Z) ω A C c X := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have cl := ja_value_closed_l K oa hC
  have tr := ja_value_trans_l K hC
  obtain_dep ⟨e, he, _⟩ := hw.1.1
  have oe := KP.n0_empty_l he
  have eC := ja_natural_mem_l Z hC xC oe
  have bC := ra_index_mem_l K ob hX xC tr cl.1
  obtain_dep ⟨H, hH, hHist⟩ := ra_history_local_l Z ob hX xC tr cl
  obtain_dep ⟨T, hT, tT, eT⟩ := ja_transitive_enclosure_l Z hC eC
  obtain_dep ⟨c, hc⟩ := (kp_pair_l k).total e b
  have cC := cl.1 .opair e b e eC bC eC c (rd_opair_value_l k.1 hc)
  have base : Ra_pc_cert_d A e T := ⟨tT, eT, fun p hp => (he p hp).elim⟩
  refine ⟨c, ra_pc_append_l Z hw oa hC hT base (ZF.finite_empty_l (kp_pair_l k) Z hw he) oe cC xC [e, b, H] ?_ ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact eC
    · exact bC
    · exact hH
  · intro V _ _ _ inside
    exact .inl ⟨b, inside b (by simp), H, inside H (by simp), ⟨e, inside e (by simp), he, hc⟩, hHist⟩

theorem ra_pc_cut_local_l (Z : M.Models ZF) {ω A a C c x y : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal a) (hC : Ja_value_d A a C) (h : Ra_pc_local_d (ZF.modelsKP Z) ω A C c x)
    (cut : Ra_cut_d A x y) : ∃ d, Ra_pc_local_d (ZF.modelsKP Z) ω A C d y := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have cl := ja_value_closed_l K oa hC
  have ⟨cC, xC⟩ := h.inside_l (ja_value_trans_l K hC)
  have yC := cl.2 x xC y cut
  obtain_dep ⟨T, hT, F, _, n, nT, hf, ff, hx⟩ := h
  obtain_dep ⟨z, hz⟩ := KP.exists_successor k n
  obtain_dep ⟨t, ht⟩ := num_exists_l k 14
  have tC := ja_natural_mem_l Z hC xC (num_natural_l k.1 ht)
  obtain_dep ⟨d, hd⟩ := (kp_pair_l k).total t c
  have dC := cl.1 .opair t c t tC cC tC d (rd_opair_value_l k.1 hd)
  exact ⟨d, ra_pc_append_l Z hw oa hC hT hf ff (KP.n0_succ_l k.1 (hf.at_l hx).2.2.2.1 hz) dC yC
    [t] (fun p hp => (List.mem_singleton.mp hp).symm ▸ tC) (fun V G tv fg ts => .inr (.inl
      ⟨c, tv c (hf.at_l hx).2.1, x, tv x (hf.at_l hx).2.2.1, ⟨t, ts t (by simp), ht, hd⟩,
        (show Pc_read_d F z c x from ⟨n, hz.predecessor_mem, hx⟩).mono_l fg, cut⟩))⟩

/-- 原有限基的一个运算在同一层内合并三个子推导。 -/
theorem ra_pc_apply_local_l (Z : M.Models ZF) {ω A a C c d e u v w x : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal a) (hC : Ja_value_d A a C) (f : Rd_sym)
    (h : Ra_pc_local_d (ZF.modelsKP Z) ω A C c u) (g : Ra_pc_local_d (ZF.modelsKP Z) ω A C d v)
    (j : Ra_pc_local_d (ZF.modelsKP Z) ω A C e w) (val : Rd_fun_d f u v w x) :
    ∃ p, Ra_pc_local_d (ZF.modelsKP Z) ω A C p x := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have cl := (ja_value_closed_l K oa hC).1
  have tr := ja_value_trans_l K hC
  have ⟨cC, uC⟩ := h.inside_l tr
  have ⟨dC, vC⟩ := g.inside_l tr
  have ⟨eC, wC⟩ := j.inside_l tr
  have xC := cl f u v w uC vC wC x val
  obtain_dep ⟨T, ht, F, _, n, _, hF, ff, hc⟩ := h
  obtain_dep ⟨U, hu, G, _, m, _, hG, fg, hd⟩ := g
  obtain_dep ⟨V, hv, H, _, l, _, hH, fh, he⟩ := j
  obtain_dep ⟨S, J, hs, hJ, fj, fJ, gJ⟩ := ra_pc_union_l Z hw oa hC ht hu hF hG ff fg
  obtain_dep ⟨B, D, hb, hD, fd, jD, hD'⟩ := ra_pc_union_l Z hw oa hC hs hv hJ hH fj fh
  obtain_dep ⟨z, oz, high⟩ := pc_height_bound_l K [n, m, l] (by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact (hF.at_l hc).2.2.2.1
    · exact (hG.at_l hd).2.2.2.1
    · exact (hH.at_l he).2.2.2.1)
  have rc : Pc_read_d D z c u :=
    (show Pc_read_d F z c u from ⟨n, high n (by simp), hc⟩).mono_l (fun p hp => jD p (fJ p hp))
  have rd : Pc_read_d D z d v :=
    (show Pc_read_d G z d v from ⟨m, high m (by simp), hd⟩).mono_l (fun p hp => jD p (gJ p hp))
  have re : Pc_read_d D z e w := (show Pc_read_d H z e w from ⟨l, high l (by simp), he⟩).mono_l hD'
  have inside {c u} (p : Pc_read_d D z c u) : M.mem c B ∧ M.mem u B := by
    obtain_dep ⟨i, _, hi⟩ := p
    exact ⟨(hD.at_l hi).2.1, (hD.at_l hi).2.2.1⟩
  obtain_dep ⟨t, ht⟩ := num_exists_l k (pc_tag_l f)
  have tC := ja_natural_mem_l Z hC xC (num_natural_l k.1 ht)
  obtain_dep ⟨r, hr⟩ := pc_triple_exists_l k c d e
  have rC := cl .triple c d e cC dC eC r (rd_triple_value_l k.1 hr)
  obtain_dep ⟨p, hp⟩ := (kp_pair_l k).total t r
  have pC := cl .opair t r t tC rC tC p (rd_opair_value_l k.1 hp)
  refine ⟨p, ra_pc_append_l Z hw oa hC hb hD fd oz pC xC [t, r] ?_ ?_⟩
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    exact hs.elim (fun e => e.symm ▸ tC) (fun e => e.symm ▸ rC)
  · intro V G bv dg hL
    exact .inr (.inr ⟨f, rd_menu_mem_l f, c, bv c (inside rc).1, d, bv d (inside rd).1, e, bv e (inside re).1,
      u, bv u (inside rc).2, v, bv v (inside rd).2, w, bv w (inside re).2,
      ⟨t, hL t (by simp), r, hL r (by simp), ht, hr, hp⟩,
      rc.mono_l dg, rd.mono_l dg, re.mono_l dg, val⟩)

end YesMetaZFC.SetTheory.InnerModel

import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProofCodeShapeBuild
import YesMetaZFC.SetTheory.Collapse.Uniqueness

/-! # 有限序数参数的构造码

参数集的最大自然数编码规则列和所选根行。其余序数按降序排列，供叶规则读取。
见证包含原推导与计算表，检查这些见证只用有界量词。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

set_predicate Ra_si_list_d / ra_si_list_m (m B L) in M :=
  ⟪Fn0_d(m, B, L) ∧ (∀ b ∈ B, ∃ i ∈ m, rd_entry0_sat_l(i, b, L)) ∧
    ∀ i ∈ m, ∀ j ∈ m, ∀ a ∈ B, ∀ b ∈ B,
      rd_entry0_sat_l(i, a, L) → rd_entry0_sat_l(j, b, L) → (i ∈ j ↔ b ∈ a)⟫

private theorem ra_si_list_delta_l {n} (m B L : Term n) : (ra_si_list_m m B L).IsDelta0 :=
  .conj (fn0_delta_l ..) <| .conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))) <|
    .forallMem _ <| .forallMem _ <| .forallMem _ <| .forallMem _ <|
    .imp (rd_entry0_delta_l ..) <| .imp (rd_entry0_delta_l ..) (.iff (.mem ..) (.mem ..))

set_predicate Ra_si_head_d / ra_si_head_m (p e B) in M :=
  ⟪e ∈ p ∧ KP.n0_sat_l(e) ∧ B ⊆ p ∧ ∀ b ∈ p, KP.ord0_sat_l(b) ∧
    (KP.n0_sat_l(b) → b ∈ e ∨ Formula.satisfies_extensionalEq_iff_eq(b, e)) ∧
    (b ∈ B ↔ ¬ Formula.satisfies_extensionalEq_iff_eq(b, e))⟫

private theorem ra_si_head_delta_l {n} (p e B : Term n) : (ra_si_head_m p e B).IsDelta0 :=
  .conj (.mem ..) <| .conj (KP.n0_delta_l _) <| .conj (.atom ..) <| .forallMem _ <|
    .conj (KP.ord0_delta_l _) <| .conj (.imp (KP.n0_delta_l _) (.disj (.mem ..) (.atom ..)))
      (.iff (.mem ..) (.neg (.atom ..)))

variable (k : M.Models KP) in
set_predicate Ra_si_number_d / ra_si_number_m (W e z i) in M using k, k.1 :=
  ⟪∃ t ∈ W, ∃ X ∈ W, ∃ η ∈ W, ∃ P ∈ W, KP.n0_sat_l(t) ∧ Oc_square_d(t, X, η, P) ∧
    e ∈ t ∧ z ∈ t ∧ i ∈ t ∧ ∃ a ∈ t, ∃ b ∈ t, num0_sat_l[0] (b) ∧ Oc_sq_quad_d(t, X, P, z, i, a, b, e)⟫

private theorem ra_si_number_delta_l {n} (W e z i : Term n) : (ra_si_number_m W e z i).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .conj (KP.n0_delta_l _) <|
    .conj (oc_square_delta_l ..) <| .conj (.mem ..) <| .conj (.mem ..) <| .conj (.mem ..) <|
    .existsMem _ <| .existsMem _ <| .conj (num0_delta_l ..) (oc_sq_quad_delta_l ..)

variable (k : M.Models KP) in
set_predicate Ra_si_seq_d / ra_si_seq_m (W S z) in M using k :=
  ⟪∃ t ∈ W, ∃ X ∈ W, ∃ η ∈ W, ∃ P ∈ W, ∃ H ∈ W, Oc_nat_seq_d(t, X, η, P, H, S, z)⟫

private theorem ra_si_seq_delta_l {n} (W S z : Term n) : (ra_si_seq_m W S z).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| oc_nat_seq_delta_l ..

variable (k : M.Models KP) in
set_predicate Ra_si_name_d / ra_si_name_m (A T W p x) in M using k, k.1 :=
  ⟪∃ e ∈ p, ∃ B ∈ W, ∃ z ∈ W, ∃ i ∈ W, ∃ n ∈ W, ∃ m ∈ W, ∃ S ∈ W, ∃ L ∈ W,
    ∃ F ∈ T, ∃ R ∈ W, ∃ t ∈ W, ∃ X ∈ W, ∃ η ∈ W, ∃ Q ∈ W, ∃ h ∈ T, ∃ c ∈ T,
    Ra_si_head_d(p, e, B) ∧ Ra_si_number_d(W, e, z, i) ∧ Ra_si_seq_d(W, S, z) ∧
    KP.n0_sat_l(m) ∧ i ∈ n ∧ Ra_si_list_d(m, B, L) ∧
    Ra_si_trace_d(A, n, m, S, L, T, F, R, t, X, η, Q) ∧ Ra_si_row_d(F, R, i, h, c, x)⟫

theorem ra_si_name_delta_l {n} (A T W p x : Term n) : (ra_si_name_m A T W p x).IsDelta0 := by
  refine .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .conj (ra_si_head_delta_l ..) <| .conj (ra_si_number_delta_l ..) <| .conj (ra_si_seq_delta_l ..) <|
    .conj (KP.n0_delta_l _) <| .conj (.mem ..) <| .conj (ra_si_list_delta_l ..) <| .conj (ra_si_trace_delta_l ..) ?_
  exact .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_triple0_delta_l ..))

private theorem Ra_si_list_d.desc_l {m B L i j a b : M.Domain} (h : Ra_si_list_d m B L)
    (p : Rd_entry_d i a L) (q : Rd_entry_d j b L) : M.mem i j ↔ M.mem b a := by
  have ia := h.1.bound_l p
  have jb := h.1.bound_l q
  exact h.2.2 i ia.1 j jb.1 a ia.2 b jb.2 p q

private theorem Ra_si_list_d.bij_l (k : M.Models KP) {m B L : M.Domain} (o : M.IsOrdinal m)
    (h : Ra_si_list_d m B L) : M.IsSetBijectionFromTo (kp_pair_l k) L m B := by
  refine ⟨⟨fn0_function_l k h.1, ?_⟩, fun a ha => h.2.1 a ha⟩
  intro i j a p q
  rcases o.compare_eq_l k.1 (h.1.bound_l p).1 (h.1.bound_l q).1 with eq | lt | gt
  · exact eq
  · exact (KP.mem_irrefl_d k a ((h.desc_l p q).mp lt)).elim
  · exact (KP.mem_irrefl_d k a ((h.desc_l q p).mp gt)).elim

private theorem Ra_si_list_d.unique_l (Z : M.Models ZF) {m n B L G : M.Domain}
    (om : M.IsOrdinal m) (on : M.IsOrdinal n) (h : Ra_si_list_d m B L) (g : Ra_si_list_d n B G) :
    m = n ∧ L = G := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have f := h.bij_l k om
  have j := g.bij_l k on
  obtain_dep ⟨U, inv, iu⟩ := ZF.exists_inverseBijectionWithPairs Z I j
  obtain_dep ⟨V, fn, comp⟩ := ZF.exists_compositionFunction Z I f.1.1 inv.1.1
  have values {i q : M.Domain} (iv : Rd_entry_d i q V) : ∃ a, Rd_entry_d i a L ∧ Rd_entry_d q a G := by
    obtain_dep ⟨_, a, ia, aq⟩ := (comp i q).mp iv
    exact ⟨a, ia, (iu a q).mp aq⟩
  have mc : Mc_map_d m n V := by
    refine ⟨fn0_of_function_l k fn, ?_, ?_⟩
    · intro q hq
      obtain_dep ⟨a, ha, qa⟩ := j.1.1.2.2 q hq
      obtain_dep ⟨i, hi, ia⟩ := f.2 a ha
      exact ⟨i, (comp i q).mpr ⟨hi, a, ia, (iu a q).mpr qa⟩⟩
    · intro i j q r iv jv
      obtain_dep ⟨a, ia, qa⟩ := values iv
      obtain_dep ⟨b, jb, rb⟩ := values jv
      exact (h.desc_l ia jb).trans (g.desc_l qa rb).symm
  have fixed {i q : M.Domain} (iv : Rd_entry_d i q V) : i = q :=
    mc_fixed_transitive_l K om.transitive (fun _ h => h) (fn.input_mem_of_pairMember iv) (mc.canonical_l K on.transitive iv)
  have eq : m = n := Z.1.eq_of_same_members m n fun i => ⟨fun hi => by
    obtain_dep ⟨q, hq, iv⟩ := fn.2.2 i hi
    exact (fixed iv).symm ▸ hq, fun hi => by
      obtain_dep ⟨q, iv⟩ := mc.onto i hi
      exact fixed iv ▸ fn.input_mem_of_pairMember iv⟩
  subst n
  refine ⟨rfl, f.1.1.1.1.eq_of_pairMember_iff Z.1 j.1.1.1.1 (fun i a => ⟨?_, ?_⟩)⟩
  · intro ia
    obtain_dep ⟨q, _, iv⟩ := fn.2.2 i (f.1.1.input_mem_of_pairMember ia)
    obtain_dep ⟨b, ib, qb⟩ := values iv
    have eq := f.1.1.1.2 i b a ib ia
    exact (fixed iv).symm ▸ (eq ▸ qb)
  · intro ia
    obtain_dep ⟨q, _, iv⟩ := fn.2.2 i (j.1.1.input_mem_of_pairMember ia)
    obtain_dep ⟨b, ib, qb⟩ := values iv
    have eq := j.1.1.1.2 i b a ((fixed iv).symm ▸ qb) ia
    exact eq ▸ ib

private theorem Ra_si_head_d.unique_l (Z : M.Models ZF) {p e B f D : M.Domain}
    (h : Ra_si_head_d p e B) (g : Ra_si_head_d p f D) : e = f ∧ B = D := by
  let k := ZF.modelsKP Z
  have ef := (h.2.2.2 f g.1).2.1 g.2.1
  have fe := (g.2.2.2 e h.1).2.1 h.2.1
  have eq : e = f := by
    rcases ef with lt | eq
    · rcases fe with gt | eq
      · exact (KP.mem_irrefl_d k e ((h.2.2.2 e h.1).1.transitive f lt e gt)).elim
      · exact eq
    · exact eq.symm
  subst f
  refine ⟨rfl, Z.1.eq_of_same_members B D (fun b => ?_)⟩
  exact ⟨fun hb => ((g.2.2.2 b (h.2.2.1 b hb)).2.2).mpr (((h.2.2.2 b (h.2.2.1 b hb)).2.2).mp hb),
    fun hb => ((h.2.2.2 b (g.2.2.1 b hb)).2.2).mpr (((g.2.2.2 b (g.2.2.1 b hb)).2.2).mp hb)⟩

private theorem Ra_si_number_d.decode_l (Z : M.Models ZF) {W e z i : M.Domain} (h : Ra_si_number_d W e z i) :
    ∃ a b, Oc_quad_d (kp_pair_l (ZF.modelsKP Z)) z i a b e := by
  obtain_dep ⟨t, _, X, _, η, _, P, _, _, sq, _, zt, it, a, ha, b, hb, _, h⟩ := h
  exact ⟨a, b, sq.quad_l Z zt it ha hb h⟩

private theorem Ra_si_seq_d.decode_l (Z : M.Models ZF) {ω W S z : M.Domain}
    (hw : M.IsOmega ω) (h : Ra_si_seq_d W S z) : Oc_seq_d (kp_pair_l (ZF.modelsKP Z)) ω S z := by
  obtain_dep ⟨t, _, X, _, η, _, P, _, H, _, h⟩ := h
  exact (h.sound_l Z hw).1

/-- 一个有限序数参数在同一谓词下确定一个值，所有核验见证都允许改变。 -/
theorem ra_si_name_unique_l (Z : M.Models ZF) {ω A T U W V p x y : M.Domain} (hw : M.IsOmega ω)
    (hx : Ra_si_name_d A T W p x) (hy : Ra_si_name_d A U V p y) : x = y := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨e, _, B, _, z, _, i, _, n, _, m, _, S, _, L, _, F, _, R, _, t, _, X, _, η, _, Q, _, h, _, c, _,
    head, num, seq, mn, hi, ls, trace, row⟩ := hx
  obtain_dep ⟨e', _, B', _, z', _, i', _, n', _, m', _, S', _, L', _, F', _, R', _, t', _, X', _, η', _, Q', _, h', _, c', _,
    head', num', seq', mn', hi', ls', trace', row'⟩ := hy
  obtain ⟨rfl, rfl⟩ := head.unique_l Z head'
  obtain_dep ⟨a, b, enc⟩ := num.decode_l Z
  obtain_dep ⟨a', b', enc'⟩ := num'.decode_l Z
  obtain ⟨rfl, rfl, _, _⟩ := enc.injective_l I Z enc'
  have eq := oc_seq_injective_l I Z hw (seq.decode_l Z hw) (seq'.decode_l Z hw)
  subst S'
  have eq := trace.2.2.2.2.1.domain_eq_l Z.1 trace'.2.2.2.2.1
  subst n'
  obtain ⟨rfl, rfl⟩ := ls.unique_l Z (KPi.n0_ordinal_l K mn) (KPi.n0_ordinal_l K mn') ls'
  balance [ra_si_value_unique_l]

theorem Ra_si_name_d.congr_l (Z : M.Models ZF) {A B T W p x : M.Domain} (h : Ra_si_name_d A T W p x)
    (same : ∀ u, M.mem u T → (M.mem u A ↔ M.mem u B)) : Ra_si_name_d B T W p x := by
  obtain_dep ⟨e, ep, D, dW, z, hz, i, hi, n, hn, m, hm, S, hs, L, hl, F, hf, R, hr, t, ht, X, hx, η, hη, Q, hQ, g, hg, c, hc,
    head, num, seq, mn, in', ls, trace, row⟩ := h
  exact ⟨e, ep, D, dW, z, hz, i, hi, n, hn, m, hm, S, hs, L, hl, F, hf, R, hr, t, ht, X, hx, η, hη, Q, hQ, g, hg, c, hc,
    head, num, seq, mn, in', ls, ⟨ra_pc_congr_l Z trace.1 same, trace.2⟩, row⟩

/-- 被命名对象属于原推导的传递界。 -/
theorem Ra_si_name_d.output_l {A T W p x : M.Domain} (h : Ra_si_name_d A T W p x) :
    M.TransitiveSet T ∧ M.mem x T := by
  obtain_dep ⟨e, ep, D, dW, z, hz, i, hi, n, hn, m, hm, S, hs, L, hl, F, hf, R, hr, t, ht, X, hx, η, hη, Q, hQ, g, hg, c, hc,
    head, num, seq, mn, in', ls, trace, row⟩ := h
  exact ⟨trace.1.trans, (trace.1.at_l row.pc_l).2.2.1⟩

end YesMetaZFC.SetTheory.InnerModel

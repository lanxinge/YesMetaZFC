import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProofCode
import YesMetaZFC.SetTheory.Ord.Code.NaturalTuple

/-! # 相对构造推导的编号行表

每个编号行记规则号及三个坐标。叶坐标查降序序数表，取迹和有限基的
坐标查同一推导中较低的行。用同一编号行表核验两份推导时，沿原推导
的内部高度归纳，先得到构造码相等，再应用原求值的单值性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

set_predicate Ra_si_row_d / ra_si_row_m (F R i h c x) in M :=
  ⟪∃ p ∈ F, rd_entry0_sat_l(i, p, R) ∧ rd_triple0_sat_l(p, h, c, x)⟫

set_predicate Ra_si_child_d / ra_si_child_m (T F R h i c) in M :=
  ⟪∃ j ∈ h, ∃ x ∈ T, Ra_si_row_d(F, R, i, j, c, x)⟫

variable (k : M.Models KP) in
set_predicate Ra_si_rule_d / ra_si_rule_m (T F R L m h c q a b d) in M using k.1 :=
  ⟪(num0_sat_l[0] (q) ∧ num0_sat_l[0] (b) ∧ num0_sat_l[0] (d) ∧ a ∈ m ∧
      ∃ α ∈ T, rd_entry0_sat_l(a, α, L) ∧ Pc_leaf_d(T, c, α)) ∨
    (num0_sat_l[14] (q) ∧ num0_sat_l[0] (b) ∧ num0_sat_l[0] (d) ∧
      ∃ u ∈ T, Ra_pc_mark_d(T, c, u) ∧ Ra_si_child_d(T, F, R, h, a, u)) ∨
    (⋁ˡ f ∈ rd_menu_l, num0_sat_l[pc_tag_l f] (q) ∧ ∃ u ∈ T, ∃ v ∈ T, ∃ w ∈ T,
      pc_node_read_l[f] (T, c, u, v, w) ∧ Ra_si_child_d(T, F, R, h, a, u) ∧
      Ra_si_child_d(T, F, R, h, b, v) ∧ Ra_si_child_d(T, F, R, h, d, w))⟫

private theorem ra_si_row_delta_l {n} (F R i h c x : Term n) : (ra_si_row_m F R i h c x).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_triple0_delta_l ..))

private theorem ra_si_child_delta_l {n} (T F R h i c : Term n) : (ra_si_child_m T F R h i c).IsDelta0 :=
  .existsMem _ (.existsMem _ (ra_si_row_delta_l ..))

theorem ra_si_rule_delta_l {n} (T F R L m h c q a b d : Term n) :
    (ra_si_rule_m T F R L m h c q a b d).IsDelta0 := by
  refine .disj ?_ (.disj ?_ ?_)
  · exact .conj (num0_delta_l ..) <| .conj (num0_delta_l ..) <| .conj (num0_delta_l ..) <|
      .conj (.mem ..) (.existsMem _ (.conj (rd_entry0_delta_l ..) (pc_leaf_delta_l ..)))
  · exact .conj (num0_delta_l ..) <| .conj (num0_delta_l ..) <| .conj (num0_delta_l ..) <|
      .existsMem _ (.conj (.existsMem _ (.conj (num0_delta_l ..) (kpair0_delta_l ..))) (ra_si_child_delta_l ..))
  · apply rd_any_delta_l
    intro f
    exact .conj (num0_delta_l ..) <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
      .conj (pc_node_delta_l _ f ..) <| .conj (ra_si_child_delta_l ..) <|
      .conj (ra_si_child_delta_l ..) (ra_si_child_delta_l ..)

variable (k : M.Models KP) in
set_predicate Ra_si_unpack_d / ra_si_unpack_m (T F R L m t X P h c z) in M using k.1 :=
  ⟪∃ q ∈ t, ∃ a ∈ t, ∃ b ∈ t, ∃ d ∈ t,
    Oc_sq_quad_d(t, X, P, q, a, b, d, z) ∧ Ra_si_rule_d(T, F, R, L, m, h, c, q, a, b, d)⟫

variable (k : M.Models KP) in
set_predicate Ra_si_trace_d / ra_si_trace_m (A n m S L T F R t X η P) in M using k, k.1 :=
  ⟪ra_pc_cert_sat_l(A, F, T) ∧ Oc_square_d(t, X, η, P) ∧ Fn0_d(n, F, R) ∧
    Fn0_d(m, T, L) ∧ Fn0_d(n, t, S) ∧
    ∀ i ∈ n, ∃ h ∈ T, ∃ c ∈ T, ∃ x ∈ T, ∃ z ∈ t,
      Ra_si_row_d(F, R, i, h, c, x) ∧ rd_entry0_sat_l(i, z, S) ∧ Ra_si_unpack_d(T, F, R, L, m, t, X, P, h, c, z)⟫

theorem ra_si_trace_delta_l {n} (A N m S L T F R t X η P : Term n) :
    (ra_si_trace_m A N m S L T F R t X η P).IsDelta0 :=
  .conj (ra_pc_cert_delta_l ..) <| .conj (oc_square_delta_l ..) <| .conj (fn0_delta_l ..) <|
    .conj (fn0_delta_l ..) <| .conj (fn0_delta_l ..) <| .forallMem _ <| .existsMem _ <| .existsMem _ <|
    .existsMem _ <| .existsMem _ <| .conj (ra_si_row_delta_l ..) <| .conj (rd_entry0_delta_l ..) <|
    .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .conj (oc_sq_quad_delta_l ..) (ra_si_rule_delta_l ..)

theorem Ra_si_row_d.pc_l {F R i h c x : M.Domain} (u : Ra_si_row_d F R i h c x) : Pc_at_d F h c x :=
  u.elim fun p h => ⟨p, h.1, h.2.2⟩

private theorem Ra_si_row_d.fields_l (k : M.Models KP) {n F R i h c x j d y : M.Domain}
    (r : Fn0_d n F R) (u : Ra_si_row_d F R i h c x) (v : Ra_si_row_d F R i j d y) :
    h = j ∧ c = d ∧ x = y := by
  obtain_dep ⟨p, _, ip, hp⟩ := u
  obtain_dep ⟨q, _, iq, hq⟩ := v
  have eq := (fn0_function_l k r).1.2 i p q ip iq
  subst q
  exact pc_triple_inj_l hp hq

private theorem Ra_si_trace_d.decode_l (Z : M.Models ZF)
    {A n m S L T F R t X η P i h c x : M.Domain}
    (g : Ra_si_trace_d A n m S L T F R t X η P) (hi : M.mem i n) (r : Ra_si_row_d F R i h c x) :
    ∃ z q a b d, Rd_entry_d i z S ∧ Oc_quad_d (kp_pair_l (ZF.modelsKP Z)) q a b d z ∧
      Ra_si_rule_d T F R L m h c q a b d := by
  obtain_dep ⟨cert, sq, fn, ls, fs, read⟩ := g
  obtain_dep ⟨h', _, c', _, x', _, z, _, r', iz, q, hq, a, ha, b, hb, d, hd, tuple, step⟩ := read i hi
  obtain ⟨rfl, rfl, rfl⟩ := r.fields_l (ZF.modelsKP Z) fn r'
  exact ⟨z, q, a, b, d, iz, sq.quad_l Z hq ha hb hd tuple, step⟩

private theorem Ra_si_rule_d.equal_l (k : M.Models KP)
    {T F R U G V L m n h l c e q a b d : M.Domain} (ls : Fn0_d m T L)
    (r : Ra_si_rule_d T F R L m h c q a b d) (s : Ra_si_rule_d U G V L n l e q a b d)
    (child : ∀ i v w, Ra_si_child_d T F R h i v → Ra_si_child_d U G V l i w → v = w) :
    c = e := by
  have tag_cut f : (14 : Nat) ≠ pc_tag_l f := by cases f <;> decide
  rcases r with ⟨q0, _, _, _, α, _, aα, hc⟩ | ⟨q14, _, _, u, _, hc, hu⟩ |
    ⟨f, _, qf, u, _, v, _, w, _, hc, hu, hv, hw⟩ <;>
  rcases s with ⟨r0, _, _, _, β, _, aβ, he⟩ | ⟨r14, _, _, u', _, he, hu'⟩ |
    ⟨g, _, rg, u', _, v', _, w', _, he, hu', hv', hw'⟩
  · have eq := (fn0_function_l k ls).1.2 a α β aα aβ
    subst β
    exact pc_leaf_unique_l k.1 hc he
  · exact ((by decide : ¬ (0 : Nat) = 14) (num_injective_l k q0 r14)).elim
  · exact ((Nat.ne_of_gt (pc_tag_pos_l g)).symm (num_injective_l k q0 rg)).elim
  · exact ((by decide : ¬ (14 : Nat) = 0) (num_injective_l k q14 r0)).elim
  · obtain_dep ⟨t, _, ht, hc⟩ := hc
    obtain_dep ⟨s, _, hs, he⟩ := he
    have eq := num_unique_l k.1 ht hs
    subst s
    rw [← child a u u' hu hu'] at he
    balance [kpair_unique_l, k.1]
  · exact (tag_cut g (num_injective_l k q14 rg)).elim
  · exact (Nat.ne_of_gt (pc_tag_pos_l f) (num_injective_l k qf r0)).elim
  · exact (tag_cut f (num_injective_l k r14 qf)).elim
  · have eq := pc_tag_inj_l (num_injective_l k qf rg)
    subst g
    rw [← child a u u' hu hu', ← child b v v' hv hv', ← child d w w' hw hw'] at he
    exact pc_node_unique_l k.1 hc he

private set_predicate Ra_si_agree_d / ra_si_agree_m (n F R G V h) in M :=
  ⟪∀ i ∈ n, ∀ c x l d y, Ra_si_row_d(F, R, i, h, c, x) → Ra_si_row_d(G, V, i, l, d, y) →
    Formula.satisfies_extensionalEq_iff_eq(c, d)⟫

/-- 同一编号和同一序数叶表确定所读值，允许重放使用不同的实际推导与方块。 -/
theorem ra_si_value_unique_l (Z : M.Models ZF)
    {A n m S L T F R t X η P U G V u Y ν Q i h c x l d y : M.Domain}
    (g : Ra_si_trace_d A n m S L T F R t X η P)
    (j : Ra_si_trace_d A n m S L U G V u Y ν Q)
    (hi : M.mem i n) (r : Ra_si_row_d F R i h c x) (s : Ra_si_row_d G V i l d y) : x = y := by
  let k := ZF.modelsKP Z
  let φ : UnarySchema 5 := { code := closedₛ ra_si_agree_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ : Env M 5 := ⟨fun i => [V, G, R, F, n].get i, fun _ => T⟩
  have sat a : φ.denote ρ a ↔ Ra_si_agree_d n F R G V a := by
    simp only [φ, schema_read, ra_si_agree_sat_l Z.1]; rfl
  suffices c = d by
    subst d
    exact ra_pc_unique_l Z g.1 j.1 r.pc_l s.pc_l
  apply (sat h).mp ((KPi.models_iff_l.mp (ZF.models_kpi_l Z)).2 φ ρ ?_ h) i hi c x l d y r s
  intro h ih
  apply (sat h).mpr
  intro i hi c x l d y r s
  obtain_dep ⟨z, q, a, b, e, iz, code, step⟩ := g.decode_l Z hi r
  obtain_dep ⟨z', q', a', b', e', iz', code', step'⟩ := j.decode_l Z hi s
  have eq := (fn0_function_l k g.2.2.2.2.1).1.2 i z z' iz iz'
  subst z'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := code.injective_l (kp_pair_l k) Z code'
  apply step.equal_l k g.2.2.2.1 step'
  intro a v w left right
  obtain_dep ⟨h', hh, x', _, p⟩ := left
  obtain_dep ⟨l', _, y', _, q⟩ := right
  have ha : M.mem a n := p.elim fun s hs => (fn0_function_l k g.2.2.1).input_mem_of_pairMember hs.2.1
  exact (sat h').mp (ih h' hh) a ha v x' l' w y' p q

end YesMetaZFC.SetTheory.InnerModel

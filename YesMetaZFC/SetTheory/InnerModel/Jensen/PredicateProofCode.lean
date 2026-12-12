import YesMetaZFC.SetTheory.InnerModel.ProofCode.Construction
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHistoryLocal

/-! # 相对 Jensen 层的构造推导

序数叶读出真正的相对 Jensen 初段。普通运算复用原构造码，另用一个标签表示
与谓词取迹。每个值都有有界历史证书，证书的单值性由内部高度归纳得出。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

set_predicate Ra_pc_mark_d / ra_pc_mark_m (T c a) in M :=
  ⟪∃ t ∈ T, num0_sat_l[14] (t) ∧ kpair0_sat_l(c, t, a)⟫

variable (k : M.Models KP) in
set_predicate Ra_pc_base_d / ra_pc_base_m (A T c x) in M using k, k.1 :=
  ⟪∃ a ∈ T, ∃ H ∈ T, Pc_leaf_d(T, c, a) ∧ Ra_history_d(A, a, x, H)⟫

set_predicate Ra_pc_cut_d / ra_pc_cut_m (A T F h c x) in M :=
  ⟪∃ a ∈ T, ∃ u ∈ T, Ra_pc_mark_d(T, c, a) ∧ Pc_read_d(F, h, a, u) ∧ Ra_cut_d(A, u, x)⟫

variable (k : M.Models KP) in
set_predicate Ra_pc_step_d / ra_pc_step_m (A T F h c x) in M using k, k.1 :=
  ⟪Ra_pc_base_d(A, T, c, x) ∨ Ra_pc_cut_d(A, T, F, h, c, x) ∨
    (⋁ˡ f ∈ rd_menu_l, pc_apply_sat_l[f] (T, F, h, c, x))⟫

private theorem ra_pc_step_delta_l {n} (A T F h c x : Term n) : (ra_pc_step_m A T F h c x).IsDelta0 :=
  .disj (.existsMem _ (.existsMem _ (.conj (pc_leaf_delta_l ..) (ra_history_delta_l ..))))
    (.disj (.existsMem _ (.existsMem _ (.conj (.existsMem _ (.conj (num0_delta_l ..) (kpair0_delta_l ..)))
      (.conj (pc_read_delta_l ..) (ra_cut_delta_l ..)))))
      (rd_any_delta_l _ _ (fun f => pc_apply_delta_l T F h c x f)))

abbrev Ra_pc_cert_d (A F T : M.Domain) : Prop := Pc_trace_d (Ra_pc_step_d A) F T

variable (k : M.Models KP) in
set_predicate Ra_pc_fields_d / ra_pc_cert_m (A F T) in M using k, k.1 satisfies ra_pc_fields_sat_l :=
  ⟪Formula.satisfies_isTransitive_iff(T) ∧ F ∈ T ∧ (∀ p ∈ F,
    ∃ h ∈ T, ∃ c ∈ T, ∃ x ∈ T, rd_triple0_sat_l(p, h, c, x) ∧ KP.n0_sat_l(h) ∧ Ra_pc_step_d(A, T, F, h, c, x))⟫

theorem ra_pc_cert_delta_l {n} (A F T : Term n) : (ra_pc_cert_m A F T).IsDelta0 :=
  .conj (Formula.isTransitive_delta0 _) (.conj (.mem _ _) (.forallMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (rd_triple0_delta_l ..) (.conj (KP.n0_delta_l _) (ra_pc_step_delta_l ..))))))))

theorem ra_pc_cert_sat_l (k : M.Models KP) {n} (ρ : Env M n) (A F T : Term n) :
    Formula.satisfies ρ (ra_pc_cert_m A F T) ↔ Ra_pc_cert_d (A.eval ρ) (F.eval ρ) (T.eval ρ) :=
  (ra_pc_fields_sat_l k ρ A F T).trans ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.trans, h.graph, h.row⟩⟩

theorem Ra_pc_step_d.mono_l {A T U F G h c x : M.Domain} (s : Ra_pc_step_d A T F h c x)
    (ht : M.MemberSubset T U) (hf : M.MemberSubset F G) : Ra_pc_step_d A U G h c x := by
  rcases s with ⟨a, ha, H, hH, ⟨t, htT, e, hc⟩, s⟩ | ⟨a, ha, u, hu, ⟨t, htT, e, hc⟩, hr, s⟩ | ⟨f, hmenu, s⟩
  · exact .inl ⟨a, ht a ha, H, ht H hH, ⟨t, ht t htT, e, hc⟩, s⟩
  · exact .inr (.inl ⟨a, ht a ha, u, ht u hu, ⟨t, ht t htT, e, hc⟩, hr.mono_l hf, s⟩)
  · exact .inr (.inr ⟨f, hmenu, s.mono_l ht hf⟩)

/-- 证书只读取它的传递界上的谓词迹。 -/
theorem ra_pc_congr_l (Z : M.Models ZF) {A B F T : M.Domain} (h : Ra_pc_cert_d A F T)
    (same : ∀ x, M.mem x T → (M.mem x A ↔ M.mem x B)) : Ra_pc_cert_d B F T := by
  refine ⟨h.trans, h.graph, fun p hp => ?_⟩
  obtain_dep ⟨n, hn, c, hc, x, hx, ht, on, s⟩ := h.row p hp
  refine ⟨n, hn, c, hc, x, hx, ht, on, ?_⟩
  rcases s with ⟨a, ha, H, hH, l, r⟩ | ⟨a, ha, u, hu, m, r, cut⟩ | ⟨f, hf, s⟩
  · exact .inl ⟨a, ha, H, hH, l, ra_history_congr_l Z r (fun t ht => same t (h.trans x hx t ht))⟩
  · exact .inr (.inl ⟨a, ha, u, hu, m, r, ra_cut_iff_l.mpr fun t =>
      ((ra_cut_iff_l.mp cut) t).trans (and_congr_right fun ht => same t (h.trans u hu t ht))⟩)
  · exact .inr (.inr ⟨f, hf, s⟩)

private theorem ra_pc_leaf_mark_false_l (k : M.Models KP) {T U c a b : M.Domain}
    (h : Pc_leaf_d T c a) (g : Ra_pc_mark_d U c b) : False := by
  obtain_dep ⟨e, _, he, hc⟩ := h
  obtain_dep ⟨t, _, ht, hg⟩ := g
  have eq := (kpair_injective_l M hc hg).1
  subst t
  exact (by decide : ¬ (0 : Nat) = 14) (num_injective_l k he ht)

private theorem ra_pc_mark_node_false_l (k : M.Models KP) {T U c a b d e : M.Domain} {f : Rd_sym}
    (h : Ra_pc_mark_d T c a) (g : Pc_node_d f U c b d e) : False := by
  obtain_dep ⟨t, _, ht, hc⟩ := h
  obtain_dep ⟨s, _, _, _, hs, _, hg⟩ := g
  have eq := (kpair_injective_l M hc hg).1
  subst s
  exact (show (14 : Nat) ≠ pc_tag_l f by cases f <;> decide) (num_injective_l k ht hs)

private set_predicate Ra_pc_agree_d / ra_pc_agree_m (F G n) in M :=
  ⟪∀ c x y m, Pc_at_d(F, n, c, x) → Pc_at_d(G, m, c, y) → Formula.satisfies_extensionalEq_iff_eq(x, y)⟫

/-- 允许两份真实行表使用不同高度和界，同一相对构造码仍只有一个值。 -/
theorem ra_pc_unique_l (Z : M.Models ZF) {A F G T U n m c x y : M.Domain}
    (h : Ra_pc_cert_d A F T) (g : Ra_pc_cert_d A G U) (hx : Pc_at_d F n c x) (hy : Pc_at_d G m c y) : x = y := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let ρ : Env M 2 := ⟨fun i => [G, F].get i, fun _ => T⟩
  let φ : UnarySchema 2 := { code := closedₛ ra_pc_agree_m (.bound 2) (.bound 1) .newest }
  have sat i : φ.denote ρ i ↔ Ra_pc_agree_d F G i := by
    simp only [φ, schema_read, ra_pc_agree_sat_l Z.1]; rfl
  apply (sat n).mp ((KPi.models_iff_l.mp K).2 φ ρ ?_ n) c x y m hx hy
  intro n ih
  apply (sat n).mpr
  intro c x y m hx hy
  have child {a u v} (p : Pc_read_d F n a u) (q : Pc_read_d G m a v) : u = v := by
    obtain_dep ⟨i, hi, p⟩ := p
    obtain_dep ⟨j, _, q⟩ := q
    exact (sat i).mp (ih i hi) a u v j p q
  rcases (h.at_l hx).2.2.2.2 with ⟨a, _, H, _, l, s⟩ | ⟨a, _, u, _, l, p, s⟩ |
    ⟨f, _, a, _, b, _, d, _, u, _, v, _, w, _, l, p, q, r, s⟩ <;>
    rcases (g.at_l hy).2.2.2.2 with ⟨a', _, H', _, l', s'⟩ | ⟨a', _, u', _, l', p', s'⟩ |
      ⟨f', _, a', _, b', _, d', _, u', _, v', _, w', _, l', p', q', r', s'⟩
  · have e := pc_leaf_inj_l l l'
    subst a'
    exact ja_value_unique_l K (ra_history_sound_l Z s).1 (ra_history_sound_l Z s').1
  · exact (ra_pc_leaf_mark_false_l k l l').elim
  · exact (pc_leaf_node_false_l k l l').elim
  · exact (ra_pc_leaf_mark_false_l k l' l).elim
  · obtain_dep ⟨t, _, _, ht⟩ := l
    obtain_dep ⟨t', _, _, ht'⟩ := l'
    obtain ⟨_, rfl⟩ := kpair_injective_l M ht ht'
    have e := child p p'
    subst u'
    exact ra_cut_unique_l Z.1 s s'
  · exact (ra_pc_mark_node_false_l k l l').elim
  · exact (pc_leaf_node_false_l k l' l).elim
  · exact (ra_pc_mark_node_false_l k l' l).elim
  · obtain_dep ⟨rfl, rfl, rfl, rfl⟩ := pc_node_inj_l k l l'
    have eu := child p p'
    have ev := child q q'
    have ew := child r r'
    subst u' v' w'
    exact rd_fun_unique_l Z.1 s s'

end YesMetaZFC.SetTheory.InnerModel

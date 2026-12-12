import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureStageCode
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLimitStage

/-! # 规范极限结果的对象语言证书

等价类决定原商，原商决定坍塌与阶段投影。良基时结果是测度层与新箭头列的
有序对；原商不良基时结果为空。阶段图上的初等性用于证明这一算子有值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) in
set_predicate Dj_limit_succ_d / dj_limit_succ_m (α L Q G K b Y V P) in M using hE :=
  ⟪∃ A p H R q c C S E F, Dj_limit_raw_d(α, L, Q, G, A, p, H, R, q, c, C, S, E) ∧
    wc_iso_sat_l(C, E, Y, F) ∧ Di_mark_d(S, Y, F, V) ∧ Dj_lim_proj_d(α, q, F, P) ∧
    (∃ i ∈ α, ∃ a, rd_entry0_sat_l(i, a, K)) ∧
    (∀ i a f, rd_entry0_sat_l(i, a, K) → rd_entry0_sat_l(i, f, P) → rd_entry0_sat_l(a, b, f))⟫

theorem Dj_limit_succ_d.unique_l (Z : M.Models ZF) {α L Q G K b Y V P b' Y' V' P' : M.Domain}
    (s : Dj_limit_succ_d α L Q G K b Y V P) (t : Dj_limit_succ_d α L Q G K b' Y' V' P') :
    b = b' ∧ Y = Y' ∧ V = V' ∧ P = P' := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨A, p, H, R, q, c, C, S, E, F, raw, iso, mark, proj, ne, crit⟩ := s
  obtain_dep ⟨A', p', H', R', q', c', C', S', E', F', raw', iso', mark', proj', _, crit'⟩ := t
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := raw.unique_l k raw'
  have eY := iso.unique_l Z iso'
  have eF := iso.graph_unique_l Z iso'
  subst Y' F'
  have eV := Z.1.eq_of_same_members V V' fun y => (mark y).trans (mark' y).symm
  have eP := proj.unique_l k proj'
  subst P'
  obtain_dep ⟨i, hi, a, ia⟩ := ne
  obtain_dep ⟨f, fi⟩ := (proj.2.2.1 i).mp hi
  have entries := (proj.2.2.2 i f fi).2
  obtain_dep ⟨u, B, up, uq, fb⟩ := (entries a b).mp (crit i a f ia fi)
  obtain_dep ⟨v, D, vp, vq, fb'⟩ := (entries a b').mp (crit' i a f ia fi)
  have eq := kpair_unique_l M Z.1 up vp
  have bd := (fn0_function_l k raw.2.1.projection).1.2 v B D (eq ▸ uq) vq
  exact ⟨(fn0_function_l k iso.function).1.2 D b b' (bd ▸ fb) fb', rfl, eV, rfl⟩

variable (hE : Extensional M) in
set_predicate Dj_limit_fail_d / dj_limit_fail_m (α L Q G) in M using hE :=
  ⟪∃ A p H R q c C S E, Dj_limit_raw_d(α, L, Q, G, A, p, H, R, q, c, C, S, E) ∧ ¬ wf_rel_sat_l(C, E)⟫

theorem dj_limit_disjoint_l (k : M.Models KP) {α L Q G K b Y V P : M.Domain}
    (succ : Dj_limit_succ_d α L Q G K b Y V P) (fail : Dj_limit_fail_d α L Q G) : False := by
  obtain_dep ⟨A, p, H, R, q, c, C, S, E, F, raw, iso, _, _, _, _⟩ := succ
  obtain_dep ⟨A', p', H', R', q', c', C', S', E', raw', n⟩ := fail
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := raw.unique_l k raw'
  exact n (iso.well_founded_l k)

variable (hE : Extensional M) in
set_predicate Dj_limit_out_d / dj_limit_out_m (α L Q G K r) in M using hE :=
  ⟪(∃ b Y V P t, Rd_triple_d(t, b, Y, V) ∧ kpair_sat_l(r, t, P) ∧ Dj_limit_succ_d(α, L, Q, G, K, b, Y, V, P)) ∨
    (Formula.satisfies_isEmpty_iff(r) ∧ Dj_limit_fail_d(α, L, Q, G))⟫

theorem Dj_limit_out_d.unique_l (Z : M.Models ZF) {α L Q G K r s : M.Domain}
    (hr : Dj_limit_out_d α L Q G K r) (hs : Dj_limit_out_d α L Q G K s) : r = s := by
  let k := ZF.modelsKP Z
  rcases hr with ⟨b, Y, V, P, t, ht, rt, next⟩ | ⟨empty, fail⟩ <;>
    rcases hs with ⟨b', Y', V', P', t', ht', st, next'⟩ | ⟨empty', fail'⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := next.unique_l Z next'
    have eq := rd_fun_unique_l Z.1 (rd_triple_value_l Z.1 ht) (rd_triple_value_l Z.1 ht')
    exact kpair_unique_l M Z.1 (eq ▸ rt) st
  · exact (dj_limit_disjoint_l k next fail').elim
  · exact (dj_limit_disjoint_l k next' fail).elim
  · exact Z.1.eq_of_same_members _ _ fun x => iff_of_false (empty x) (empty' x)

theorem dj_limit_out_total_l (Z : M.Models ZF) {α L Q G K : M.Domain}
    (diagram : Dj_lim_diagram_d (kp_pair_l (ZF.modelsKP Z)) α L Q G K) (ne : ∃ i, M.mem i α) :
    ∃ r, Dj_limit_out_d α L Q G K r ∧ ∀ s, Dj_limit_out_d α L Q G K s → s = r := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨A, p, H, R, q, c, C, S, E, raw, lift⟩ := dj_jensen_limit_l Z diagram ne
  suffices ex : ∃ r, Dj_limit_out_d α L Q G K r by
    obtain ⟨r, hr⟩ := ex
    exact ⟨r, hr, fun s hs => hs.unique_l Z hr⟩
  classical
  by_cases wf : Wf_rel_d C E
  · obtain_dep ⟨Y, F, V, d, W, P, b, iso, pred, _, _, proj, _, _, crit⟩ := lift wf
    obtain ⟨u, hu⟩ := I.total Y V
    obtain ⟨t, ht⟩ := I.total b u
    obtain ⟨r, hr⟩ := I.total t P
    have nonempty : ∃ i, M.mem i α ∧ ∃ a, Rd_entry_d i a K :=
      ne.imp fun i hi => ⟨hi, (diagram.index_domain i).mp hi⟩
    exact ⟨r, Or.inl ⟨b, Y, V, P, t, ⟨u, hu, ht⟩, hr, A, p, H, R, q, c, C, S, E, F, raw, iso, pred, proj, nonempty, crit⟩⟩
  · obtain ⟨e, he⟩ := KP.exists_empty k
    exact ⟨e, Or.inr ⟨he, A, p, H, R, q, c, C, S, E, raw, wf⟩⟩

end YesMetaZFC.SetTheory.InnerModel

import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLevel
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaComposition

/-! # 单测度层与规范后继的对象语言证书

原函数族、商关系、坍塌图与常值图在原语言中分别读取。因而良基后继的
载体、谓词、测度序数和过渡映射可以作为同一递归记录的唯一值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Dj_stage0_d / dj_stage_m (D X U) in M using k, k.1 :=
  ⟪(∃ a, KP.ord0_sat_l(a) ∧ Ja_value_d(U, a, X)) ∧ KP.ord0_sat_l(D) ∧ D ∈ X ∧
    sf_ultra_sat_l(X, D, U) ∧ Dj_press_down_d(X, D, U) ∧
    (∀ x ∈ D, ∃ A, A ∈ U ∧ (∀ i ∈ A, x ∈ i))⟫

theorem dj_stage0_iff_l {D X U : M.Domain} : Dj_stage0_d D X U ↔ Dj_stage_d D X U := by
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
    fun h => ⟨h.level, h.ordinal, h.index, h.ultra, h.normal, h.tails⟩⟩

theorem dj_stage_read_l (k : M.Models KP) {n} (ρ : Env M n) (D X U : Term n) :
    Formula.satisfies ρ (dj_stage_m D X U) ↔ Dj_stage_d (D.eval ρ) (X.eval ρ) (U.eval ρ) :=
  (dj_stage_sat_l k ρ D X U).trans dj_stage0_iff_l

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) in
set_predicate Dj_stage_model_d / dj_stage_model_m (X U c A R) in M using I :=
  ⟪Ra_cut_d(U, X, A) ∧ Spred_d(c, X, A, R)⟫

theorem dj_stage_model_exists_l (Z : M.Models ZF) {D X U : M.Domain} (h : Dj_stage_d D X U) :
    ∃ c A R, Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) X U c A R := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨A, cut⟩ := ra_cut_exists_l k U X
  obtain_dep ⟨c, R, model⟩ := spred_exists_l (kp_pair_l k) Z ⟨D, h.index⟩ (fun x hx => (cut.1 x hx).1)
  exact ⟨c, A, R, cut, model⟩

theorem Dj_stage_model_d.unique_l {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M} (hE : Extensional M)
    {X U c A R d B S : M.Domain} (s : Dj_stage_model_d I X U c A R) (t : Dj_stage_model_d I X U d B S) :
    c = d ∧ A = B ∧ R = S := by
  have eq := ra_cut_unique_l hE s.1 t.1
  subst B
  have h := spred_unique_l I hE s.2 t.2
  exact ⟨h.1, rfl, h.2⟩

variable (hE : Extensional M) in
set_predicate Dj_succ_d / dj_succ_m (D X U b Y V j) in M using hE :=
  ⟪∃ R G c p C T F, Dj_raw_d(D, X, U, R, c, G, p, C, T) ∧ wc_iso_sat_l(C, T, Y, F) ∧
    Dj_collapse_pred_d(U, p, F, Y, V) ∧ Fn0_d(X, Y, j) ∧ rd_entry0_sat_l(D, b, j) ∧
    (∀ x y, rd_entry0_sat_l(x, y, j) ↔ x ∈ X ∧ Dj_real_const_d(D, p, F, x, y))⟫

theorem Dj_succ_d.unique_l (Z : M.Models ZF) {D X U b Y V j b' Y' V' j' : M.Domain}
    (s : Dj_succ_d D X U b Y V j) (t : Dj_succ_d D X U b' Y' V' j') :
    b = b' ∧ Y = Y' ∧ V = V' ∧ j = j' := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨R, G, c, p, C, T, F, raw, iso, pred, fn, db, read⟩ := s
  obtain_dep ⟨R', G', c', p', C', T', F', raw', iso', pred', fn', db', read'⟩ := t
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := raw.unique_l k raw'
  have eY := iso.unique_l Z iso'
  have eF := iso.graph_unique_l Z iso'
  subst Y' F'
  have eV : V = V' := Z.1.eq_of_same_members _ _ fun x => (pred x).trans (pred' x).symm
  have ej : j = j' := fn.ext_l Z.1 fn' fun x hx => by
    obtain_dep ⟨y, _, xy⟩ := fn.2.1 x hx
    exact ⟨y, xy, (read' x y).mpr ((read x y).mp xy)⟩
  subst j'
  exact ⟨(fn0_function_l k fn).1.2 D b b' db db', rfl, eV, rfl⟩

/-- 良基原商的唯一后继同时提供带谓词初等映射。 -/
theorem dj_succ_of_wf_l (Z : M.Models ZF) {D X U R c G p C T : M.Domain} (s : Dj_stage_d D X U)
    (raw : Dj_raw_d D X U R c G p C T) (wf : Wf_rel_d C T) :
    ∃ b Y V j, Dj_succ_d D X U b Y V j ∧ Dj_stage_d b Y V ∧ M.mem D b ∧
      (∀ x, M.mem x D → Rd_entry_d x x j) ∧
      ∃ A, Ra_cut_d U X A ∧ Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) X A Y V j := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨Y, F, V, b, j, A, stage, iso, pred, cut, emb, db, lt, fixed, graph, _, _⟩ :=
    dj_jensen_successor_l Z s raw.2.2.1 ((rp_model0_iff_l k).mp raw.2.2.2) raw.2.1 wf
  have fn : Fn0_d X Y j := by
    obtain_dep ⟨_, _, _, _, _, _, m⟩ := emb
    exact fn0_of_function_l k m.inject.1
  exact ⟨b, Y, V, j, ⟨R, G, c, p, C, T, F, raw, iso, pred, fn, db, graph⟩, stage, lt, fixed, A, cut, emb⟩

theorem dj_succ_stage_l (Z : M.Models ZF) {D X U b Y V j : M.Domain}
    (s : Dj_stage_d D X U) (succ : Dj_succ_d D X U b Y V j) :
    Dj_stage_d b Y V ∧ M.mem D b ∧ (∀ x, M.mem x D → Rd_entry_d x x j) ∧
      ∃ A, Ra_cut_d U X A ∧ Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) X A Y V j := by
  have w := succ
  obtain_dep ⟨R, G, c, p, C, T, F, raw, iso, _, _, _, _⟩ := w
  obtain_dep ⟨b', Y', V', j', next, props⟩ := dj_succ_of_wf_l Z s raw (iso.well_founded_l (ZF.modelsKP Z))
  obtain ⟨rfl, rfl, rfl, rfl⟩ := next.unique_l Z succ
  exact props

/-- 规范后继的坍塌前后，源临界点的实际子集完全相同。 -/
theorem Dj_succ_d.subsets_l (Z : M.Models ZF) {D X U b Y V j A : M.Domain}
    (next : Dj_succ_d D X U b Y V j) (stage : Dj_stage_d D X U)
    (sub : M.MemberSubset A D) : M.mem A X ↔ M.mem A Y := by
  obtain_dep ⟨a, oa, hX⟩ := stage.level
  obtain_dep ⟨R, G, c, p, C, T, F, raw, iso, _, _, _, _⟩ := next
  exact dj_preserve_subsets_l Z oa hX stage.ordinal stage.index stage.ultra stage.normal stage.tails
    raw.2.1 raw.2.2.1 ((rp_model0_iff_l (ZF.modelsKP Z)).mp raw.2.2.2) iso sub

theorem dj_succ_arrow_l (Z : M.Models ZF) {D X U b Y V j c A R d B S : M.Domain}
    (s : Dj_stage_d D X U) (succ : Dj_succ_d D X U b Y V j)
    (src : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) X U c A R)
    (dst : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) Y V d B S) :
    Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j src.2.1 dst.2.1 := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨_, _, _, A', cut, emb⟩ := dj_succ_stage_l Z s succ
  obtain_dep ⟨c', R', d', S', sx, sy, m⟩ := emb
  have hs : Dj_stage_model_d I X U c' A' R' := ⟨cut, sx⟩
  obtain ⟨rfl, rfl, rfl⟩ := hs.unique_l Z.1 src
  have cutV : Ra_cut_d V Y V := ⟨fun x hx => ⟨sy.2.1 x hx, hx⟩, fun _ _ hx => hx⟩
  have hB := ra_cut_unique_l Z.1 dst.1 cutV
  subst B
  obtain ⟨rfl, rfl⟩ := spred_unique_l I Z.1 sy dst.2
  exact m

variable (hE : Extensional M) in
set_predicate Dj_succ_fail_d / dj_succ_fail_m (D X U) in M using hE :=
  ⟪∃ R G c p C T, Dj_raw_d(D, X, U, R, c, G, p, C, T) ∧ ¬ wf_rel_sat_l(C, T)⟫

theorem dj_succ_disjoint_l (k : M.Models KP) {D X U b Y V j : M.Domain}
    (succ : Dj_succ_d D X U b Y V j) (fail : Dj_succ_fail_d D X U) : False := by
  obtain_dep ⟨R, G, c, p, C, T, F, raw, iso, _, _, _, _⟩ := succ
  obtain_dep ⟨R', G', c', p', C', T', raw', n⟩ := fail
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := raw.unique_l k raw'
  exact n (iso.well_founded_l k)

variable (hE : Extensional M) in
set_predicate Dj_succ_out_d / dj_succ_out_m (D X U r) in M using hE :=
  ⟪(∃ b Y V j t, Rd_triple_d(t, b, Y, V) ∧ kpair_sat_l(r, t, j) ∧ Dj_succ_d(D, X, U, b, Y, V, j)) ∨
    (Formula.satisfies_isEmpty_iff(r) ∧ Dj_succ_fail_d(D, X, U))⟫

theorem Dj_succ_out_d.unique_l (Z : M.Models ZF) {D X U r s : M.Domain}
    (hr : Dj_succ_out_d D X U r) (hs : Dj_succ_out_d D X U s) : r = s := by
  let k := ZF.modelsKP Z
  rcases hr with ⟨b, Y, V, j, t, ht, rt, next⟩ | ⟨empty, fail⟩ <;>
    rcases hs with ⟨b', Y', V', j', t', ht', st, next'⟩ | ⟨empty', fail'⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := next.unique_l Z next'
    have eq := rd_fun_unique_l Z.1 (rd_triple_value_l Z.1 ht) (rd_triple_value_l Z.1 ht')
    exact kpair_unique_l M Z.1 (eq ▸ rt) st
  · exact (dj_succ_disjoint_l k next fail').elim
  · exact (dj_succ_disjoint_l k next' fail).elim
  · exact Z.1.eq_of_same_members _ _ fun x => iff_of_false (empty x) (empty' x)

/-- 每个实际单测度层都有唯一的后继结果。空记录精确表示原关系商不良基。 -/
theorem dj_succ_out_total_l (Z : M.Models ZF) {D X U : M.Domain} (stage : Dj_stage_d D X U) :
    ∃ r, Dj_succ_out_d D X U r ∧ ∀ s, Dj_succ_out_d D X U s → s = r := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨a, oa, ha⟩ := stage.level
  obtain_dep ⟨R, G, c, p, C, T, raw⟩ := dj_ultrapower_l Z oa ha stage.index stage.ultra.base
  suffices ex : ∃ r, Dj_succ_out_d D X U r by
    obtain ⟨r, hr⟩ := ex
    exact ⟨r, hr, fun s hs => hs.unique_l Z hr⟩
  classical
  by_cases wf : Wf_rel_d C T
  · obtain_dep ⟨b, Y, V, j, succ, _, _, _, _⟩ := dj_succ_of_wf_l Z stage raw wf
    obtain ⟨u, hu⟩ := I.total Y V
    obtain ⟨t, ht⟩ := I.total b u
    obtain ⟨r, hr⟩ := I.total t j
    exact ⟨r, Or.inl ⟨b, Y, V, j, t, ⟨u, hu, ht⟩, hr, succ⟩⟩
  · obtain ⟨e, he⟩ := KP.exists_empty k
    exact ⟨e, Or.inr ⟨he, R, G, c, p, C, T, raw, wf⟩⟩

end YesMetaZFC.SetTheory.InnerModel

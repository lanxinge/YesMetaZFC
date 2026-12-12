import YesMetaZFC.SetTheory.InnerModel.ProofCode.Syntax
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_Rules
/-! # 构造推导的有界局部规则 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate Pc_jh_d / pc_jh_m (W a x) in M :=
  ⟪S1_binary.matrix_anchor_l[(rc_value_s jh_op_s)] (rowₛ[], a, x, W, a)⟫

theorem pc_jh_delta_l {n} (W a x : Term n) : (pc_jh_m W a x).IsDelta0 :=
  (rc_value_s jh_op_s).matrix.delta0.bind_l _

theorem pc_jh_value_l (a x : M.Domain) : (∃ W, Pc_jh_d W a x) ↔ Jh_value_d a x :=
  ((rc_value_s jh_op_s).sat_l (jh_env_l a) a x).symm

variable (hKP : M.Models KP) in
set_predicate Pc_base_d / pc_base_m (T c x) in M using hKP, hKP.1 :=
  ⟪∃ a ∈ T, pc_leaf_sat_l(T, c, a) ∧ KP.ord0_sat_l(a) ∧ (∃ W ∈ T, pc_jh_sat_l(W, a, x))⟫

theorem pc_base_delta_l {n} (T c x : Term n) : (pc_base_m T c x).IsDelta0 :=
  .existsMem _ (.conj (pc_leaf_delta_l ..) (.conj (KP.ord0_delta_l _) (.existsMem _ (pc_jh_delta_l ..))))

variable (hKP : M.Models KP) (k : Rd_sym) in
set_predicate Pc_apply_d / pc_apply_m (T F h c x) in M using hKP, hKP.1 :=
  ⟪∃ a ∈ T, ∃ b ∈ T, ∃ d ∈ T, ∃ u ∈ T, ∃ v ∈ T, ∃ w ∈ T,
    pc_node_sat_l[k] (T, c, a, b, d) ∧ pc_read_sat_l(F, h, a, u) ∧
    pc_read_sat_l(F, h, b, v) ∧ pc_read_sat_l(F, h, d, w) ∧ rd_graph_sat_l[k] (u, v, w, x)⟫

theorem pc_apply_delta_l {n} (T F h c x : Term n) (k : Rd_sym) : (pc_apply_m k T F h c x).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (pc_node_delta_l ..) (.conj (pc_read_delta_l ..) (.conj (pc_read_delta_l ..)
      (.conj (pc_read_delta_l ..) (rd_graph_delta_l ..))))))))))

/-- 六个局部槽依次装入三个子码和三个子值，外层参数为码、高度、历史、集合界。 -/
noncomputable def pc_apply_s (k : Rd_sym) : Delta0UnarySchema 4 where
  code := closedₛ[pc_apply_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl] pc_apply_m k (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  delta0 := deltaₛ pc_apply_delta_l ..

noncomputable def Pc_step_d (T F h c x : M.Domain) : Prop := Pc_base_d T c x ∨ ∃ k, Pc_apply_d k T F h c x

set_predicate Pc_step_menu_d / pc_step_m (T F h c x) in M satisfies pc_step_read_l :=
  ⟪Pc_base_d(T, c, x) ∨ (⋁ˡ k ∈ rd_menu_l, pc_apply_sat_l[k] (T, F, h, c, x))⟫

theorem pc_step_delta_l {n} (T F h c x : Term n) : (pc_step_m T F h c x).IsDelta0 :=
  .disj (pc_base_delta_l ..) (rd_any_delta_l _ _ (fun k => pc_apply_delta_l T F h c x k))

theorem pc_step_sat_l (hKP : M.Models KP) {n} (ρ : Env M n) (T F h c x : Term n) :
    Formula.satisfies ρ (pc_step_m T F h c x) ↔ Pc_step_d (T.eval ρ) (F.eval ρ) (h.eval ρ) (c.eval ρ) (x.eval ρ) := by
  rw [pc_step_read_l hKP, Pc_step_menu_d, Pc_step_d]
  exact or_congr Iff.rfl ⟨fun ⟨k, _, h⟩ => ⟨k, h⟩, fun ⟨k, h⟩ => ⟨k, rd_menu_mem_l k, h⟩⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Rules

section _merged_1_Certificate
/-! # 内部构造推导的 Σ₁ 求值关系

历史中的每一行是 (内部自然数高度,码,值)。证书逐行检查，不假定历史先已
是函数；同一码的函数性将在内部高度归纳中证明。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

/-- 普通和带谓词的构造推导共用同一种有限高度行表。 -/
structure Pc_trace_d (step : M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → Prop)
    (F T : M.Domain) : Prop where
  trans : M.TransitiveSet T
  graph : M.mem F T
  row : ∀ r, M.mem r F → ∃ h, M.mem h T ∧ ∃ c, M.mem c T ∧ ∃ x, M.mem x T ∧
    Rd_triple_d r h c x ∧ KP.N0_d h ∧ step T F h c x

abbrev Pc_cert_d (F T : M.Domain) : Prop := Pc_trace_d Pc_step_d F T

set_predicate Pc_cert_fields_d / pc_cert_m (F T) in M satisfies pc_cert_read_l :=
  ⟪Formula.satisfies_isTransitive_iff(T) ∧ F ∈ T ∧ (∀ p ∈ F,
    ∃ h ∈ T, ∃ c ∈ T, ∃ x ∈ T, rd_triple0_sat_l(p, h, c, x) ∧ KP.n0_sat_l(h) ∧ pc_step_sat_l(T, F, h, c, x))⟫

theorem pc_cert_delta_l {n} (F T : Term n) : (pc_cert_m F T).IsDelta0 :=
  .conj (Formula.isTransitive_delta0 _) (.conj (.mem _ _) (.forallMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (rd_triple0_delta_l ..) (.conj (KP.n0_delta_l _) (pc_step_delta_l ..))))))))

theorem pc_cert_sat_l (hKP : M.Models KP) {n} (ρ : Env M n) (F T : Term n) :
    Formula.satisfies ρ (pc_cert_m F T) ↔ Pc_cert_d (F.eval ρ) (T.eval ρ) := by
  simp only [pc_cert_m, Formula.satisfies_conj_iff, Formula.satisfies_isTransitive_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_forallMem_iff, Formula.satisfies_existsMem_iff,
    rd_triple0_sat_l hKP.1, KP.n0_sat_l hKP.1, pc_step_sat_l hKP,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.trans, h.graph, h.row⟩⟩

theorem Pc_trace_d.at_l {step : M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    {F T h c x : M.Domain} (hf : Pc_trace_d step F T) (hx : Pc_at_d F h c x) :
    M.mem h T ∧ M.mem c T ∧ M.mem x T ∧ KP.N0_d h ∧ step T F h c x := by
  obtain_dep ⟨r, hr, hx⟩ := hx
  obtain_dep ⟨n, hn, d, hd, y, hy, hp, ho, hs⟩ := hf.row r hr
  obtain ⟨rfl, rfl, rfl⟩ := pc_triple_inj_l hp hx
  exact ⟨hn, hd, hy, ho, hs⟩

noncomputable def Pc_rank_d (h c x : M.Domain) : Prop := ∃ T F, Pc_cert_d F T ∧ Pc_at_d F h c x

noncomputable def pc_rank_s : S1_binary 1 where
  matrix := {
    code := closedₛ Formula.existsMem .newest (.conj (pc_cert_m .newest (.bound 1))
      (pc_at_m .newest (.bound 4) (.bound 3) (.bound 2)))
    delta0 := deltaₛ .existsMem _ (.conj (pc_cert_delta_l ..) (pc_at_delta_l ..)) }

theorem pc_rank_sat_l (hKP : M.Models KP) (ρ : Env M 1) (c x : M.Domain) :
    pc_rank_s.schema.denote ρ c x ↔ Pc_rank_d (ρ.bound 0) c x := by
  rw [S1_binary.sat_l]
  simp only [schema_read, pc_rank_s, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, pc_cert_sat_l hKP, pc_at_sat_l hKP.1]
  change (∃ T F, M.mem F T ∧ Pc_cert_d F T ∧ Pc_at_d F (ρ.bound 0) c x) ↔ _
  exact ⟨fun ⟨T, F, _, hf, hx⟩ => ⟨T, F, hf, hx⟩, fun ⟨T, F, hf, hx⟩ => ⟨T, F, hf.graph, hf, hx⟩⟩

set_predicate Pc_rank_syntax_d / pc_rank_m (h c x) in M satisfies pc_rank_anchor_read_l :=
  ⟪binary_pred_anchor_l[pc_rank_s.schema] (constₛ(1,h), c, x, h)⟫

theorem pc_rank_formula_l (hKP : M.Models KP) {n} (ρ : Env M n) (h c x : Term n) :
    Formula.satisfies ρ (pc_rank_m h c x) ↔ Pc_rank_d (h.eval ρ) (c.eval ρ) (x.eval ρ) := by
  rw [pc_rank_m, binary_pred_sat_l, pc_rank_sat_l hKP]

noncomputable def Pc_eval_d (c x : M.Domain) : Prop := ∃ h, Pc_rank_d h c x

noncomputable def pc_eval_s : S1_binary 0 where
  matrix := {
    code := closedₛ Formula.existsMem .newest (Formula.existsMem (.bound 1)
      (.conj (pc_cert_m .newest (.bound 2)) (pc_at_m .newest (.bound 1) (.bound 4) (.bound 3))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (pc_cert_delta_l ..) (pc_at_delta_l ..))) }

theorem pc_eval_sat_l (hKP : M.Models KP) (ρ : Env M 0) (c x : M.Domain) :
    pc_eval_s.schema.denote ρ c x ↔ Pc_eval_d c x := by
  rw [S1_binary.sat_l]
  simp only [schema_read, pc_eval_s, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, pc_cert_sat_l hKP, pc_at_sat_l hKP.1]
  change (∃ T h, M.mem h T ∧ ∃ F, M.mem F T ∧ Pc_cert_d F T ∧ Pc_at_d F h c x) ↔ _
  exact ⟨fun ⟨T, h, _, F, _, hf, hx⟩ => ⟨h, T, F, hf, hx⟩,
    fun ⟨h, T, F, hf, hx⟩ => ⟨T, h, (hf.at_l hx).1, F, hf.graph, hf, hx⟩⟩

set_predicate Pc_eval_syntax_d / pc_eval_m (c x) in M satisfies pc_eval_anchor_read_l :=
  ⟪binary_pred_anchor_l[pc_eval_s.schema] (rowₛ[], c, x, c)⟫

theorem pc_eval_formula_l (hKP : M.Models KP) {n} (ρ : Env M n) (c x : Term n) :
    Formula.satisfies ρ (pc_eval_m c x) ↔ Pc_eval_d (c.eval ρ) (x.eval ρ) := by
  rw [pc_eval_m, binary_pred_sat_l, pc_eval_sat_l hKP]

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Certificate

section _merged_2_Uniqueness
/-! # 同一码的求值一致性

对第一份推导的内部高度归纳，同时允许第二份推导有任意高度。
由此证书的函数性是结论，而不依赖外部良基性或证明码反射假设。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem pc_rank_unique_l (hM : M.Models KPi) {h c x y : M.Domain}
    (hx : Pc_rank_d h c x) (hy : Pc_eval_d c y) : x = y := by
  obtain_dep ⟨hKP, hi⟩ := KPi.models_iff_l.mp hM
  let ψ : UnarySchema 0 := { code := closedₛ .forallE (.forallE (.forallE (.imp
    (.conj (pc_rank_m (.bound 3) (.bound 2) (.bound 1)) (pc_eval_m (.bound 2) .newest))
      (Formula.extensionalEq (.bound 1) .newest)))) }
  have hψ n : ψ.denote (jh_env_l h) n ↔ ∀ c x y, Pc_rank_d n c x → Pc_eval_d c y → x = y := by
    simp only [schema_eval, ψ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_conj_iff, pc_rank_formula_l hKP, pc_eval_formula_l hKP,
      Formula.satisfies_extensionalEq_iff_eq hKP.1]
    exact ⟨fun h c x y hx hy => h c x y ⟨hx, hy⟩, fun h c x y ⟨hx, hy⟩ => h c x y hx hy⟩
  apply (hψ h).mp (hi ψ (jh_env_l h) ?_ h) c x y hx hy
  intro n ih
  apply (hψ n).mpr
  rintro c x y ⟨T, F, hF, hx⟩ ⟨m, U, G, hG, hy⟩
  have agree {d u v} (hu : Pc_read_d F n d u) (hv : Pc_read_d G m d v) : u = v := by
    obtain_dep ⟨i, hi, hu⟩ := hu
    obtain_dep ⟨j, _, hv⟩ := hv
    exact (hψ i).mp (ih i hi) d u v ⟨T, F, hF, hu⟩ ⟨j, U, G, hG, hv⟩
  rcases (hF.at_l hx).2.2.2.2 with hx | ⟨k, hx⟩ <;>
    rcases (hG.at_l hy).2.2.2.2 with hy | ⟨l, hy⟩
  · obtain_dep ⟨a, _, hc, _, W, _, hx⟩ := hx
    obtain_dep ⟨b, _, hd, _, V, _, hy⟩ := hy
    have he := pc_leaf_inj_l hc hd; subst b
    exact jh_value_unique_l hM ((pc_jh_value_l a x).mp ⟨W, hx⟩) ((pc_jh_value_l a y).mp ⟨V, hy⟩)
  · obtain_dep ⟨a, _, hc, _⟩ := hx
    obtain_dep ⟨b, _, d, _, e, _, u, _, v, _, w, _, hd, _⟩ := hy
    exact (pc_leaf_node_false_l hKP hc hd).elim
  · obtain_dep ⟨a, _, b, _, d, _, u, _, v, _, w, _, hc, _⟩ := hx
    obtain_dep ⟨e, _, hd, _⟩ := hy
    exact (pc_leaf_node_false_l hKP hd hc).elim
  · obtain_dep ⟨a, _, b, _, d, _, u, _, v, _, w, _, hc, ha, hb, hd, hx⟩ := hx
    obtain_dep ⟨a', _, b', _, d', _, u', _, v', _, w', _, he, ha', hb', hd', hy⟩ := hy
    obtain_dep ⟨rfl, rfl, rfl, rfl⟩ := pc_node_inj_l hKP hc he
    have hu := agree ha ha'; subst u'
    have hv := agree hb hb'; subst v'
    have hw := agree hd hd'; subst w'
    exact rd_fun_unique_l hKP.1 hx hy

theorem pc_eval_unique_l (hM : M.Models KPi) {c x y : M.Domain} (hx : Pc_eval_d c x) (hy : Pc_eval_d c y) : x = y :=
  hx.elim fun _ hx => pc_rank_unique_l hM hx hy

end YesMetaZFC.SetTheory.InnerModel
end _merged_2_Uniqueness

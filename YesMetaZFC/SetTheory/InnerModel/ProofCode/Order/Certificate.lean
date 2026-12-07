import YesMetaZFC.SetTheory.InnerModel.ProofCode.SetCover
import YesMetaZFC.SetTheory.InnerModel.Order.Selection
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_Rule
/-! # 构造树的字典序规则

先比较构造符；同为叶时比较序数参数，同为同一运算时比较三个子码。
这里的关系参数随后实例化为较低内部高度的比较历史，不是外部树递归。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

noncomputable def Po_step_d (T : M.Domain) (R : M.Domain → M.Domain → Prop) (c d : M.Domain) : Prop :=
  (∃ a, M.mem a T ∧ ∃ b, M.mem b T ∧ Pc_leaf_d T c a ∧ Pc_leaf_d T d b ∧ M.mem a b) ∨
  (∃ t, M.mem t T ∧ ∃ s, M.mem s T ∧ ∃ a, M.mem a T ∧ ∃ b, M.mem b T ∧
    KPair_d M c t a ∧ KPair_d M d s b ∧ M.mem t s) ∨
  ∃ k a, M.mem a T ∧ ∃ b, M.mem b T ∧ ∃ e, M.mem e T ∧
    ∃ x, M.mem x T ∧ ∃ y, M.mem y T ∧ ∃ z, M.mem z T ∧
      Pc_node_d k T c a b e ∧ Pc_node_d k T d x y z ∧ Po_lex_d R a b e x y z

noncomputable def po_node_s (k : Rd_sym) : Delta0BinarySchema 3 where
  -- 参数为 (高度,历史,集合界)；六个局部变量依次是左右两棵树的三个子码。
  code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] Formula.existsMem (.bound 4) <| Formula.existsMem (.bound 5) <| Formula.existsMem (.bound 6) <|
    Formula.existsMem (.bound 7) <| Formula.existsMem (.bound 8) <| Formula.existsMem (.bound 9) <|
      .conj (pc_node_m k (.bound 10) (.bound 7) (.bound 5) (.bound 4) (.bound 3)) <|
        .conj (pc_node_m k (.bound 10) (.bound 6) (.bound 2) (.bound 1) .newest) <|
          .disj (pc_read_m (.bound 9) (.bound 8) (.bound 5) (.bound 2)) <|
            .conj (Formula.extensionalEq (.bound 5) (.bound 2)) <|
              .disj (pc_read_m (.bound 9) (.bound 8) (.bound 4) (.bound 1)) <|
                .conj (Formula.extensionalEq (.bound 4) (.bound 1))
                  (pc_read_m (.bound 9) (.bound 8) (.bound 3) .newest)
  delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (pc_node_delta_l ..) (.conj (pc_node_delta_l ..) (.disj (pc_read_delta_l ..)
      (.conj (.atom _ _ _) (.disj (pc_read_delta_l ..) (.conj (.atom _ _ _) (pc_read_delta_l ..))))))))))))

set_predicate Po_step_fields_d / po_step_m (T F h c d) in M satisfies po_step_read_l :=
  ⟪(∃ a ∈ T, ∃ b ∈ T, Pc_leaf_d(T, c, a) ∧ Pc_leaf_d(T, d, b) ∧ a ∈ b) ∨
    (∃ a ∈ T, ∃ b ∈ T, ∃ x ∈ T, ∃ y ∈ T, kpair0_sat_l(c, a, x) ∧ kpair0_sat_l(d, b, y) ∧ a ∈ b) ∨
    (⋁ˡ k ∈ rd_menu_l, binary_pred_anchor_l[(po_node_s k).toBinarySchema] (consₛ(h,consₛ(F,constₛ(1,T))), c, d, T))⟫

theorem po_step_delta_l {n} (T F h c d : Term n) : (po_step_m T F h c d).IsDelta0 :=
  .disj (.existsMem _ (.existsMem _ (.conj (pc_leaf_delta_l ..) (.conj (pc_leaf_delta_l ..) (.mem _ _)))))
    (.disj (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (.mem _ _)))))))
      (rd_any_delta_l _ _ (fun k => (po_node_s k).delta0.bind_l _)))

theorem po_step_sat_l (hE : Extensional M) {n} (ρ : Env M n) (T F h c d : Term n) :
    Formula.satisfies ρ (po_step_m T F h c d) ↔
      Po_step_d (T.eval ρ) (Pc_read_d (F.eval ρ) (h.eval ρ)) (c.eval ρ) (d.eval ρ) := by
  rw [po_step_read_l hE, Po_step_fields_d, Po_step_d]
  apply or_congr Iff.rfl; apply or_congr Iff.rfl
  have hs k : (po_node_s k).toBinarySchema.denote
      ⟨Surface.sp_cons (h.eval ρ) (Surface.sp_cons (F.eval ρ) (fun _ => T.eval ρ)), fun _ => T.eval ρ⟩ (c.eval ρ) (d.eval ρ) ↔
      ∃ a, M.mem a (T.eval ρ) ∧ ∃ b, M.mem b (T.eval ρ) ∧ ∃ e, M.mem e (T.eval ρ) ∧
        ∃ x, M.mem x (T.eval ρ) ∧ ∃ y, M.mem y (T.eval ρ) ∧ ∃ z, M.mem z (T.eval ρ) ∧
          Pc_node_d k (T.eval ρ) (c.eval ρ) a b e ∧ Pc_node_d k (T.eval ρ) (d.eval ρ) x y z ∧
            Po_lex_d (Pc_read_d (F.eval ρ) (h.eval ρ)) a b e x y z := by
    simp only [schema_eval, po_node_s, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      pc_node_sat_l hE, Formula.satisfies_disj_iff, Formula.satisfies_extensionalEq_iff_eq hE, pc_read_sat_l hE]
    rfl
  exact ⟨fun ⟨k, _, hk⟩ => ⟨k, (hs k).mp hk⟩, fun ⟨k, hk⟩ => ⟨k, rd_menu_mem_l k, (hs k).mpr hk⟩⟩

theorem po_step_mono_l {T U : M.Domain} {R S : M.Domain → M.Domain → Prop}
    (ht : M.MemberSubset T U) (hr : ∀ a b, R a b → S a b) {c d} :
    Po_step_d T R c d → Po_step_d U S c d := by
  have leaf {c a} : Pc_leaf_d T c a → Pc_leaf_d U c a := fun ⟨e, he, h⟩ => ⟨e, ht e he, h⟩
  have node {k c a b e} : Pc_node_d k T c a b e → Pc_node_d k U c a b e :=
    fun ⟨t, htt, v, hv, h⟩ => ⟨t, ht t htt, v, ht v hv, h⟩
  rintro (⟨a, ha, b, hb, hc, hd, h⟩ | ⟨t, htt, s, hs, a, ha, b, hb, hc, hd, h⟩ |
    ⟨k, a, ha, b, hb, e, he, x, hx, y, hy, z, hz, hc, hd, h⟩)
  · exact Or.inl ⟨a, ht a ha, b, ht b hb, leaf hc, leaf hd, h⟩
  · exact Or.inr (Or.inl ⟨t, ht t htt, s, ht s hs, a, ht a ha, b, ht b hb, hc, hd, h⟩)
  · refine Or.inr (Or.inr ⟨k, a, ht a ha, b, ht b hb, e, ht e he, x, ht x hx, y, ht y hy, z, ht z hz, node hc, node hd, ?_⟩)
    exact h.elim (fun h => Or.inl (hr _ _ h)) (fun ⟨h, g⟩ => Or.inr ⟨h,
      g.elim (fun h => Or.inl (hr _ _ h)) (fun ⟨h, g⟩ => Or.inr ⟨h, hr _ _ g⟩)⟩)

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Rule

section _merged_1_Certificate
/-! # 比较的内部有限证书与 Σ₁ 定义

每行记录 (高度,左码,右码)，递归比较只读取较低高度。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

structure Po_cert_d (F T : M.Domain) : Prop where
  trans : M.TransitiveSet T
  graph : M.mem F T
  row : ∀ r, M.mem r F → ∃ h, M.mem h T ∧ ∃ c, M.mem c T ∧ ∃ x, M.mem x T ∧
    Rd_triple_d r h c x ∧ KP.N0_d h ∧ Po_step_d T (Pc_read_d F h) c x

set_predicate Po_cert_fields_d / po_cert_m (F T) in M satisfies po_cert_read_l :=
  ⟪Formula.satisfies_isTransitive_iff(T) ∧ F ∈ T ∧ (∀ p ∈ F,
    ∃ h ∈ T, ∃ c ∈ T, ∃ d ∈ T, rd_triple0_sat_l(p, h, c, d) ∧ KP.n0_sat_l(h) ∧ po_step_sat_l(T, F, h, c, d))⟫

theorem po_cert_delta_l {n} (F T : Term n) : (po_cert_m F T).IsDelta0 :=
  .conj (Formula.isTransitive_delta0 _) (.conj (.mem _ _) (.forallMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (rd_triple0_delta_l ..) (.conj (KP.n0_delta_l _) (po_step_delta_l ..))))))))

theorem po_cert_sat_l (hKP : M.Models KP) {n} (ρ : Env M n) (F T : Term n) :
    Formula.satisfies ρ (po_cert_m F T) ↔ Po_cert_d (F.eval ρ) (T.eval ρ) := by
  simp only [po_cert_m, Formula.satisfies_conj_iff, Formula.satisfies_isTransitive_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_forallMem_iff, Formula.satisfies_existsMem_iff,
    rd_triple0_sat_l hKP.1, KP.n0_sat_l hKP.1, po_step_sat_l hKP.1,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.trans, h.graph, h.row⟩⟩

theorem Po_cert_d.at_l {F T h c x : M.Domain} (hf : Po_cert_d F T) (hx : Pc_at_d F h c x) :
    M.mem h T ∧ M.mem c T ∧ M.mem x T ∧ KP.N0_d h ∧ Po_step_d T (Pc_read_d F h) c x := by
  obtain_dep ⟨r, hr, hx⟩ := hx
  obtain_dep ⟨n, hn, d, hd, y, hy, hp, ho, hs⟩ := hf.row r hr
  obtain ⟨rfl, rfl, rfl⟩ := pc_triple_inj_l hp hx
  exact ⟨hn, hd, hy, ho, hs⟩

noncomputable def Po_rank_d (h c x : M.Domain) : Prop := ∃ T F, Po_cert_d F T ∧ Pc_at_d F h c x

noncomputable def po_rank_s : S1_binary 1 where
  matrix := {
    code := closedₛ Formula.existsMem .newest (.conj (po_cert_m .newest (.bound 1))
      (pc_at_m .newest (.bound 4) (.bound 3) (.bound 2)))
    delta0 := deltaₛ .existsMem _ (.conj (po_cert_delta_l ..) (pc_at_delta_l ..)) }

theorem po_rank_sat_l (hKP : M.Models KP) (ρ : Env M 1) (c x : M.Domain) :
    po_rank_s.schema.denote ρ c x ↔ Po_rank_d (ρ.bound 0) c x := by
  rw [S1_binary.sat_l]
  simp only [schema_read, po_rank_s, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, po_cert_sat_l hKP, pc_at_sat_l hKP.1]
  change (∃ T F, M.mem F T ∧ Po_cert_d F T ∧ Pc_at_d F (ρ.bound 0) c x) ↔ _
  exact ⟨fun ⟨T, F, _, hf, hx⟩ => ⟨T, F, hf, hx⟩, fun ⟨T, F, hf, hx⟩ => ⟨T, F, hf.graph, hf, hx⟩⟩

set_predicate Po_rank_syntax_d / po_rank_m (h c x) in M satisfies po_rank_anchor_read_l :=
  ⟪binary_pred_anchor_l[po_rank_s.schema] (constₛ(1,h), c, x, h)⟫

theorem po_rank_formula_l (hKP : M.Models KP) {n} (ρ : Env M n) (h c x : Term n) :
    Formula.satisfies ρ (po_rank_m h c x) ↔ Po_rank_d (h.eval ρ) (c.eval ρ) (x.eval ρ) := by
  rw [po_rank_m, binary_pred_sat_l, po_rank_sat_l hKP]

noncomputable def Po_lt_d (c x : M.Domain) : Prop := ∃ h, Po_rank_d h c x

noncomputable def po_lt_s : S1_binary 0 where
  matrix := {
    code := closedₛ Formula.existsMem .newest (Formula.existsMem (.bound 1)
      (.conj (po_cert_m .newest (.bound 2)) (pc_at_m .newest (.bound 1) (.bound 4) (.bound 3))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (po_cert_delta_l ..) (pc_at_delta_l ..))) }

theorem po_lt_sat_l (hKP : M.Models KP) (ρ : Env M 0) (c x : M.Domain) :
    po_lt_s.schema.denote ρ c x ↔ Po_lt_d c x := by
  rw [S1_binary.sat_l]
  simp only [schema_read, po_lt_s, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, po_cert_sat_l hKP, pc_at_sat_l hKP.1]
  change (∃ T h, M.mem h T ∧ ∃ F, M.mem F T ∧ Po_cert_d F T ∧ Pc_at_d F h c x) ↔ _
  exact ⟨fun ⟨T, h, _, F, _, hf, hx⟩ => ⟨h, T, F, hf, hx⟩,
    fun ⟨h, T, F, hf, hx⟩ => ⟨T, h, (hf.at_l hx).1, F, hf.graph, hf, hx⟩⟩

set_predicate Po_lt_syntax_d / po_lt_m (c x) in M satisfies po_lt_anchor_read_l :=
  ⟪binary_pred_anchor_l[po_lt_s.schema] (rowₛ[], c, x, c)⟫

theorem po_lt_formula_l (hKP : M.Models KP) {n} (ρ : Env M n) (c x : Term n) :
    Formula.satisfies ρ (po_lt_m c x) ↔ Po_lt_d (c.eval ρ) (x.eval ρ) := by
  rw [po_lt_m, binary_pred_sat_l, po_lt_sat_l hKP]

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Certificate

import YesMetaZFC.SetTheory.InnerModel.ProofCode.Construction
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.SetTheory.InnerModel.ProofCode.Coverage

section _merged_0_WellFormed
/-! # 独立于求值的内部码合法性

语法历史只保存 (高度,码)，检查序数参数及较低高度的子码；不查询 J 层值。
合法码的求值总性随后由内部高度归纳证明。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate Ps_read_d / ps_read_m (F h c) in M :=
  ⟪∃ n ∈ h, rd_entry0_sat_l(n, c, F)⟫

theorem ps_read_delta_l {n} (F h c : Term n) : (ps_read_m F h c).IsDelta0 := .existsMem _ (rd_entry0_delta_l ..)

noncomputable def Ps_step_d (T F h c : M.Domain) : Prop :=
  (∃ a, M.mem a T ∧ Pc_leaf_d T c a ∧ M.IsOrdinal a) ∨
    ∃ k a, M.mem a T ∧ ∃ b, M.mem b T ∧ ∃ d, M.mem d T ∧
      Pc_node_d k T c a b d ∧ Ps_read_d F h a ∧ Ps_read_d F h b ∧ Ps_read_d F h d

variable (hKP : M.Models KP) in
set_predicate Ps_step_menu_d / ps_step_m (T F h c) in M using hKP, hKP.1 satisfies ps_step_read_l :=
  ⟪(∃ a ∈ T, pc_leaf_sat_l(T, c, a) ∧ KP.ord0_sat_l(a)) ∨
    (⋁ˡ k ∈ rd_menu_l, ∃ a ∈ T, ∃ b ∈ T, ∃ d ∈ T, pc_node_sat_l[k] (T, c, a, b, d) ∧
      Ps_read_d(F, h, a) ∧ Ps_read_d(F, h, b) ∧ Ps_read_d(F, h, d))⟫

theorem ps_step_delta_l {n} (T F h c : Term n) : (ps_step_m T F h c).IsDelta0 :=
  .disj (.existsMem _ (.conj (pc_leaf_delta_l ..) (KP.ord0_delta_l _)))
    (rd_any_delta_l _ _ (fun _ => .existsMem _ (.existsMem _ (.existsMem _ (.conj (pc_node_delta_l ..)
      (.conj (ps_read_delta_l ..) (.conj (ps_read_delta_l ..) (ps_read_delta_l ..))))))))

theorem ps_step_sat_l (hKP : M.Models KP) {n} (ρ : Env M n) (T F h c : Term n) :
    Formula.satisfies ρ (ps_step_m T F h c) ↔ Ps_step_d (T.eval ρ) (F.eval ρ) (h.eval ρ) (c.eval ρ) := by
  rw [ps_step_read_l hKP, Ps_step_menu_d, Ps_step_d]
  exact or_congr Iff.rfl ⟨fun ⟨k, _, h⟩ => ⟨k, h⟩, fun ⟨k, h⟩ => ⟨k, rd_menu_mem_l k, h⟩⟩

structure Ps_cert_d (F T : M.Domain) : Prop where
  trans : M.TransitiveSet T
  graph : M.mem F T
  row : ∀ r, M.mem r F → ∃ h, M.mem h T ∧ ∃ c, M.mem c T ∧
    KPair_d M r h c ∧ KP.N0_d h ∧ Ps_step_d T F h c

set_predicate Ps_cert_fields_d / ps_cert_m (F T) in M satisfies ps_cert_read_l :=
  ⟪Formula.satisfies_isTransitive_iff(T) ∧ F ∈ T ∧ (∀ p ∈ F,
    ∃ h ∈ T, ∃ c ∈ T, kpair0_sat_l(p, h, c) ∧ KP.n0_sat_l(h) ∧ ps_step_sat_l(T, F, h, c))⟫

theorem ps_cert_delta_l {n} (F T : Term n) : (ps_cert_m F T).IsDelta0 :=
  .conj (Formula.isTransitive_delta0 _) (.conj (.mem _ _) (.forallMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.conj (KP.n0_delta_l _) (ps_step_delta_l ..)))))))

theorem ps_cert_sat_l (hKP : M.Models KP) {n} (ρ : Env M n) (F T : Term n) :
    Formula.satisfies ρ (ps_cert_m F T) ↔ Ps_cert_d (F.eval ρ) (T.eval ρ) := by
  simp only [ps_cert_m, Formula.satisfies_conj_iff, Formula.satisfies_isTransitive_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_forallMem_iff, Formula.satisfies_existsMem_iff,
    kpair0_sat_l hKP.1, KP.n0_sat_l hKP.1, ps_step_sat_l hKP, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.trans, h.graph, h.row⟩⟩

theorem Ps_cert_d.at_l {F T h c : M.Domain} (hf : Ps_cert_d F T) (hc : Rd_entry_d h c F) :
    M.mem h T ∧ M.mem c T ∧ KP.N0_d h ∧ Ps_step_d T F h c := by
  obtain_dep ⟨r, hr, hrf⟩ := hc
  obtain_dep ⟨n, hn, d, hd, hp, ho, hs⟩ := hf.row r hrf
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp hr
  exact ⟨hn, hd, ho, hs⟩

noncomputable def Ps_rank_d (h c : M.Domain) : Prop := ∃ T F, Ps_cert_d F T ∧ Rd_entry_d h c F
noncomputable def Ps_valid_d (c : M.Domain) : Prop := ∃ h, Ps_rank_d h c

noncomputable def ps_rank_s : S1_binary 0 where
  matrix := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] Formula.existsMem .newest (.conj (ps_cert_m .newest (.bound 1)) (rd_entry0_m (.bound 3) (.bound 2) .newest))
    delta0 := deltaₛ .existsMem _ (.conj (ps_cert_delta_l ..) (rd_entry0_delta_l ..)) }

theorem ps_rank_sat_l (hKP : M.Models KP) (ρ : Env M 0) (h c : M.Domain) :
    ps_rank_s.schema.denote ρ h c ↔ Ps_rank_d h c := by
  rw [S1_binary.sat_l]
  simp only [schema_read, ps_rank_s, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, ps_cert_sat_l hKP, rd_entry0_sat_l hKP.1]
  change (∃ T F, M.mem F T ∧ Ps_cert_d F T ∧ Rd_entry_d h c F) ↔ _
  exact ⟨fun ⟨T, F, _, hf, hc⟩ => ⟨T, F, hf, hc⟩, fun ⟨T, F, hf, hc⟩ => ⟨T, F, hf.graph, hf, hc⟩⟩

set_predicate Ps_rank_syntax_d / ps_rank_m (h c) in M satisfies ps_rank_anchor_read_l :=
  ⟪binary_pred_anchor_l[ps_rank_s.schema] (rowₛ[], h, c, h)⟫
theorem ps_rank_formula_l (hKP : M.Models KP) {n} (ρ : Env M n) (h c : Term n) :
    Formula.satisfies ρ (ps_rank_m h c) ↔ Ps_rank_d (h.eval ρ) (c.eval ρ) := by
  rw [ps_rank_m, binary_pred_sat_l, ps_rank_sat_l hKP]

theorem ps_eval_total_l (hM : M.Models KPi) {c : M.Domain} (hc : Ps_valid_d c) : ∃ x, Pc_eval_d c x := by
  obtain_dep ⟨h, hc⟩ := hc
  obtain_dep ⟨hKP, hi⟩ := KPi.models_iff_l.mp hM
  let ψ : UnarySchema 0 := {
    code := closedₛ[⟨ps_rank_m_freeClosed _ _ rfl rfl, pc_eval_m_freeClosed _ _ rfl rfl⟩]
      .forallE (.imp (ps_rank_m (.bound 1) .newest) (.existsE (pc_eval_m (.bound 1) .newest))) }
  have hψ n : ψ.denote (jh_env_l h) n ↔ ∀ c, Ps_rank_d n c → ∃ x, Pc_eval_d c x := by
    simp only [schema_eval, ψ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      ps_rank_formula_l hKP, Formula.satisfies_exists_iff, pc_eval_formula_l hKP]
    rfl
  apply (hψ h).mp (hi ψ (jh_env_l h) ?_ h) c hc
  intro n ih
  apply (hψ n).mpr
  rintro c ⟨T, F, hf, hc⟩
  have child {d} (hd : Ps_read_d F n d) : ∃ x, Pc_eval_d d x :=
    hd.elim fun m hm => (hψ m).mp (ih m hm.1) d ⟨T, F, hf, hm.2⟩
  rcases (hf.at_l hc).2.2.2 with ⟨a, _, hc, ha⟩ | ⟨k, a, _, b, _, d, _, hc, ha, hb, hd⟩
  · obtain_dep ⟨x, hx⟩ := jh_value_exists_l hM a
    exact ⟨x, pc_leaf_value_l hM hc ha hx⟩
  · obtain_dep ⟨u, hu⟩ := child ha
    obtain_dep ⟨v, hv⟩ := child hb
    obtain_dep ⟨w, hw⟩ := child hd
    obtain_dep ⟨x, hx⟩ := rd_fun_exists_l hKP k u v w
    exact ⟨x, pc_node_value_l hM hc hu hv hw hx⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_WellFormed

section _merged_1_Erasure
/-! # 擦除值列与合法码的精确求值域 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

/-- 给已有传递集合加入一张坐标落在其中的对表，只需有限次并集。 -/
private theorem pc_table_cover_l (hKP : M.Models KP) {U D : M.Domain} (hu : M.TransitiveSet U)
    (hd : ∀ r, M.mem r D → ∃ a, M.mem a U ∧ ∃ b, M.mem b U ∧ KPair_d M r a b) :
    ∃ T, M.TransitiveSet T ∧ M.MemberSubset U T ∧ M.mem D T := by
  obtain_dep ⟨V, hv⟩ := KP.exists_union hKP D
  obtain_dep ⟨W, hw⟩ := KP.exists_unionOfTwo hKP U D
  obtain_dep ⟨X, hx⟩ := KP.exists_unionOfTwo hKP W V
  obtain_dep ⟨T, ht⟩ := KP.exists_insert hKP X D
  have hi z : M.mem z T ↔ ((M.mem z U ∨ M.mem z D) ∨ M.mem z V) ∨ z = D := by rw [ht z, hx z, hw z]
  refine ⟨T, fun z hz t htz => ?_, fun z hz => (hi z).mpr (Or.inl (Or.inl (Or.inl hz))), (ht D).mpr (Or.inr rfl)⟩
  apply (hi t).mpr
  rcases (hi z).mp hz with ((hz | hz) | hz) | rfl
  · exact Or.inl (Or.inl (Or.inl (hu z hz t htz)))
  · exact Or.inl (Or.inr ((hv t).mpr ⟨z, hz, htz⟩))
  · obtain_dep ⟨r, hr, hz⟩ := (hv z).mp hz
    obtain_dep ⟨a, ha, b, hb, hp⟩ := hd r hr
    exact Or.inl (Or.inl (Or.inl (((kpair_union_l M hp t).mp ⟨z, hz, htz⟩).elim
      (fun he => he.symm ▸ ha) (fun he => he.symm ▸ hb))))
  · exact Or.inl (Or.inl (Or.inr htz))

theorem pc_eval_valid_l (hKP : M.Models KP) {c x : M.Domain} (hx : Pc_eval_d c x) : Ps_valid_d c := by
  obtain_dep ⟨h, U, F, hf, hc⟩ := hx
  let ρ : Env M 1 := rd_seed_env_l U
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] Formula.existsMem (.bound 2) (Formula.existsMem (.bound 3) (Formula.existsMem (.bound 4)
      (.conj (rd_triple0_m (.bound 4) (.bound 2) (.bound 1) .newest) (kpair0_m (.bound 3) (.bound 2) (.bound 1)))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_triple0_delta_l ..) (kpair0_delta_l ..)))) }
  have hφ r p : φ.toBinarySchema.denote ρ r p ↔ ∃ n, M.mem n U ∧ ∃ d, M.mem d U ∧ ∃ y, M.mem y U ∧
      Rd_triple_d r n d y ∧ KPair_d M p n d := by
    simp only [schema_eval, φ, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      rd_triple0_sat_l hKP.1, kpair0_sat_l hKP.1]; rfl
  obtain ⟨D, hD⟩ := KP.d0_image_l hKP φ ρ F (by
    intro r hr
    obtain_dep ⟨n, hn, d, hd, y, hy, hp, _⟩ := hf.row r hr
    obtain_dep ⟨p, hc⟩ := (kp_pair_l hKP).total n d
    exact ⟨p, (hφ r p).mpr ⟨n, hn, d, hd, y, hy, hp, hc⟩⟩) (by
    intro r _ p q hp hq
    obtain_dep ⟨n, _, d, _, y, _, hr, hp⟩ := (hφ r p).mp hp
    obtain_dep ⟨m, _, e, _, z, _, hs, hq⟩ := (hφ r q).mp hq
    obtain ⟨rfl, rfl, rfl⟩ := pc_triple_inj_l hr hs
    exact kpair_unique_l M hKP.1 hp hq)
  have entry n d : Rd_entry_d n d D ↔ ∃ y, Pc_at_d F n d y := by
    constructor
    · rintro ⟨p, hp, hpd⟩
      obtain_dep ⟨r, hr, hg⟩ := (hD p).mp hpd
      obtain_dep ⟨m, _, e, _, y, _, hs, hg⟩ := (hφ r p).mp hg
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hg hp
      exact ⟨y, r, hr, hs⟩
    · rintro ⟨y, r, hr, hp⟩
      obtain_dep ⟨p, hg⟩ := (kp_pair_l hKP).total n d
      have hb := hf.at_l ⟨r, hr, hp⟩
      exact ⟨p, hg, (hD p).mpr ⟨r, hr, (hφ r p).mpr ⟨n, hb.1, d, hb.2.1, y, hb.2.2.1, hp, hg⟩⟩⟩
  obtain_dep ⟨T, ht, ui, hDT⟩ := pc_table_cover_l hKP hf.trans (by
    intro p hp
    obtain_dep ⟨r, _, h⟩ := (hD p).mp hp
    obtain_dep ⟨n, hn, d, hd, _, _, _, hp⟩ := (hφ r p).mp h
    exact ⟨n, hn, d, hd, hp⟩)
  have read {n d y} (h : Pc_read_d F n d y) : Ps_read_d D n d :=
    h.elim fun m hm => ⟨m, hm.1, (entry m d).mpr ⟨y, hm.2⟩⟩
  have cert : Ps_cert_d D T := by
    refine ⟨ht, hDT, fun p hp => ?_⟩
    obtain_dep ⟨r, hr, hg⟩ := (hD p).mp hp
    obtain_dep ⟨n, hn, d, hd, y, _, hs, hp⟩ := (hφ r p).mp hg
    have hh := hf.at_l ⟨r, hr, hs⟩
    refine_pack ⟨n, ui n hn, d, ui d hd, hp, hh.2.2.2.1, ?_⟩
    rcases hh.2.2.2.2 with ⟨a, ha, ⟨e, he, hz, hc⟩, ho, _⟩ |
      ⟨k, a, ha, b, hb, c, hc, u, _, v, _, w, _, ⟨tag, htag, q, hq, ho, hargs, hcode⟩, h1, h2, h3, _⟩
    · exact Or.inl ⟨a, ui a ha, ⟨e, ui e he, hz, hc⟩, ho⟩
    · exact Or.inr ⟨k, a, ui a ha, b, ui b hb, c, ui c hc,
        ⟨tag, ui tag htag, q, ui q hq, ho, hargs, hcode⟩, read h1, read h2, read h3⟩
  exact ⟨h, T, D, cert, (entry h c).mpr ⟨x, hc⟩⟩

theorem ps_valid_iff_l (hM : M.Models KPi) (c : M.Domain) : Ps_valid_d c ↔ ∃ x, Pc_eval_d c x :=
  ⟨ps_eval_total_l hM, fun ⟨_, h⟩ => pc_eval_valid_l (KPi.models_iff_l.mp hM).1 h⟩

theorem pc_valid_cover_l (hM : M.Models KPi) (x : M.Domain) :
    L_d x ↔ ∃ c, Ps_valid_d c ∧ Pc_eval_d c x := by
  refine ⟨fun hx => ?_, fun ⟨_, _, hx⟩ => pc_eval_in_l_l hM hx⟩
  obtain_dep ⟨c, hc⟩ := (pc_coded_iff_l hM x).mpr hx
  exact ⟨c, pc_eval_valid_l (KPi.models_iff_l.mp hM).1 hc, hc⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Erasure

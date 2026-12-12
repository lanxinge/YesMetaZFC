import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStep

/-! # 带谓词的最小 rudimentary 闭包

对内部自然数递归。在第 n 步，把初始集及此前各步的并同时按有限基和
交谓词运算扩张一次。取内部 ω 处的值，得到实际的最小闭包及其 Σ₁ 定义。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

private def ra_env_l (A U : M.Domain) : Env M 2 :=
  ⟨Fin.cases A (fun _ => U), fun _ => U⟩

private noncomputable def ra_iter_op_s : S1_binary 2 where
  matrix := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]]
      Formula.existsMem .newest (Formula.existsMem (.bound 1) (Formula.existsMem (.bound 2)
        (Formula.existsMem (.bound 3)
          (.conj (rd_graph_m .range (.bound 6) (.bound 6) (.bound 6) (.bound 3))
            (.conj (rd_graph_m .union (.bound 3) (.bound 3) (.bound 3) (.bound 2))
              (.conj (join0_m (.bound 1) (.bound 8) (.bound 2))
                (.conj (rd_step_m (.bound 1) .newest)
                  (ra_extend_m (.bound 7) (.bound 1) .newest (.bound 5)))))))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (rd_graph_delta_l ..) (.conj (rd_graph_delta_l ..) (.conj (join0_delta_l ..)
        (.conj (rd_step_delta_l ..) (ra_extend_delta_l ..)))))))) }

private theorem ra_iter_op_sat_l (K : M.Models KP) (A U F Y : M.Domain) :
    ra_iter_op_s.schema.denote (ra_env_l A U) F Y ↔ ∃ R W H,
      Rd_fun_d .range F F F R ∧ Rd_fun_d .union R R R W ∧ M.IsUnionOfTwo H U W ∧ Ra_step_d A H Y := by
  rw [S1_binary.sat_l]
  simp only [schema_read, ra_iter_op_s, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    rd_graph_sat_l K, join0_sat_l, rd_step_sat_l K, ra_extend_sat_l]
  change (∃ T R, M.mem R T ∧ ∃ W, M.mem W T ∧ ∃ H, M.mem H T ∧ ∃ V, M.mem V T ∧
    Rd_fun_d .range F F F R ∧ Rd_fun_d .union R R R W ∧ M.IsUnionOfTwo H U W ∧
    Rd_step_d H V ∧ Ra_extend_d A H V Y) ↔ _
  constructor
  · rintro ⟨_, R, _, W, _, H, _, V, _, hr, hw, hh, hv, hy⟩
    exact ⟨R, W, H, hr, hw, hh, (ra_step_iff_l K hv).mp hy⟩
  · rintro ⟨R, W, H, hr, hw, hh, hy⟩
    obtain ⟨V, hv⟩ := rd_step_exists_l K H
    obtain ⟨T, ht⟩ := kp_finite_cover_l K [R, W, H, V]
    exact_pack ⟨T, R, (ht R (by simp)).2, W, (ht W (by simp)).2, H,
      (ht H (by simp)).2, V, (ht V (by simp)).2, hr, hw, hh, hv, (ra_step_iff_l K hv).mpr hy⟩

private theorem ra_iter_total_l (K : M.Models KP) (A U F : M.Domain) :
    ∃ Y, ra_iter_op_s.schema.denote (ra_env_l A U) F Y := by
  obtain ⟨R, hr⟩ := rd_fun_exists_l K .range F F F
  obtain ⟨W, hw⟩ := rd_fun_exists_l K .union R R R
  obtain ⟨H, hh⟩ := KP.exists_unionOfTwo K U W
  obtain ⟨V, hv⟩ := rd_step_exists_l K H
  obtain ⟨Y, hy⟩ := ra_extend_exists_l K A H V
  exact ⟨Y, (ra_iter_op_sat_l K A U F Y).mpr ⟨R, W, H, hr, hw, hh, (ra_step_iff_l K hv).mp hy⟩⟩

private theorem ra_iter_det_l (K : M.Models KP) (A U F Y Z : M.Domain)
    (hy : ra_iter_op_s.schema.denote (ra_env_l A U) F Y)
    (hz : ra_iter_op_s.schema.denote (ra_env_l A U) F Z) : Y = Z := by
  obtain_dep ⟨R, W, H, hr, hw, hh, hy⟩ := (ra_iter_op_sat_l K A U F Y).mp hy
  obtain_dep ⟨R', W', H', hr', hw', hh', hz⟩ := (ra_iter_op_sat_l K A U F Z).mp hz
  have er := rd_fun_unique_l K.1 hr hr'; subst R'
  have ew := rd_fun_unique_l K.1 hw hw'; subst W'
  have eh := K.1.eq_of_same_members H H' (fun t => (hh t).trans (hh' t).symm); subst H'
  exact K.1.eq_of_same_members Y Z (fun t => (hy t).trans (hz t).symm)

private noncomputable def Ra_iter_d (A U a Y : M.Domain) : Prop :=
  Rc_value_d ra_iter_op_s (ra_env_l A U) a Y

private noncomputable def ra_iter_m {n} (A U a Y : Term n) : Formula 1 n :=
  binary_pred_m (rc_value_s ra_iter_op_s).schema (Fin.cases A (fun _ => U)) a Y

@[simp] private theorem ra_iter_closed_l {n} (A U a Y : Term n)
    (hA : A.freeSupport = []) (hU : U.freeSupport = []) (ha : a.freeSupport = [])
    (hY : Y.freeSupport = []) : (ra_iter_m A U a Y).FreeClosed :=
  binary_pred_closed_l _ _ _ _ (Fin.cases hA (fun _ => hU)) ha hY

private theorem ra_iter_sat_l (K : Extensional M) {n} (ρ : Env M n) (A U a Y : Term n) :
    Formula.satisfies ρ (ra_iter_m A U a Y) ↔ Ra_iter_d (A.eval ρ) (U.eval ρ) (a.eval ρ) (Y.eval ρ) := by
  rw [ra_iter_m, binary_pred_anchor_l _ _ _ _ _ U, rc_value_sat_l K]
  have he : (fun i => (Fin.cases A (fun _ : Fin 1 => U) i : Term n).eval ρ) =
      Fin.cases (A.eval ρ) (fun _ : Fin 1 => U.eval ρ) := funext (Fin.cases rfl (fun _ => rfl))
  simp only [he, Ra_iter_d, ra_env_l]

private theorem ra_iter_exists_l (K : M.Models KPi) (A U a : M.Domain) : ∃ Y, Ra_iter_d A U a Y := by
  balance [rc_value_exists_l, ra_iter_total_l, (KPi.models_iff_l.mp K).1, ra_iter_det_l]

private theorem ra_iter_unique_l (K : M.Models KPi) {A U a Y Z : M.Domain}
    (hy : Ra_iter_d A U a Y) (hz : Ra_iter_d A U a Z) : Y = Z :=
  rc_value_unique_l K _ _ (ra_iter_det_l (KPi.models_iff_l.mp K).1 A U) hy hz

private theorem ra_iter_equation_l (K : M.Models KPi) {A U a Y : M.Domain} (hy : Ra_iter_d A U a Y) :
    ∃ H, Ra_step_d A H Y ∧ ∀ t, M.mem t H ↔ M.mem t U ∨ ∃ b, M.mem b a ∧ ∃ V, Ra_iter_d A U b V ∧ M.mem t V := by
  let h := (KPi.models_iff_l.mp K).1
  obtain_dep ⟨F, _, hs, hf⟩ := rc_value_equation_l K ra_iter_op_s (ra_env_l A U) (ra_iter_det_l h A U) hy
  obtain_dep ⟨R, W, H, hr, hw, hh, hy⟩ := (ra_iter_op_sat_l h A U F Y).mp hs
  refine ⟨H, hy, fun t => (hh t).trans (or_congr_right ?_)⟩
  rw [hw t]
  change (∃ V, M.mem V R ∧ M.mem t V) ↔ _
  constructor
  · rintro ⟨V, hv, ht⟩
    obtain ⟨b, hb⟩ := (hr V).mp hv
    exact ⟨b, ((hf b V).mp hb).1, V, ((hf b V).mp hb).2, ht⟩
  · rintro ⟨b, hb, V, hv, ht⟩
    exact ⟨V, (hr V).mpr ⟨b, (hf b V).mpr ⟨hb, hv⟩⟩, ht⟩

def Ra_closed_d (A D : M.Domain) : Prop :=
  Rd_closed_d D ∧ ∀ x, M.mem x D → ∀ y, Ra_cut_d A x y → M.mem y D

private theorem ra_iter_preserve_l (K : M.Models KPi) {A U a Y : M.Domain} (hy : Ra_iter_d A U a Y) :
    M.TransitiveSet U → M.TransitiveSet Y := by
  obtain_dep ⟨h, hi⟩ := KPi.models_iff_l.mp K
  let φ : UnarySchema 2 := { code := closedₛ .forallE (.imp
    (ra_iter_m (.bound 2) (.bound 3) (.bound 1) .newest) (Formula.isTransitive .newest)) }
  have hφ b : φ.denote (ra_env_l A U) b ↔ ∀ V, Ra_iter_d A U b V → M.TransitiveSet V := by
    simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      ra_iter_sat_l h.1, Formula.satisfies_isTransitive_iff]; rfl
  intro hu
  apply (hφ a).mp (hi φ (ra_env_l A U) ?_ a) Y hy
  intro b ih
  apply (hφ b).mpr
  intro V hv
  obtain_dep ⟨H, hs, hh⟩ := ra_iter_equation_l K hv
  apply ra_step_trans_l h ?_ hs
  intro t ht z hz
  apply (hh z).mpr
  exact ((hh t).mp ht).elim (fun ht => Or.inl (hu t ht z hz)) (fun ⟨c, hc, W, hw, ht⟩ =>
    Or.inr ⟨c, hc, W, hw, (hφ c).mp (ih c hc) W hw t ht z hz⟩)

private theorem ra_iter_le_l (K : M.Models KPi) {A U a Y D : M.Domain}
    (hd : Ra_closed_d A D) (hu : M.MemberSubset U D) (hy : Ra_iter_d A U a Y) : M.MemberSubset Y D := by
  obtain_dep ⟨h, hi⟩ := KPi.models_iff_l.mp K
  let ρ := (ra_env_l A U).push D
  let φ : UnarySchema 3 := { code := closedₛ .forallE (.imp (ra_iter_m (.bound 3) (.bound 4) (.bound 1) .newest)
    (Formula.subset .newest (.bound 2))) }
  have hφ b : φ.denote ρ b ↔ ∀ V, Ra_iter_d A U b V → M.MemberSubset V D := by
    simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      ra_iter_sat_l h.1, Formula.satisfies_subset_iff]; rfl
  apply (hφ a).mp (hi φ ρ ?_ a) Y hy
  intro b ih
  apply (hφ b).mpr
  intro V hv t ht
  obtain_dep ⟨H, hs, hh⟩ := ra_iter_equation_l K hv
  have inc : M.MemberSubset H D := fun t ht => ((hh t).mp ht).elim (hu t)
    (fun ⟨c, hc, W, hw, ht⟩ => (hφ c).mp (ih c hc) W hw t ht)
  rcases (hs t).mp ht with ht | ⟨k, x, y, z, hx, hy, hz, ht⟩ | ⟨x, hx, ht⟩
  · exact inc t ht
  · balance [hd.1, inc]
  · balance [hd.2, inc]

def Ra_closure_d (A U C : M.Domain) : Prop := ∃ ω, Omega0_d ω ∧ Ra_iter_d A U ω C

noncomputable def ra_closure_s : S1_binary 1 where
  matrix := {
    code := closedₛ[by
      simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]
      exact S1_binary.matrix_closed_l _ _ _ _ _ (Fin.cases rfl (fun _ => rfl)) rfl rfl rfl]
      Formula.existsMem .newest
      (.conj (omega0_m .newest) ((rc_value_s ra_iter_op_s).matrix_m
        (Fin.cases (.bound 4) (fun _ => .bound 3)) .newest (.bound 2) (.bound 1)))
    delta0 := deltaₛ .existsMem _ (.conj (omega0_delta_l _) ((rc_value_s ra_iter_op_s).matrix.delta0.bind_l _)) }

theorem ra_closure_sat_l (h : Extensional M) (ρ : Env M 1) (U C : M.Domain) :
    ra_closure_s.schema.denote ρ U C ↔ Ra_closure_d (ρ.bound 0) U C := by
  rw [S1_binary.sat_l]
  simp only [schema_read, ra_closure_s, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    omega0_sat_l h]
  have hc (η : Env M 5) := rc_matrix_anchor_sat_l h ra_iter_op_s η
    (Fin.cases (.bound 4) (fun _ => .bound 3)) .newest (.bound 2) (.bound 1) (.bound 3)
  simp only [hc]
  have he (T w : M.Domain) :
      (fun i => (Fin.cases (.bound 4) (fun _ : Fin 1 => .bound 3) i : Term 5).eval
        ((((ρ.push U).push C).push T).push w)) = (ra_env_l (ρ.bound 0) U).bound :=
    funext (Fin.cases rfl (fun _ => rfl))
  simp only [he]
  change (∃ T ω, M.mem ω T ∧ Omega0_d ω ∧
    ∃ B F, Rc_cert_d ra_iter_op_s (ra_env_l (ρ.bound 0) U) B F T ∧ M.mem ω B ∧ Rd_entry_d ω C F) ↔ _
  exact ⟨fun ⟨T, ω, _, hw, B, F, hf, hb, hy⟩ => ⟨ω, hw, T, B, F, hf, hb, hy⟩,
    fun ⟨ω, hw, T, B, F, hf, hb, hy⟩ => ⟨T, ω, hf.trans B hf.domain ω hb, hw, B, F, hf, hb, hy⟩⟩

theorem ra_closure_exists_l (K : M.Models KPi) (A U : M.Domain) : ∃ C, Ra_closure_d A U C := by
  obtain ⟨ω, hw⟩ := omega0_exists_l K
  obtain ⟨C, hc⟩ := ra_iter_exists_l K A U ω
  exact ⟨C, ω, hw, hc⟩

theorem ra_closure_trans_l (K : M.Models KPi) {A U C : M.Domain} (hu : M.TransitiveSet U)
    (hc : Ra_closure_d A U C) : M.TransitiveSet C :=
  hc.elim (fun _ h => ra_iter_preserve_l K h.2 hu)

theorem ra_closure_spec_l (K : M.Models KPi) {A U C : M.Domain} (hc : Ra_closure_d A U C) :
    Ra_closed_d A C ∧ M.MemberSubset U C ∧
      ∀ D, Ra_closed_d A D → M.MemberSubset U D → M.MemberSubset C D := by
  let h := (KPi.models_iff_l.mp K).1
  obtain_dep ⟨ω, hw, hc⟩ := hc
  obtain_dep ⟨H, hs, hh⟩ := ra_iter_equation_l K hc
  have part t (ht : M.mem t H) : ∃ n, M.mem n ω ∧ ∃ X, Ra_iter_d A U n X ∧ M.mem t X := by
    rcases (hh t).mp ht with ht | ht
    · obtain_dep ⟨e, _, he⟩ := hw.1.1
      obtain ⟨X, hx⟩ := ra_iter_exists_l K A U e
      obtain_dep ⟨W, hW, hw⟩ := ra_iter_equation_l K hx
      exact ⟨e, he, X, hx, (hW t).mpr (Or.inl ((hw t).mpr (Or.inl ht)))⟩
    · exact ht
  have mono {n m X Y : M.Domain} (hnm : M.MemberSubset n m)
      (hx : Ra_iter_d A U n X) (hy : Ra_iter_d A U m Y) : M.MemberSubset X Y := by
    obtain_dep ⟨D, hd, hD⟩ := ra_iter_equation_l K hx
    obtain_dep ⟨E, he, hE⟩ := ra_iter_equation_l K hy
    exact ra_step_mono_l (fun t ht => (hE t).mpr (((hD t).mp ht).imp_right
      (fun ⟨b, hb, V, hv, ht⟩ => ⟨b, hnm b hb, V, hv, ht⟩))) hd he
  have merge {n m X Y : M.Domain} (hn : M.mem n ω) (hm : M.mem m ω)
      (hx : Ra_iter_d A U n X) (hy : Ra_iter_d A U m Y) :
      ∃ i, M.mem i ω ∧ ∃ Z, Ra_iter_d A U i Z ∧ M.MemberSubset X Z ∧ M.MemberSubset Y Z := by
    have on := KPi.n0_ordinal_l K (hw.2 n hn)
    have om := KPi.n0_ordinal_l K (hw.2 m hm)
    rcases KP.ordinal_trichotomy_l h on om with rfl | hnm | hmn
    · exact ⟨n, hn, X, hx, fun _ ht => ht, ra_iter_unique_l K hy hx ▸ (fun _ ht => ht)⟩
    · exact ⟨m, hm, Y, hy, mono (om.transitive n hnm) hx hy, fun _ ht => ht⟩
    · exact ⟨n, hn, X, hx, fun _ ht => ht, mono (on.transitive m hmn) hy hx⟩
  have advance {i X : M.Domain} (hi : M.mem i ω) (hx : Ra_iter_d A U i X) :
      ∃ s S V, M.mem s ω ∧ Ra_iter_d A U s S ∧ Ra_step_d A V S ∧ M.MemberSubset X V := by
    obtain_dep ⟨s, hs, hsω⟩ := hw.1.2 i hi
    obtain ⟨S, hS⟩ := ra_iter_exists_l K A U s
    obtain_dep ⟨V, hv, hV⟩ := ra_iter_equation_l K hS
    exact ⟨s, S, V, hsω, hS, hv, fun t ht => (hV t).mpr (Or.inr ⟨i, hs.predecessor_mem, X, hx, ht⟩)⟩
  have closed : Ra_closed_d A H := by
    constructor
    · intro k a b c ha hb hc t ht
      obtain_dep ⟨i, hi, X, hx, ha⟩ := part a ha
      obtain_dep ⟨j, hj, Y, hy, hb⟩ := part b hb
      obtain_dep ⟨l, hl, Z, hz, hc⟩ := part c hc
      obtain_dep ⟨n, hn, D, hd, hXD, hYD⟩ := merge hi hj hx hy
      obtain_dep ⟨m, hm, W, hW, hDW, hZW⟩ := merge hn hl hd hz
      obtain_dep ⟨s, S, V, hsω, hS, hV, hWV⟩ := advance hm hW
      exact (hh t).mpr (Or.inr ⟨s, hsω, S, hS, (hV t).mpr (Or.inr (Or.inl
        ⟨k, a, b, c, hWV a (hDW a (hXD a ha)), hWV b (hDW b (hYD b hb)), hWV c (hZW c hc), ht⟩))⟩)
    · intro x hx y hy
      obtain_dep ⟨i, hi, X, hX, hx⟩ := part x hx
      obtain_dep ⟨s, S, V, hsω, hS, hV, hXV⟩ := advance hi hX
      exact (hh y).mpr (Or.inr ⟨s, hsω, S, hS, (hV y).mpr (Or.inr (Or.inr ⟨x, hXV x hx, hy⟩))⟩)
  have e : C = H := h.1.eq_of_same_members C H (fun t => (hs t).trans
    ⟨fun ht => ht.elim id (fun ht => ht.elim (fun ⟨k, a, b, c, ha, hb, hc, ht⟩ =>
      closed.1 k a b c ha hb hc t ht) (fun ⟨x, hx, ht⟩ => closed.2 x hx t ht)), Or.inl⟩)
  subst C
  exact ⟨closed, fun t ht => (hh t).mpr (Or.inl ht), fun D hd hu => ra_iter_le_l K hd hu hc⟩

theorem ra_closure_unique_l (K : M.Models KPi) {A U C D : M.Domain}
    (hc : Ra_closure_d A U C) (hd : Ra_closure_d A U D) : C = D := by
  have hc := ra_closure_spec_l K hc
  have hd := ra_closure_spec_l K hd
  exact (KPi.models_iff_l.mp K).1.1.eq_of_same_members C D (fun t =>
    ⟨hc.2.2 D hd.1 hd.2.1 t, hd.2.2 C hc.1 hc.2.1 t⟩)

end YesMetaZFC.SetTheory.InnerModel

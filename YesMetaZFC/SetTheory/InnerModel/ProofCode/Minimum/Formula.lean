import YesMetaZFC.SetTheory.InnerModel.ProofCode.Initial.EvaluationTable

section _merged_0_Representative
/-! # 每个 J 内对象的唯一最小码名

从任一码名开始，在它的精确初段加上自身后建立完整求值表，分离同值纤维，
再取码序最小元。候选最小元之前的任何同值码都在这张表内，因此所得最小性是全局的。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def Pm_min_d (v x : M.Domain) : Prop := Pn_eval_d v x ∧ ∀ u, Pn_eval_d u x → ¬ Pn_lt_d u v
theorem Pm_min_d.valid_l {v x : M.Domain} (hx : Pm_min_d v x) : Pn_valid_d v := pn_eval_domain_l hx.1

theorem pm_min_unique_l (hM : M.Models KPi) {v w x : M.Domain} (hv : Pm_min_d v x) (hw : Pm_min_d w x) : v = w := by
  rcases pn_compare_l hM hv.valid_l hw.valid_l with he | he | he
  · exact he
  · exact (hw.2 v hv.1 he).elim
  · exact (hv.2 w hw.1 he).elim

theorem pm_min_exists_l (hM : M.Models KPi) {x : M.Domain} (hx : L_d x) : ∃ v, Pm_min_d v x := by
  let hKP := (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨w, hw⟩ := (pn_cover_l hM x).mp hx
  have hwv := pn_eval_domain_l hw
  obtain_dep ⟨I, hi⟩ := pi_initial_exists_l hM hwv
  obtain_dep ⟨S, hs⟩ := KP.exists_insert hKP I w
  have valid v (hv : M.mem v S) : Pn_valid_d v :=
    ((hs v).mp hv).elim (fun hv => ((hi.2 v).mp hv).1) (fun he => he.symm ▸ hwv)
  let ρ := jh_env_l x
  obtain_dep ⟨F, hf⟩ := pn_eval_table_exists_l hM valid ρ
  let η := (ρ.push F).push x
  let φ : Delta0UnarySchema 2 := { code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2), delta0 := deltaₛ rd_entry0_delta_l .. }
  obtain_dep ⟨U, hu⟩ := KP.separation_exists_d hKP φ η S
  have hU v : M.mem v U ↔ M.mem v S ∧ Pn_eval_d v x := by
    have sat : φ.denote η v ↔ Rd_entry_d v x F := readₛ rd_entry0_sat_l hKP.1 _ _ _ _
    rw [hu v, sat, hf.entry_l hKP, pn_eval_sat_l hKP]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h.1, h⟩⟩
  have hwU := (hU w).mpr ⟨(hs w).mpr (Or.inr rfl), hw⟩
  -- U 是初段加端点中所有解释为 x 的码名；取其最小元，再证明没有界外的更小同值码。
  obtain_dep ⟨v, hvU, hmin⟩ := pn_min_l hM (fun v hv => valid v ((hU v).mp hv).1) ⟨w, hwU⟩
  obtain_dep ⟨hvS, hvx⟩ := (hU v).mp hvU
  refine ⟨v, hvx, fun u hux huv => ?_⟩
  have hvv := valid v hvS
  have huv' := pn_eval_domain_l hux
  have huw : Pn_lt_d u w := ((hs v).mp hvS).elim
    (fun hv => pn_trans_l hM huv' hvv hwv huv ((hi.2 v).mp hv).2) (fun he => he ▸ huv)
  have huS := (hs u).mpr (Or.inl ((hi.2 u).mpr ⟨huv', huw⟩))
  rcases hmin u ((hU u).mpr ⟨huS, hux⟩) with he | he
  · subst u; exact pn_irrefl_l hM hvv huv
  · exact pn_irrefl_l hM hvv (pn_trans_l hM hvv huv' hvv he huv)

theorem pm_min_iff_l (hM : M.Models KPi) (x : M.Domain) : L_d x ↔ ∃ v, Pm_min_d v x :=
  ⟨pm_min_exists_l hM, fun ⟨v, hv⟩ => (pn_cover_l hM x).mpr ⟨v, hv.1⟩⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Representative

section _merged_1_Formula
/-! # 最小代表的 Σ₁ 图

否定只用于“完整表中没有这一条目”的 Δ₀ 检查；初段和完整求值表都有正向
Σ₁ 证书。因此这里没有对无界的 Σ₁ 求值关系直接取否定。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def Pm_build_d (ρ : Env M 0) (v x : M.Domain) : Prop := ∃ I F,
  pi_initial_s.schema.denote ρ v I ∧ (sg_table_s pn_eval_s).schema.denote ρ I F ∧ pn_eval_s.schema.denote ρ v x ∧
    ∀ u, M.mem u I → ¬ Rd_entry_d u x F

noncomputable def pm_min_s : S1_binary 0 where
  matrix := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] Formula.existsMem .newest <| Formula.existsMem (.bound 1) <| Formula.existsMem (.bound 2) <|
      Formula.existsMem (.bound 3) <| Formula.existsMem (.bound 4) <|
        .conj (pi_initial_s.matrix_m Fin.elim0 (.bound 6) (.bound 4) (.bound 2)) <|
          .conj ((sg_table_s pn_eval_s).matrix_m Fin.elim0 (.bound 4) (.bound 3) (.bound 1)) <|
            .conj (pn_eval_s.matrix_m Fin.elim0 (.bound 6) (.bound 7) .newest)
              (Formula.forallMem (.bound 4) (.neg (rd_entry0_m .newest (.bound 8) (.bound 4))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (pi_initial_s.matrix.delta0.bind_l _) (.conj ((sg_table_s pn_eval_s).matrix.delta0.bind_l _)
        (.conj (pn_eval_s.matrix.delta0.bind_l _) (.forallMem _ (.neg (rd_entry0_delta_l ..)))))))))) }

theorem pm_min_build_l (hKP : M.Models KP) (ρ : Env M 0) (x v : M.Domain) :
    pm_min_s.schema.denote ρ x v ↔ Pm_build_d ρ v x := by
  rw [S1_binary.sat_l]
  simp only [schema_read, pm_min_s, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    po_matrix_env_l pi_initial_s ρ, po_matrix_env_l (sg_table_s pn_eval_s) ρ, po_matrix_env_l pn_eval_s ρ,
    Formula.satisfies_forallMem_iff, Formula.satisfies_neg_iff, rd_entry0_sat_l hKP.1]
  change (∃ T I, M.mem I T ∧ ∃ F, M.mem F T ∧ ∃ Wi, M.mem Wi T ∧ ∃ Wf, M.mem Wf T ∧ ∃ Wv, M.mem Wv T ∧
    pi_initial_s.matrix_binary.toBinarySchema.denote (ρ.push v) I Wi ∧
      (sg_table_s pn_eval_s).matrix_binary.toBinarySchema.denote (ρ.push I) F Wf ∧
        pn_eval_s.matrix_binary.toBinarySchema.denote (ρ.push v) x Wv ∧ ∀ u, M.mem u I → ¬ Rd_entry_d u x F) ↔ _
  constructor
  · rintro ⟨T, I, _, F, _, Wi, _, Wf, _, Wv, _, hi, hf, hv, hn⟩
    exact_pack ⟨I, F, (pi_initial_s.sat_l ρ v I).mpr ⟨Wi, hi⟩, ((sg_table_s pn_eval_s).sat_l ρ I F).mpr ⟨Wf, hf⟩,
      (pn_eval_s.sat_l ρ v x).mpr ⟨Wv, hv⟩, hn⟩
  · rintro ⟨I, F, hi, hf, hv, hn⟩
    obtain_dep ⟨Wi, hi⟩ := (pi_initial_s.sat_l ρ v I).mp hi
    obtain_dep ⟨Wf, hf⟩ := ((sg_table_s pn_eval_s).sat_l ρ I F).mp hf
    obtain_dep ⟨Wv, hv⟩ := (pn_eval_s.sat_l ρ v x).mp hv
    obtain_dep ⟨T, ht⟩ := kp_finite_cover_l hKP [I, F, Wi, Wf, Wv]
    exact_pack ⟨T, I, (ht I (by simp)).2, F, (ht F (by simp)).2, Wi, (ht Wi (by simp)).2,
      Wf, (ht Wf (by simp)).2, Wv, (ht Wv (by simp)).2, hi, hf, hv, hn⟩

theorem pm_min_sat_l (hM : M.Models KPi) (ρ : Env M 0) (x v : M.Domain) :
    pm_min_s.schema.denote ρ x v ↔ Pm_min_d v x := by
  let hKP := (KPi.models_iff_l.mp hM).1
  rw [pm_min_build_l hKP]
  constructor
  · rintro ⟨I, F, hi, hf, hv, hn⟩
    have hI := (pi_initial_sat_l hM ρ v I).mp hi
    have hF := (pn_eval_table_sat_l hM (fun u hu => ((hI.2 u).mp hu).1) ρ).mp hf
    refine ⟨(pn_eval_sat_l hKP ρ v x).mp hv, fun u hu hlt => ?_⟩
    have hui := (hI.2 u).mpr ⟨pn_eval_domain_l hu, hlt⟩
    exact hn u hui ((hF.entry_l hKP).mpr ⟨hui, (pn_eval_sat_l hKP ρ u x).mpr hu⟩)
  · intro hv
    obtain_dep ⟨I, hi⟩ := pi_initial_exists_l hM hv.valid_l
    have valid u hu := ((hi.2 u).mp hu).1
    obtain_dep ⟨F, hf⟩ := pn_eval_table_exists_l hM valid ρ
    refine_pack ⟨I, F, (pi_initial_sat_l hM ρ v I).mpr hi, (pn_eval_table_sat_l hM valid ρ).mpr hf,
      (pn_eval_sat_l hKP ρ v x).mpr hv.1, fun u hui hue => ?_⟩
    exact hv.2 u ((pn_eval_sat_l hKP ρ u x).mp ((hf.entry_l hKP).mp hue).2) ((hi.2 u).mp hui).2

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Formula

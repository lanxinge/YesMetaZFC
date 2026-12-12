import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedPrefix
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSyntax

/-! # 用于弱凝聚的逐元素 Σ₁ 查询

从一个可见宏层有限生成指定元素。宏层前缀和有限计算一起用同一块谓词迹
验证，矩阵为有界公式。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

section
variable (h : M.Models KP)

private set_predicate Ra_generation_d / ra_generation_m (D t a X H n F T) in M using h :=
  ⟪Formula.satisfies_isTransitive_iff(T) ∧ X ∈ T ∧ Ra_history_d(D, a, X, H) ∧
    Ra_prefix_d(D, X, T, n, F) ∧ ∃ i ∈ n, ∃ U ∈ T, rd_entry0_sat_l(i, U, F) ∧ t ∈ U⟫

end

private theorem ra_generation_delta_l {n} (D t a X H k F T : Term n) :
    (ra_generation_m D t a X H k F T).IsDelta0 :=
  .conj (Formula.isTransitive_delta0 _) (.conj (.mem _ _) (.conj (ra_history_delta_l ..)
    (.conj (ra_prefix_delta_l ..) (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem _ _)))))))

private noncomputable def pr_generation_at_m {m} (D t a X H n F T : Term m) : Formula 1 m :=
  .conj (pr_cut_m T D) (pr_base_m (ra_generation_m D t a X H n F T))

private theorem pr_generation_at_closed_l {m} (D t a X H n F T : Term m)
    (hD : D.freeSupport = []) (ht : t.freeSupport = []) (ha : a.freeSupport = []) (hX : X.freeSupport = [])
    (hH : H.freeSupport = []) (hn : n.freeSupport = []) (hF : F.freeSupport = []) (hT : T.freeSupport = []) :
    (pr_generation_at_m D t a X H n F T).FreeClosed :=
  ⟨pr_cut_closed_l T D hT hD, pr_base_closed_l _ (ra_generation_m_freeClosed D t a X H n F T hD ht ha hX hH hn hF hT)⟩

private theorem pr_generation_at_delta_l {m} (D t a X H n F T : Term m) :
    Pr_delta_d (pr_generation_at_m D t a X H n F T) := .conj (.cut _ _) (.pure (ra_generation_delta_l ..))

private noncomputable def pr_generation_body_m : Formula 1 8 :=
  pr_generation_at_m .newest (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1)

noncomputable def pr_generation_m : Formula 1 1 :=
  .existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE pr_generation_body_m))))))

theorem pr_generation_closed_l : pr_generation_m.FreeClosed := by
  change pr_generation_body_m.FreeClosed
  balance [pr_generation_at_closed_l, Eq.refl]

theorem pr_generation_sigma1_l : Pr_sigma1_d pr_generation_m :=
  .existsE <| .existsE <| .existsE <| .existsE <| .existsE <| .existsE <| .existsE <|
    .bounded (pr_generation_at_delta_l ..)

/-- 对界 B 的每个成员，同一组参数给出有限生成证书。 -/
noncomputable def pr_generation_pool_m : Formula 1 8 :=
  pr_all_m (.bound 7) (pr_generation_at_m (.bound 1) .newest (.bound 7) (.bound 6)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2))

theorem pr_generation_pool_closed_l : pr_generation_pool_m.FreeClosed := by
  balance [pr_all_closed_l, Eq.refl, pr_generation_at_closed_l]

theorem pr_generation_pool_delta_l : Pr_delta_d pr_generation_pool_m := .all _ (pr_generation_at_delta_l ..)

def Ra_covered_d (A C t : M.Domain) : Prop := ∃ a X Y,
  M.IsOrdinal a ∧ M.mem X C ∧ Ja_value_d A a X ∧ Ja_step_d A X Y ∧ M.mem t Y

private theorem ra_generation_sound_l (Z : M.Models ZF) {ω A D t a X H n F T C : M.Domain}
    (hw : M.IsOmega ω) (hXC : M.mem X C) (cut : Ra_cut_d A T D) (hr : Ra_generation_d D t a X H n F T) :
    Ra_covered_d A C t := by
  let h := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨ht, hXT, hH, hF, i, _, U, _, hi, hit⟩ := hr
  have agree t (hm : M.mem t T) : M.mem t D ↔ M.mem t A :=
    ((ra_cut_iff_l.mp cut) t).trans (and_iff_right hm)
  have hH' := ra_history_congr_l Z hH (fun t ht' => agree t (ht X hXT t ht'))
  have hx := (ra_history_sound_l Z hH').1
  have hf := (ra_prefix_congr_l h ht agree).mp hF
  obtain ⟨Y, hy⟩ := ja_step_exists_l K A X
  obtain_dep ⟨P, G, hg, zero, succ, _, _, union⟩ := ja_step_finite_l Z hw (ja_value_trans_l K hx) hy
  obtain_dep ⟨e, _, he, hX⟩ := hf.2.2.1
  refine ⟨a, X, Y, hH'.1, hXC, hx, hy, (union t).mpr ⟨i, U,
    ra_finite_agree_l Z hw hf.1 hf.2.1 ⟨e, he, hX⟩ ?_ hg zero succ i U hi, hit⟩⟩
  intro i hi j hj hs U hu V hv ei ej
  obtain_dep ⟨S, _, W, _, hs', hw, hcut⟩ := hf.2.2.2 i hi j hj hs U hu V hv ei ej
  exact ⟨S, W, hs', hw, hcut⟩

set_option backward.isDefEq.respectTransparency false in
private theorem pr_generation_at_sat_l (h : M.Models KP) {c C A R : M.Domain}
    (hs : Spred_d I c C A R) (hc : M.TransitiveSet C) {m}
    (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) m) (D t a X H n F T : Term m) :
    Formula.satisfies ρ (pr_generation_at_m D t a X H n F T) ↔
      Ra_cut_d A (T.eval ρ).val (D.eval ρ).val ∧
      Ra_generation_d (D.eval ρ).val (t.eval ρ).val (a.eval ρ).val (X.eval ρ).val
        (H.eval ρ).val (n.eval ρ).val (F.eval ρ).val (T.eval ρ).val := by
  rw [pr_generation_at_m, Formula.satisfies_conj_iff, pr_cut_term_sat_l I h hs hc,
    pr_base_sat_l I h hs hc _ _ (ra_generation_delta_l ..)]
  exact and_congr Iff.rfl (by
    simpa only [pr_eval_l] using (ra_generation_sat_l h h.1 (pr_env_l I (hs := hs) ρ) D t a X H n F T))

set_option backward.isDefEq.respectTransparency false in
private theorem pr_generation_read_l (h : M.Models KP) {c C A R : M.Domain}
    (hs : Spred_d I c C A R) (hc : M.TransitiveSet C) (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 1) :
    Formula.satisfies ρ pr_generation_m ↔
      ∃ a X H n F T D : {x // M.mem x C}, Ra_cut_d A T.val D.val ∧
        Ra_generation_d D.val (ρ.bound 0).val a.val X.val H.val n.val F.val T.val := by
  simp only [pr_generation_m, pr_generation_body_m, Formula.satisfies_exists_iff, pr_generation_at_sat_l I h hs hc]
  rfl

private theorem pr_generation_pool_read_l (h : M.Models KP) {c C A R : M.Domain}
    (hs : Spred_d I c C A R) (hc : M.TransitiveSet C) (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 8) :
    Formula.satisfies ρ pr_generation_pool_m ↔ ∀ t : {x // M.mem x C}, M.mem t.val (ρ.bound 7).val →
      Ra_cut_d A (ρ.bound 1).val (ρ.bound 0).val ∧
      Ra_generation_d (ρ.bound 0).val t.val (ρ.bound 6).val (ρ.bound 5).val (ρ.bound 4).val
        (ρ.bound 3).val (ρ.bound 2).val (ρ.bound 1).val := by
  simp only [pr_generation_pool_m, pr_all_sat_l I h hs, pr_generation_at_sat_l I h hs hc]
  rfl

theorem pr_generation_sound_l (Z : M.Models ZF) {ω c C A R : M.Domain} (hw : M.IsOmega ω)
    (hs : Spred_d I c C A R) (hc : M.TransitiveSet C) (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 1)
    (ht : Formula.satisfies ρ pr_generation_m) : Ra_covered_d A C (ρ.bound 0).val := by
  obtain_dep ⟨a, X, H, n, F, T, D, cut, hr⟩ := (pr_generation_read_l I (ZF.modelsKP Z) hs hc ρ).mp ht
  balance [ra_generation_sound_l, X.property]

private theorem ra_generation_uniform_l (Z : M.Models ZF) {ω C A a B : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal a) (ha : Ja_value_d A a C) (hB : M.mem B C) :
    ∃ a X H n F T D : {x // M.mem x C}, Ra_cut_d A T.val D.val ∧
      ∀ t, t = B ∨ M.mem t B → Ra_generation_d D.val t a.val X.val H.val n.val F.val T.val := by
  let h := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨b, hb, X, hx, Y, hy, hBY⟩ := (ja_value_equation_l K ha B).mp hB
  have inC : M.MemberSubset Y C := fun v hv => (ja_value_equation_l K ha v).mpr ⟨b, hb, X, hx, Y, hy, hv⟩
  have tx := ja_value_trans_l K hx
  have ty := ja_step_trans_l K tx hy
  have closed := (ja_step_spec_l K hy).1
  have hXY := (ja_step_spec_l K hy).2.2
  have ob := oa.mem hb
  have hbY := ra_index_mem_l K ob hx hXY ty closed.1
  obtain_dep ⟨H, hHY, hH⟩ := ra_history_local_l Z ob hx hXY ty closed
  obtain_dep ⟨n, F, T, hnY, hFY, hTY, ht, hxT, hF, i, hi, U, hU, ei, tu, hBU⟩ := ra_prefix_enclosed_l Z hw tx hy hBY
  obtain ⟨D, cut⟩ := ra_cut_exists_l h A T
  have same v (hv : M.mem v T) : M.mem v A ↔ M.mem v D :=
    (((ra_cut_iff_l.mp cut) v).trans (and_iff_right hv)).symm
  exact ⟨⟨b, inC b hbY⟩, ⟨X, inC X hXY⟩, ⟨H, inC H hHY⟩, ⟨n, inC n hnY⟩,
    ⟨F, inC F hFY⟩, ⟨T, inC T hTY⟩, ⟨D, inC D (closed.2 T hTY D cut)⟩, cut,
    fun t tm => ⟨ht, hxT, ra_history_congr_l Z hH (fun v hv => same v (ht X hxT v hv)),
      (ra_prefix_congr_l h ht same).mp hF, i, hi, U, hU, ei, tm.elim (fun e => e.symm ▸ hBU) (tu B hBU t)⟩⟩

theorem pr_generation_total_l (Z : M.Models ZF) {ω c C A R a : M.Domain} (hw : M.IsOmega ω)
    (hs : Spred_d I c C A R) (oa : M.IsOrdinal a) (ha : Ja_value_d A a C)
    (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 1) : Formula.satisfies ρ pr_generation_m := by
  obtain_dep ⟨a, X, H, n, F, T, D, cut, spec⟩ := ra_generation_uniform_l Z hw oa ha (ρ.bound 0).property
  exact (pr_generation_read_l I (ZF.modelsKP Z) hs (ja_value_trans_l (ZF.models_kpi_l Z) ha) ρ).mpr
    ⟨a, X, H, n, F, T, D, cut, spec (ρ.bound 0).val (Or.inl rfl)⟩

theorem pr_generation_pool_total_l (Z : M.Models ZF) {ω c C A R a B : M.Domain} (hw : M.IsOmega ω)
    (hs : Spred_d I c C A R) (oa : M.IsOrdinal a) (ha : Ja_value_d A a C) (hB : M.mem B C) :
    ∃ ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 8,
      (ρ.bound 7).val = B ∧ Formula.satisfies ρ pr_generation_pool_m := by
  obtain_dep ⟨b, X, H, n, F, T, D, cut, spec⟩ := ra_generation_uniform_l Z hw oa ha hB
  let η : Env (smdl_structure_l I (R := R) hs.1.2.1) 1 := ⟨fun _ => ⟨B, hB⟩, fun _ => ⟨B, hB⟩⟩
  let ρ := ((((((η.push b).push X).push H).push n).push F).push T).push D
  exact ⟨ρ, rfl, (pr_generation_pool_read_l I (ZF.modelsKP Z) hs (ja_value_trans_l (ZF.models_kpi_l Z) ha) ρ).mpr
    (fun t ht => ⟨cut, spec t.val (Or.inr ht)⟩)⟩

theorem pr_generation_pool_sound_l (Z : M.Models ZF) {ω c C A R : M.Domain} (hw : M.IsOmega ω)
    (hs : Spred_d I c C A R) (hc : M.TransitiveSet C) (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 8)
    (sat : Formula.satisfies ρ pr_generation_pool_m) {t : M.Domain} (ht : M.mem t (ρ.bound 7).val) :
    Ra_covered_d A C t := by
  have ⟨cut, spec⟩ := (pr_generation_pool_read_l I (ZF.modelsKP Z) hs hc ρ).mp sat
    ⟨t, hc _ (ρ.bound 7).property t ht⟩ ht
  balance [ra_generation_sound_l, (ρ.bound 5).property]

end YesMetaZFC.SetTheory.InnerModel

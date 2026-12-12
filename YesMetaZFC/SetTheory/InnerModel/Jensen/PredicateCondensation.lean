import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHistoryLocal

/-! # 带谓词 Jensen 层的局部识别与极限凝聚 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

def Ra_level_d (A Y : M.Domain) : Prop := ∃ a, M.IsOrdinal a ∧ Ja_value_d A a Y

theorem ra_level_lt_l (K : M.Models KPi) {A a b Y W : M.Domain}
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (hy : Ja_value_d A a Y) (hw : Ja_value_d A b W)
    (hWY : M.mem W Y) : M.mem b a := by
  let h := (KPi.models_iff_l.mp K).1
  rcases KP.ordinal_trichotomy_l h ob oa with rfl | hba | hab
  · have e := ja_value_unique_l K hw hy
    exact (KP.mem_irrefl_d h Y (e ▸ hWY)).elim
  · exact hba
  · exact (KP.mem_irrefl_d h Y (ja_value_trans_l K hy W hWY Y (ja_value_mem_l K hab hy hw))).elim

/-- 给定层索引和载体，在扩张结构中查询真实的前缀与谓词迹。 -/
noncomputable def pr_level_at_m {n} (a x : Term n) : Formula 1 n :=
  .existsE (.existsE (.conj (pr_cut_m x.weaken.weaken (.bound 1))
    (pr_base_m (ra_history_m (.bound 1) a.weaken.weaken x.weaken.weaken .newest))))

@[simp] theorem pr_level_at_closed_l {n} (a x : Term n) (ha : a.freeSupport = []) (hx : x.freeSupport = []) :
    (pr_level_at_m a x).FreeClosed := by
  simp -implicitDefEqProofs [pr_level_at_m, Definitional.Formula.FreeClosed, ha, hx]

noncomputable def pr_level_m {n} (x : Term n) : Formula 1 n := .existsE (pr_level_at_m .newest x.weaken)

@[simp] theorem pr_level_closed_l {n} (x : Term n) (hx : x.freeSupport = []) : (pr_level_m x).FreeClosed := by
  simp -implicitDefEqProofs [pr_level_m, Definitional.Formula.FreeClosed, hx]

set_option backward.isDefEq.respectTransparency false in
private theorem pr_level_at_cert_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (h : M.Models KP)
    {c C A R : M.Domain} (hs : Spred_d I c C A R) (hc : M.TransitiveSet C)
    {n} (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) n) (a x : Term n) :
    Formula.satisfies ρ (pr_level_at_m a x) ↔
      ∃ B F : {t // M.mem t C}, Ra_cut_d A (x.eval ρ).val B.val ∧
        Ra_history_d B.val (a.eval ρ).val (x.eval ρ).val F.val := by
  have hist (ξ : Env (smdl_structure_l I (R := R) hs.1.2.1) (n+2)) (A a Y F : Term (n+2)) :
      Formula.satisfies ξ (pr_base_m (ra_history_m A a Y F)) ↔
        Ra_history_d (A.eval ξ).val (a.eval ξ).val (Y.eval ξ).val (F.eval ξ).val := by
    exact (pr_base_sat_l I h hs hc ξ _ (ra_history_delta_l ..)).trans
      (by simpa only [pr_eval_l] using ra_history_sat_l h (pr_env_l I (hs := hs) ξ) A a Y F)
  simp only [pr_level_at_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    pr_cut_term_sat_l I h hs hc, hist, Definitional.Term.eval_weaken]
  rfl

/-- 层的有界历史证书一经验证，就给出背景层的实际值。 -/
theorem pr_level_at_sound_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (Z : M.Models ZF)
    {c C A R : M.Domain} (hs : Spred_d I c C A R) (hc : M.TransitiveSet C)
    {n} (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) n) (a x : Term n)
    (sat : Formula.satisfies ρ (pr_level_at_m a x)) :
    M.IsOrdinal (a.eval ρ).val ∧ Ja_value_d A (a.eval ρ).val (x.eval ρ).val := by
  obtain_dep ⟨B,F,hb,hf⟩ := (pr_level_at_cert_l I (ZF.modelsKP Z) hs hc ρ a x).mp sat
  exact ⟨hf.1, ja_value_congr_l (ZF.models_kpi_l Z) hf.1 (ra_history_sound_l Z hf).1
    (fun t ht => ((ra_cut_iff_l.mp hb) t).trans (and_iff_right ht))⟩

theorem pr_level_at_sat_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (Z : M.Models ZF)
    {c C A R : M.Domain} (hs : Spred_d I c C A R) (hc : M.TransitiveSet C) (closed : Ra_closed_d A C)
    {n} (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) n) (a x : Term n) :
    Formula.satisfies ρ (pr_level_at_m a x) ↔ M.IsOrdinal (a.eval ρ).val ∧ Ja_value_d A (a.eval ρ).val (x.eval ρ).val := by
  let h := ZF.modelsKP Z
  let y := x.eval ρ
  refine ⟨pr_level_at_sound_l I Z hs hc ρ a x, fun ⟨oa,hy⟩ => ?_⟩
  obtain ⟨B, hb⟩ := ra_cut_exists_l h A y.val
  obtain_dep ⟨F, hFC, hf⟩ := ra_history_local_l Z oa hy y.property hc closed
  exact (pr_level_at_cert_l I h hs hc ρ a x).mpr
    ⟨⟨B, closed.2 y.val y.property B hb⟩, ⟨F, hFC⟩, hb,
      ra_history_congr_l Z hf (fun t ht => (((ra_cut_iff_l.mp hb) t).trans (and_iff_right ht)).symm)⟩

set_option backward.isDefEq.respectTransparency false in
theorem pr_level_sat_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (Z : M.Models ZF)
    {c C A R : M.Domain} (hs : Spred_d I c C A R) (hc : M.TransitiveSet C) (closed : Ra_closed_d A C)
    {n} (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) n) (x : Term n) :
    Formula.satisfies ρ (pr_level_m x) ↔ Ra_level_d A (x.eval ρ).val := by
  simp only [pr_level_m, Formula.satisfies_exists_iff, pr_level_at_sat_l I Z hs hc closed, Definitional.Term.eval_weaken]
  exact ⟨fun ⟨i, oi, hi⟩ => ⟨i.val, oi, hi⟩, fun ⟨i, oi, hi⟩ =>
    ⟨⟨i, ra_index_mem_l (ZF.models_kpi_l Z) oi hi (x.eval ρ).property hc closed.1⟩, oi, hi⟩⟩

section
variable (h : M.Models KP)

private set_predicate Ra_indices_d / ra_indices_m (A C a) in M using h :=
  ⟪KP.ord0_sat_l(a) ∧ ∃ Y ∈ C, Ja_value_d(A, a, Y)⟫

end

/-- 收集载体中可见的全部宏层索引。 -/
theorem ra_indices_l (Z : M.Models ZF) {A C : M.Domain}
    (hc : M.TransitiveSet C) (closed : Rd_closed_d C) :
    ∃ a, M.IsOrdinal a ∧ ∀ i, M.mem i a ↔ M.IsOrdinal i ∧ ∃ Y, M.mem Y C ∧ Ja_value_d A i Y := by
  let h := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let ρ : Env M 2 := ⟨Fin.cases A (fun _ => C), fun _ => C⟩
  let φ : UnarySchema 2 := { code := closedₛ ra_indices_m (.bound 1) (.bound 2) .newest }
  have read i : φ.denote ρ i ↔ M.IsOrdinal i ∧ ∃ Y, M.mem Y C ∧ Ja_value_d A i Y := by
    simp only [schema_eval, φ, ra_indices_sat_l h]; rfl
  obtain ⟨a, ha⟩ := ZF.separation_exists_d Z φ ρ C
  have spec i : M.mem i a ↔ M.IsOrdinal i ∧ ∃ Y, M.mem Y C ∧ Ja_value_d A i Y :=
    (ha i).trans ((and_congr_right fun _ => read i).trans ⟨And.right, fun ⟨oi, Y, hYC, hy⟩ =>
      ⟨ra_index_mem_l K oi hy hYC hc closed, oi, Y, hYC, hy⟩⟩)
  have ta : M.TransitiveSet a := by
    intro i hi j hj
    obtain_dep ⟨oi, Y, hYC, hy⟩ := (spec i).mp hi
    obtain ⟨U, hu⟩ := ja_value_exists_l K A j
    exact (spec j).mpr ⟨oi.mem hj, U, hc Y hYC U (ja_value_mem_l K hj hu hy), hu⟩
  exact ⟨a, KP.ordinal_of_transitive_l h ta (fun i hi => ((spec i).mp hi).1), spec⟩

theorem ra_level_cover_l (Z : M.Models ZF) {A C : M.Domain} (hc : M.TransitiveSet C) (closed : Rd_closed_d C)
    (hn : ∃ x, M.mem x C) (cover : ∀ x, M.mem x C → ∃ Y, M.mem Y C ∧ Ra_level_d A Y ∧ M.mem x Y) :
    ∃ a, M.IsLimitOrdinal a ∧ Ja_value_d A a C := by
  let h := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨a, oa, ha⟩ := ra_indices_l Z hc closed
  have reaches {x : M.Domain} (hx : M.mem x C) :
      ∃ i, M.mem i a ∧ ∃ Y, M.mem Y C ∧ Ja_value_d A i Y ∧ M.mem x Y := by
    obtain_dep ⟨Y, hYC, ⟨i, oi, hy⟩, hxY⟩ := cover x hx
    exact ⟨i, (ha i).mpr ⟨oi, Y, hYC, hy⟩, Y, hYC, hy, hxY⟩
  have lim : M.IsLimitOrdinal a := by
    refine ⟨oa, ?_, fun i hi => ?_⟩
    · obtain ⟨x, hx⟩ := hn
      exact (reaches hx).imp (fun _ h => h.1)
    · obtain_dep ⟨oi, Y, hYC, hy⟩ := (ha i).mp hi
      obtain_dep ⟨j, hj, W, _, hw, hyW⟩ := reaches hYC
      exact ⟨j, hj, ra_level_lt_l K (oa.mem hj) oi hw hy hyW⟩
  obtain ⟨V, hv⟩ := ja_value_exists_l K A a
  have e := h.1.eq_of_same_members C V (fun t => by
    rw [ja_limit_l K lim hv t]
    constructor
    · intro ht
      obtain_dep ⟨i, hi, Y, _, hy, htY⟩ := reaches ht
      exact ⟨i, hi, Y, hy, htY⟩
    · rintro ⟨i, hi, Y, hy, htY⟩
      obtain_dep ⟨_, W, hWC, hw⟩ := (ha i).mp hi
      exact hc W hWC t (ja_value_unique_l K hy hw ▸ htY))
  exact ⟨a, lim, e.symm ▸ hv⟩

private noncomputable def pr_cover_m : Formula 1 0 :=
  .forallE (.existsE (.conj (pr_level_m .newest) (pr_mem_m (.bound 1) .newest)))

set_option backward.isDefEq.respectTransparency false in
private theorem pr_cover_sat_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (Z : M.Models ZF)
    {c C A R : M.Domain} (hs : Spred_d I c C A R) (hc : M.TransitiveSet C) (closed : Ra_closed_d A C)
    (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 0) : Formula.satisfies ρ pr_cover_m ↔
      ∀ x, M.mem x C → ∃ Y, M.mem Y C ∧ Ra_level_d A Y ∧ M.mem x Y := by
  simp only [pr_cover_m, Formula.satisfies_forall_iff, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    pr_level_sat_l I Z hs hc closed, pr_mem_sat_l I (ZF.modelsKP Z) hs]
  change (∀ x : {t // M.mem t C}, ∃ Y : {t // M.mem t C}, Ra_level_d A Y.val ∧ M.mem x.val Y.val) ↔ _
  exact ⟨fun f x hx => (f ⟨x, hx⟩).elim (fun Y h => ⟨Y.val, Y.property, h⟩),
    fun f x => (f x.val x.property).elim (fun Y h => ⟨⟨Y, h.1⟩, h.2⟩)⟩

/-- 极限 Jensen 层的初等逆像是以拉回谓词构成的极限 Jensen 层。 -/
theorem spred_limit_condensation_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (Z : M.Models ZF)
    {ω A B C D a j : M.Domain} (hw : M.IsOmega ω) (hc : M.TransitiveSet C)
    (ha : M.IsLimitOrdinal a) (hd : Ja_value_d B a D) (ed : Spred_emb_d I ω C A D B j) :
    ∃ b, M.IsLimitOrdinal b ∧ Ja_value_d A b C := by
  let K := ZF.models_kpi_l Z
  have td := ja_value_trans_l K hd
  have cd := ja_value_closed_l K ha.1 hd
  have cc := spred_rud_closed_l I Z hw ed hc td cd
  obtain_dep ⟨c, R, d, S, hs, ht, hj⟩ := ed
  obtain ⟨x, hx⟩ := hs.1.2.1
  obtain ⟨y, hy⟩ := ht.1.2.1
  let ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 0 := ⟨Fin.elim0, fun _ => ⟨x, hx⟩⟩
  let η : Env (smdl_structure_l I (R := S) ht.1.2.1) 0 := ⟨Fin.elim0, fun _ => ⟨y, hy⟩⟩
  have eq := smap_source_l I Z hw hs.1 ht.1 hj pr_cover_m
    (show pr_cover_m.FreeClosed from ⟨pr_level_closed_l _ rfl, pr_mem_closed_l _ _ rfl rfl⟩) ρ η (fun i => i.elim0)
  apply ra_level_cover_l Z hc cc.1 ⟨x, hx⟩
  apply (pr_cover_sat_l I Z hs hc cc ρ).mp
  apply eq.mpr
  apply (pr_cover_sat_l I Z ht td cd η).mpr
  intro t htD
  obtain_dep ⟨b, hb, Y, hY, htY⟩ := (ja_limit_l K ha hd t).mp htD
  exact ⟨Y, ja_value_mem_l K hb hY hd, ⟨b, ha.1.mem hb, hY⟩, htY⟩

end YesMetaZFC.SetTheory.InnerModel

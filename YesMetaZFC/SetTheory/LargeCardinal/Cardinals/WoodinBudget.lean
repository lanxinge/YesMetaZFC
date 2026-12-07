import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinClosedStrength
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SourceProjection

/-! # 武丁预算图的谓词编码 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}}

/-- 标签 z 的截面以实际 Kuratowski 有序对表示预算图。 -/
noncomputable def Wd_budget_d (A z a b : M.Domain) : Prop :=
  ∃ p q, M.mem p A ∧ KPair_d M p z q ∧ KPair_d M q a b

/-- 极限秩窗包含其任意两个坐标的实际有序对。 -/
theorem wd_pair_mem_l (hZF : M.Models ZF) {μ V p a b : M.Domain}
    (hV : V_d (kp_pair_l (ZF.modelsKP hZF)) μ V) (hμ : M.IsLimitOrdinal μ)
    (ha : M.mem a V) (hb : M.mem b V) (hp : KPair_d M p a b) : M.mem p V := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨Y, hY, hAY, hBY⟩ := v_joint_bound_l I hV ha hb
  obtain_dep ⟨P, hP⟩ := ZF.exists_powerSet hZF Y
  have haP : M.mem a P := (hP a).mpr hAY
  have hbP : M.mem b P := (hP b).mpr hBY
  obtain_dep ⟨s, hs⟩ := KP.exists_singleton (ZF.modelsKP hZF) p
  have hsV := v_relation_mem_l I hV hμ (v_power_mem_l I hV hμ hY hP) (F := s)
    (fun x hx => ⟨a, haP, b, hbP, (hs x).mp hx ▸ hp⟩)
  exact v_transitive_l I hV s hsV p ((hs p).mpr rfl)

/-- 从实际图分离预算标签，同时保留给定额外谓词的其他标签。 -/
theorem wd_budget_predicate_l (hZF : M.Models ZF) {δ X f z D : M.Domain}
    (hX : V_d (kp_pair_l (ZF.modelsKP hZF)) δ X) (hδ : M.IsLimitOrdinal δ)
    (hz : M.mem z X)
    (hf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hZF)) f δ δ) :
    ∃ A, M.MemberSubset A X ∧
      (∀ a b, Wd_budget_d A z a b ↔ Rd_entry_d a b f) ∧
      ∀ p, (¬ ∃ q, KPair_d M p z q) → (M.mem p A ↔ M.mem p X ∧ M.mem p D) := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  let φ : UnarySchema 3 := {
    code := closedₛ .disj
      (Formula.existsMem (.bound 3) (kpair0_m (.bound 1) (.bound 2) .newest))
      (.conj (.mem .newest (.bound 2)) (.neg (.existsE (kpair0_m (.bound 1) (.bound 2) .newest)))) }
  let ρ : Env M 3 := ⟨Fin.cases z (Fin.cases D (fun _ => f)), fun _ => z⟩
  obtain_dep ⟨A, hA⟩ := ZF.separation_exists_d hZF φ ρ X
  have spec p : M.mem p A ↔ M.mem p X ∧
      ((∃ q, M.mem q f ∧ KPair_d M p z q) ∨ M.mem p D ∧ ¬ ∃ q, KPair_d M p z q) := by
    simp only [schema_read, φ, Formula.satisfies_disj_iff, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, Formula.satisfies_neg_iff,
      Formula.satisfies_exists_iff, kpair0_sat_l hZF.1] at hA
    exact hA p
  refine ⟨A, fun p hp => ((spec p).mp hp).1, fun a b => ?_, fun p hp => ?_⟩
  · constructor
    · rintro ⟨p, q, hp, hpq, hq⟩
      rcases ((spec p).mp hp).2 with ⟨r, hr, hpr⟩ | ⟨_, no⟩
      · exact ⟨q, hq, (kpair_injective_l M hpq hpr).2.symm ▸ hr⟩
      · exact (no ⟨q, hpq⟩).elim
    · rintro ⟨q, hab, hq⟩
      obtain_dep ⟨p, hp⟩ := I.total z q
      have hentry : M.PairMember I a b f := ⟨q, hab, hq⟩
      have ha := ZF.v_ordinal_mem_l I hZF hX (hf.input_mem_of_pairMember hentry)
      have hb := ZF.v_ordinal_mem_l I hZF hX (hf.output_mem_of_pairMember hentry)
      have hqX := wd_pair_mem_l hZF hX hδ ha hb hab
      exact ⟨p, q, (spec p).mpr ⟨wd_pair_mem_l hZF hX hδ hz hqX hp, Or.inl ⟨q, hq, hp⟩⟩, hp, hab⟩
  · rw [spec]
    exact and_congr_right fun _ => ⟨fun h => h.elim (fun ⟨q, _, hq⟩ => (hp ⟨q, hq⟩).elim) And.left,
      fun h => Or.inr ⟨h, hp⟩⟩

private noncomputable def wd_kpair_m {n} (p a b : Term n) : Formula 1 n :=
  spred_core_l (source_core_l (kpair0_m p a b))
private theorem wd_kpair_m_freeClosed {n} (p a b : Term n) (hp : p.freeSupport = [])
    (ha : a.freeSupport = []) (hb : b.freeSupport = []) : (wd_kpair_m p a b).FreeClosed :=
  spred_core_closed_l _ (source_core_closed_l _ (kpair0_m_freeClosed _ _ _ hp ha hb))

attribute [local simp] wd_kpair_m_freeClosed

set_predicate Wd_budget_fields_d / wd_budget_m (z a b) in M satisfies wd_budget_fields_read_l :=
  ⟪∃ p q, p ∈ p ∧
    Formula.satisfies_bind_closed_l[⟨wd_kpair_m (.bound 0) (.bound 1) (.bound 2 : Term 3),
      wd_kpair_m_freeClosed _ _ _ rfl rfl rfl⟩] (z,rowₛ[p,z,q]) ∧
    Formula.satisfies_bind_closed_l[⟨wd_kpair_m (.bound 0) (.bound 1) (.bound 2 : Term 3),
      wd_kpair_m_freeClosed _ _ _ rfl rfl rfl⟩] (a,rowₛ[q,a,b])⟫

theorem wd_budget_sat_l (hZF : M.Models ZF) {X A c R : M.Domain}
    (hX : M.TransitiveSet X) (h : Spred_d (kp_pair_l (ZF.modelsKP hZF)) c X A R)
    {n} (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := R) h.1.2.1) n)
    (z a b : Term n) :
    Formula.satisfies ρ (wd_budget_m z a b) ↔
      Wd_budget_d A (z.eval ρ).val (a.eval ρ).val (b.eval ρ).val := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  have kp {m} (η : Env (smdl_structure_l I (R := R) h.1.2.1) m) (p x y : Term m) :
      Formula.satisfies η (wd_kpair_m p x y) ↔ KPair_d M (p.eval η).val (x.eval η).val (y.eval η).val := by
    let hn : Nonempty {x : M.Domain // M.mem x X} := ⟨η.free 0⟩
    let η' : Env (rt_model_l X hn) m := ⟨η.bound, η.free⟩
    exact (spred_core_sat_l I (ZF.modelsKP hZF) h hn _ η').trans
      ((source_core_sat_l _ η').trans ((rt_model_delta_l hX hn (kpair0_delta_l ..) η').trans
        (by
          have eval (t : Term m) := eval_image_env_l (M := rt_model_l X hn) (N := M) Subtype.val η' t
          exact (kpair0_sat_l hZF.1 (image_env_l Subtype.val η') p x y).trans (by rw [eval p, eval x, eval y]))))
  have pair {m} (η : Env (smdl_structure_l I (R := R) h.1.2.1) m) (p x y : Term m) :
      Formula.satisfies η ((wd_kpair_m (.bound 0) (.bound 1) (.bound 2 : Term 3)).bind
        (Surface.sp_cons p (Surface.sp_cons x (Surface.sp_cons y (Surface.sp_nil_m m))))) ↔
        KPair_d M (p.eval η).val (x.eval η).val (y.eval η).val :=
    (Formula.satisfies_bind ..).trans (kp _ _ _ _)
  simp only [schema_read, wd_budget_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    pair, Formula.satisfies_mem_iff, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  constructor
  · rintro ⟨p, q, hp, hpq, hq⟩
    exact ⟨p.val, q.val, (spred_read_l I (ZF.modelsKP hZF) h p.val p.val).1.mp hp, hpq, hq⟩
  · rintro ⟨p, q, hp, hpq, hq⟩
    have hpX := h.2.1 p hp
    exact ⟨⟨p, hpX⟩, ⟨q, (KPair_d.mem_l M hpq hX hpX).2⟩,
      (spred_read_l I (ZF.modelsKP hZF) h p p).1.mpr hp, hpq, hq⟩

/-- 扩张语言的初等性保持预算截面单值性，包含所有目标模型中的新自变量。 -/
private theorem wd_budget_unique_l (hZF : M.Models ZF) {ω X A N B i z : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hN : M.TransitiveSet N)
    (h : Spred_emb_d (kp_pair_l (ZF.modelsKP hZF)) ω X A N B i)
    (hz : M.PairMember (kp_pair_l (ZF.modelsKP hZF)) z z i)
    (hA : ∀ a b c, Wd_budget_d A z a b → Wd_budget_d A z a c → b = c) :
    ∀ a b c, Wd_budget_d B z a b → Wd_budget_d B z a c → b = c := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨c, R, d, S, hx, hy, hi⟩ := h
  let x : (smdl_structure_l I (R := R) hx.1.2.1).Domain := ⟨z, hi.1.1.input_mem_of_pairMember hz⟩
  let y : (smdl_structure_l I (R := S) hy.1.2.1).Domain := ⟨z, hi.1.1.output_mem_of_pairMember hz⟩
  let φ : Formula 1 1 := .forallE (.forallE (.forallE (.imp
    (.conj (wd_budget_m (.bound 3) (.bound 2) (.bound 1)) (wd_budget_m (.bound 3) (.bound 2) .newest))
    (spred_core_l (source_core_l (Formula.extensionalEq (.bound 1) .newest))))))
  have tr := smap_source_l I hZF hω hx.1 hy.1 hi φ (by
    exact ⟨⟨wd_budget_m_freeClosed _ _ _ rfl rfl rfl, wd_budget_m_freeClosed _ _ _ rfl rfl rfl⟩,
      spred_core_closed_l _ (source_core_closed_l _ (by simp))⟩)
    ⟨fun _ => x, fun _ => x⟩ ⟨fun _ => y, fun _ => y⟩ (fun _ => hz)
  have eq {U P e T : M.Domain} (hu : M.TransitiveSet U) (ht : Spred_d I e U P T) {n}
      (ρ : Env (smdl_structure_l I (R := T) ht.1.2.1) n) (s t : Term n) :
      Formula.satisfies ρ (spred_core_l (source_core_l (Formula.extensionalEq s t))) ↔
        (s.eval ρ).val = (t.eval ρ).val := by
    let hn : Nonempty {x : M.Domain // M.mem x U} := ⟨ρ.free 0⟩
    let η : Env (rt_model_l U hn) n := ⟨ρ.bound, ρ.free⟩
    exact (spred_core_sat_l I (ZF.modelsKP hZF) ht hn _ η).trans
      ((source_core_sat_l _ η).trans ((rt_model_delta_l hu hn (.atom ..) η).trans
        (by
          change Formula.satisfies (image_env_l Subtype.val η) (Formula.extensionalEq s t) ↔ _
          have eval (t : Term n) := eval_image_env_l (M := rt_model_l U hn) (N := M) Subtype.val η t
          exact (Formula.satisfies_extensionalEq_iff_eq hZF.1 (image_env_l Subtype.val η) s t).trans
            (by rw [eval s, eval t]))))
  simp only [schema_read, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_conj_iff, wd_budget_sat_l hZF hX hx, wd_budget_sat_l hZF hN hy,
    eq hX hx, eq hN hy] at tr
  have read {a b : M.Domain} (hab : Wd_budget_d B z a b) : M.mem a N ∧ M.mem b N := by
    obtain_dep ⟨p, q, hp, hpq, hq⟩ := hab
    exact KPair_d.mem_l M hq hN (KPair_d.mem_l M hpq hN (hy.2.1 p hp)).2
  intro a b c hab hac
  exact tr.mp (fun a b c h => hA a.val b.val c.val h.1 h.2)
    ⟨a, (read hab).1⟩ ⟨b, (read hab).2⟩ ⟨c, (read hac).2⟩ ⟨hab, hac⟩

/-- 同一谓词的任意固定标签截面在坐标像上保持。 -/
theorem wd_budget_map_l (hZF : M.Models ZF) {ω X A N B i z a a' b b' : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hN : M.TransitiveSet N)
    (h : Spred_emb_d (kp_pair_l (ZF.modelsKP hZF)) ω X A N B i)
    (hz : M.PairMember (kp_pair_l (ZF.modelsKP hZF)) z z i)
    (ha : M.PairMember (kp_pair_l (ZF.modelsKP hZF)) a a' i)
    (hb : M.PairMember (kp_pair_l (ZF.modelsKP hZF)) b b' i) :
    Wd_budget_d A z a b ↔ Wd_budget_d B z a' b' := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨c, R, d, S, hx, hy, hi⟩ := h
  let x : (smdl_structure_l I (R := R) hx.1.2.1).Domain := ⟨z, hi.1.1.input_mem_of_pairMember hz⟩
  let y : (smdl_structure_l I (R := S) hy.1.2.1).Domain := ⟨z, hi.1.1.output_mem_of_pairMember hz⟩
  let φ := wd_budget_m (d := 3) (.bound 2) (.bound 1) (.bound 0)
  let ρ : Env (smdl_structure_l I (R := R) hx.1.2.1) 3 :=
    ⟨Fin.cases ⟨b, hi.1.1.input_mem_of_pairMember hb⟩
      (Fin.cases ⟨a, hi.1.1.input_mem_of_pairMember ha⟩ (fun _ => x)), fun _ => x⟩
  let η : Env (smdl_structure_l I (R := S) hy.1.2.1) 3 :=
    ⟨Fin.cases ⟨b', hi.1.1.output_mem_of_pairMember hb⟩
      (Fin.cases ⟨a', hi.1.1.output_mem_of_pairMember ha⟩ (fun _ => y)), fun _ => y⟩
  have tr := smap_source_l I hZF hω hx.1 hy.1 hi φ (wd_budget_m_freeClosed _ _ _ rfl rfl rfl)
    ρ η (Fin.cases hb (Fin.cases ha (fun _ => hz)))
  exact (wd_budget_sat_l hZF hX hx ρ ..).symm.trans (tr.trans (wd_budget_sat_l hZF hN hy η ..))

theorem wd_budget_code_l (hE : Extensional M) {p q t a b : M.Domain}
    (hp : KPair_d M p t q) (hq : KPair_d M q a b) (P : M.Domain) :
    Wd_budget_d P t a b ↔ M.mem p P := by
  constructor
  · rintro ⟨r, s, hr, hrs, hs⟩
    have eq := kpair_unique_l M hE hq hs
    exact (kpair_unique_l M hE hp (eq.symm ▸ hrs)).symm ▸ hr
  · intro h
    exact ⟨p, q, h, hp, hq⟩
/-- 同一强性见证在秩窗口内逐个保留已编码的预算值。 -/
theorem wd_budget_agree_l (hZF : M.Models ZF) {ω κ L X R A V N S B i k z a b : M.Domain}
    (hV : V_d (kp_pair_l (ZF.modelsKP hZF)) L V) (hL : M.IsLimitOrdinal L)
    (h : Wd_closed_strength_d hZF ω κ L X R A V N S B i k)
    (hz : M.mem z V) (ha : M.mem a L) (hb : M.mem b L) :
    Wd_budget_d A z a b ↔ Wd_budget_d B z a b := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨q, hq⟩ := I.total a b
  obtain_dep ⟨p, hp⟩ := I.total z q
  have hqV := wd_pair_mem_l hZF hV hL (ZF.v_ordinal_mem_l I hZF hV ha) (ZF.v_ordinal_mem_l I hZF hV hb) hq
  have hpV := wd_pair_mem_l hZF hV hL hz hqV hp
  have read := wd_budget_code_l hZF.1 hp hq
  exact (read A).trans ((h.agreement p hpV).trans (read B).symm)

/-- 额外谓词的非预算标签在同一强性见证的全部秩窗口中可按背景集合直接读取。 -/
theorem wd_budget_other_l (hZF : M.Models ZF) {δ ω κ L X R A V N S B i k z D p : M.Domain}
    (hX : V_d (kp_pair_l (ZF.modelsKP hZF)) δ X) (hLδ : M.mem L δ)
    (hV : V_d (kp_pair_l (ZF.modelsKP hZF)) L V)
    (h : Wd_closed_strength_d hZF ω κ L X R A V N S B i k)
    (other : ∀ q, (¬ ∃ r, KPair_d M q z r) → (M.mem q A ↔ M.mem q X ∧ M.mem q D))
    (hp : M.mem p V) (htag : ¬ ∃ q, KPair_d M p z q) : M.mem p B ↔ M.mem p D := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  have hpX := ZF.v_mono_l I hZF hV hX ((v_ordinal_l I hX).transitive L hLδ) p hp
  exact (h.agreement p hp).symm.trans ((other p htag).trans ⟨And.right, fun hD => ⟨hpX, hD⟩⟩)
/-- 任一不同标签的二元关系在其三个坐标都进入窗口时保持原值。 -/
theorem wd_budget_other_entry_l (hZF : M.Models ZF) {δ ω κ L X R A V N S B i k z t D a b : M.Domain}
    (hX : V_d (kp_pair_l (ZF.modelsKP hZF)) δ X) (hLδ : M.mem L δ)
    (hV : V_d (kp_pair_l (ZF.modelsKP hZF)) L V) (hL : M.IsLimitOrdinal L)
    (h : Wd_closed_strength_d hZF ω κ L X R A V N S B i k)
    (other : ∀ p, (¬ ∃ q, KPair_d M p z q) → (M.mem p A ↔ M.mem p X ∧ M.mem p D))
    (hne : t ≠ z) (ht : M.mem t V) (ha : M.mem a V) (hb : M.mem b V) :
    Wd_budget_d B t a b ↔ Wd_budget_d D t a b := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨q, hq⟩ := I.total a b
  obtain_dep ⟨p, hp⟩ := I.total t q
  have hpV := wd_pair_mem_l hZF hV hL ht (wd_pair_mem_l hZF hV hL ha hb hq) hp
  have label : ¬ ∃ q, KPair_d M p z q := fun ⟨_, hz⟩ => hne (kpair_injective_l M hp hz).1
  have read := wd_budget_code_l hZF.1 hp hq
  exact (read B).trans ((wd_budget_other_l hZF hX hLδ hV h other hpV label).trans (read D).symm)
/-- 实际预算图给出同一个闭包临界点。超过该点预算的强度窗口在目标读回该值，
并保留同一初等嵌入、谓词、秩覆盖与可数闭性。额外谓词 D 的其他标签随同传输。 -/
theorem woodin_budget_l (hZFC : M.Models ZFC) {δ f : M.Domain}
    (hd : Woodin_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ)
    (hf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) f δ δ)
    (D : M.Domain) :
    let hZF := ZFC.models_zf_l hZFC
    let I := kp_pair_l (ZF.modelsKP hZF)
    ∃ ω X z A κ β, M.IsOmega ω ∧ V_d I δ X ∧ (∀ a, ¬ M.mem a z) ∧ M.MemberSubset A X ∧
      (∀ a b, Wd_budget_d A z a b ↔ Rd_entry_d a b f) ∧
      (∀ p, (¬ ∃ q, KPair_d M p z q) → (M.mem p A ↔ M.mem p X ∧ M.mem p D)) ∧
      M.mem κ δ ∧ Rd_entry_d κ β f ∧
      (∀ a b, M.mem a κ → Rd_entry_d a b f → M.mem b κ) ∧
      ∀ ν, M.mem ν δ → ∃ L R V N S B i k, M.mem L δ ∧ M.mem κ L ∧ M.mem ν L ∧ M.mem β L ∧
        M.IsRegularCardinal I L ∧ M.IsStrongLimitCardinal I L ∧ V_d I L V ∧
        Wd_closed_strength_d hZF ω κ L X R A V N S B i k ∧
        ∀ b, Wd_budget_d B z κ b ↔ b = β := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨ω, X, hω, hX, strength⟩ := woodin_closed_strength_l hZFC hd
  obtain_dep ⟨ω₀, _, hω₀, hωδ, hδ, _, _, _⟩ := hd
  have eq := hZF.1.eq_of_same_members ω₀ ω (fun x => ⟨hω₀.2 ω hω.1 x, hω.2 ω₀ hω₀.1 x⟩)
  subst ω₀
  obtain_dep ⟨z, hz, hzω⟩ := hω.1.1
  have hzδ := (v_ordinal_l I hX).transitive ω hωδ z hzω
  obtain_dep ⟨A, hA, graph, other⟩ := wd_budget_predicate_l hZF hX hδ.isLimitOrdinal
    (ZF.v_ordinal_mem_l I hZF hX hzδ) (D := D) hf
  obtain_dep ⟨κ, hκ, family⟩ := strength A hA
  obtain_dep ⟨β, hβ, hκβ⟩ := hf.2.2 κ hκ
  have unique {L R V N S B i k} (h : Wd_closed_strength_d hZF ω κ L X R A V N S B i k) :
      ∀ a b c, Wd_budget_d B z a b → Wd_budget_d B z a c → b = c := by
    have hωκ := ed_critical_omega_l I hZF hω h.embedding (v_transitive_l I hX) h.transitive h.critical
    exact wd_budget_unique_l hZF hω (v_transitive_l I hX) h.transitive h.embedding
      (h.critical.fixed z (h.critical.ordinal.transitive ω hωκ z hzω))
      (fun a b c hb hc => hf.1.2 a b c ((graph a b).mp hb) ((graph a c).mp hc))
  have read {L R V N S B i k a b} (hκL : M.mem κ L) (hL : M.IsRegularCardinal I L) (hV : V_d I L V)
      (h : Wd_closed_strength_d hZF ω κ L X R A V N S B i k)
      (ha : M.mem a L) (hb : M.mem b L) (e : Rd_entry_d a b f) : Wd_budget_d B z a b := by
    have ho := hL.isLimitOrdinal.1
    have hωκ := ed_critical_omega_l I hZF hω h.embedding (v_transitive_l I hX) h.transitive h.critical
    have hzL := ho.transitive κ hκL z (h.critical.ordinal.transitive ω hωκ z hzω)
    exact (wd_budget_agree_l hZF hV hL.isLimitOrdinal h (ZF.v_ordinal_mem_l I hZF hV hzL) ha hb).mp
      ((graph a b).mpr e)
  refine_pack ⟨ω, X, z, A, κ, β, hω, hX, hz, hA, graph, other, hκ, ?_, ?_, ?_⟩
  · exact hκβ
  · -- 在覆盖原值的窗口中，原值与其像同时是同一固定输入的目标值。
    intro a b ha hab
    have hbδ := hf.output_mem_of_pairMember hab
    obtain_dep ⟨L, R, V, N, S, B, i, k, _, hκL, hbL, rL, _, hV, h⟩ := family b hbδ
    have haL := rL.isLimitOrdinal.1.transitive κ hκL a ha
    have value := read hκL rL hV h haL hbL hab
    have ht := v_transitive_l I hX
    have hωκ := ed_critical_omega_l I hZF hω h.embedding ht h.transitive h.critical
    have jz := h.critical.fixed z (h.critical.ordinal.transitive ω hωκ z hzω)
    obtain_dep ⟨_, _, _, _, _, _, hi⟩ := h.embedding
    obtain_dep ⟨b', _, jb⟩ := hi.1.1.2.2 b (ZF.v_ordinal_mem_l I hZF hX hbδ)
    have hb' := (wd_budget_map_l hZF hω ht h.transitive h.embedding jz (h.critical.fixed a ha) jb).mp
      ((graph a b).mpr hab)
    have eq := unique h a b b' value hb'
    exact (ed_member_l I hZF hω h.embedding ht h.transitive (eq.symm ▸ jb) h.critical.image).mpr (h.above b hbL)
  · -- 预先提高强度界，保证临界点处的原预算码进入窗口。
    intro ν hν
    have hδo := hδ.isLimitOrdinal.1
    have bound : ∃ t, M.mem t δ ∧ (ν = t ∨ M.mem ν t) ∧ (β = t ∨ M.mem β t) := by
      rcases hδo.wellOrder.linear.compare ν hν β hβ with eq | lt | gt
      · exact ⟨β, hβ, Or.inl (hZF.1.eq_of_same_members ν β eq), Or.inl rfl⟩
      · exact ⟨β, hβ, Or.inr lt, Or.inl rfl⟩
      · exact ⟨ν, hν, Or.inl rfl, Or.inr gt⟩
    obtain_dep ⟨t, ht, hνt, hβt⟩ := bound
    obtain_dep ⟨L, R, V, N, S, B, i, k, hL, hκL, htL, rL, sL, hV, h⟩ := family t ht
    have lower {a} (ha : a = t ∨ M.mem a t) : M.mem a L :=
      ha.elim (fun eq => eq ▸ htL) (rL.isLimitOrdinal.1.transitive t htL a)
    have hβL := lower hβt
    have value := read hκL rL hV h hκL hβL hκβ
    exact_pack ⟨L, R, V, N, S, B, i, k, hL, hκL, lower hνt, hβL, rL, sL, hV, h,
      fun b => ⟨fun hb => unique h κ b β hb value, fun eq => eq.symm ▸ value⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal

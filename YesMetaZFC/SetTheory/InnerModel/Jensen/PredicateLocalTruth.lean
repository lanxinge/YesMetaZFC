import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteWitness
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSyntax
import YesMetaZFC.Model.SetTheory.Internal.SigmaOneDirected
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative

/-! # 相对 Jensen 层中的局部 Σ₁ 真值

原层内的传递集构成有向覆盖。Σ₁ 真值沿这个覆盖反射，在某一传递集上由
完整有限真值表核验。谓词只取该集上的迹，核验所得见证可再上推到原层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

set_predicate Ra_rel_pair_d / ra_rel_pair_m (U B p) in M :=
  ⟪∃ x ∈ U, ∃ y ∈ U, kpair0_sat_l(p, x, y) ∧
    (x ∈ y ∨ Formula.satisfies_extensionalEq_iff_eq(x, y) ∧ x ∈ B)⟫

set_predicate Ra_rel_d / ra_rel_m (U B R) in M :=
  ⟪(∀ p ∈ R, Ra_rel_pair_d(U, B, p)) ∧ ∀ x ∈ U, ∀ y ∈ U,
    (x ∈ y ∨ Formula.satisfies_extensionalEq_iff_eq(x, y) ∧ x ∈ B) → rd_entry0_sat_l(x, y, R)⟫

private theorem ra_rel_pair_delta_l {d} (U B p : Term d) : (ra_rel_pair_m U B p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.disj (.mem ..) (.conj (.atom ..) (.mem ..)))))

theorem ra_rel_delta_l {d} (U B R : Term d) : (ra_rel_m U B R).IsDelta0 :=
  .conj (.forallMem _ (ra_rel_pair_delta_l ..))
    (.forallMem _ (.forallMem _ (.imp (.disj (.mem ..) (.conj (.atom ..) (.mem ..))) (rd_entry0_delta_l ..))))

variable (k : M.Models KP) in
set_predicate Ra_swc_d / ra_swc_m (x U D R W u a i s) in M using k, k.1 :=
  ⟪Formula.satisfies_isTransitive_iff(U) ∧ u ∈ U ∧ x ∈ U ∧ Ra_rel_d(U, D, R) ∧
    Ra_fw_local_d(W, U, R, u, a, i, s, x)⟫

theorem ra_swc_delta_l {d} (x U D R W u a i s : Term d) : (ra_swc_m x U D R W u a i s).IsDelta0 :=
  .conj (Formula.isTransitive_delta0 _) (.conj (.mem ..) (.conj (.mem ..)
    (.conj (ra_rel_delta_l ..) (ra_fw_local_delta_l ..))))

/-- 取谓词迹后，同一个有界矩阵核验内部公式的真值见证。 -/
noncomputable def pr_swc_m {d} (x U D R W u a i s : Term d) : Formula 1 d :=
  .conj (pr_cut_m U D) (pr_base_m (ra_swc_m x U D R W u a i s))

derive_free_closed pr_swc_m

theorem pr_swc_delta_l {d} (x U D R W u a i s : Term d) : Pr_delta_d (pr_swc_m x U D R W u a i s) :=
  .conj (.cut ..) (.pure (ra_swc_delta_l ..))

set_option backward.isDefEq.respectTransparency false in
theorem pr_swc_sat_l (k : M.Models KP) {c C B R : M.Domain}
    (hs : Spred_d (kp_pair_l k) c C B R) (tr : M.TransitiveSet C) {d}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d) (x U D S W u a i s : Term d) :
    Formula.satisfies ρ (pr_swc_m x U D S W u a i s) ↔ Ra_cut_d B (U.eval ρ).val (D.eval ρ).val ∧
      Ra_swc_d k (x.eval ρ).val (U.eval ρ).val (D.eval ρ).val (S.eval ρ).val (W.eval ρ).val (u.eval ρ).val
        (a.eval ρ).val (i.eval ρ).val (s.eval ρ).val := by
  rw [pr_swc_m, Formula.satisfies_conj_iff, pr_cut_term_sat_l _ k hs tr, pr_base_sat_l _ k hs tr _ _ (ra_swc_delta_l ..)]
  exact and_congr Iff.rfl (by simpa only [pr_eval_l] using
    (ra_swc_sat_l k (pr_env_l _ (hs := hs) ρ) x U D S W u a i s))

private theorem Ra_rel_d.edges_l {U B R : M.Domain} (h : Ra_rel_d U B R) (x y : M.Domain) :
    Rd_entry_d x y R ↔ M.mem x U ∧ M.mem y U ∧ (M.mem x y ∨ x = y ∧ M.mem x B) := by
  constructor
  · rintro ⟨p, hp, pr⟩
    obtain_dep ⟨a, ha, b, hb, code, h⟩ := h.1 p pr
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp code
    exact ⟨ha, hb, h⟩
  · exact fun ⟨hx, hy, h'⟩ => h.2 x hx y hy h'

theorem Ra_rel_d.spred_l (Z : M.Models ZF) {U B R : M.Domain} (h : Ra_rel_d U B R)
    (hu : ∃ x, M.mem x U) (sub : M.MemberSubset B U) : ∃ d, Spred_d (kp_pair_l (ZF.modelsKP Z)) d U B R := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨d, S, hs⟩ := spred_exists_l I Z hu sub
  have rel : M.IsSetRelation I R := fun p hp =>
    (h.1 p hp).elim fun x hx => hx.2.elim fun y hy => ⟨x, y, hy.2.1⟩
  have eq := rel.eq_of_pairMember_iff Z.1 hs.1.2.2.1 (fun x y => (h.edges_l x y).trans (hs.2.2 x y).symm)
  exact ⟨d, eq.symm ▸ hs⟩

theorem ra_rel_of_spred_l (Z : M.Models ZF) {d U B R : M.Domain}
    (h : Spred_d (kp_pair_l (ZF.modelsKP Z)) d U B R) : Ra_rel_d U B R := by
  refine ⟨fun p hp => ?_, fun x hx y hy h' => (h.2.2 x y).mpr ⟨hx, hy, h'⟩⟩
  obtain_dep ⟨a, b, tag⟩ := h.1.2.2.1 p hp
  obtain ⟨ha, hb, h⟩ := (h.2.2 a b).mp ⟨p, tag, hp⟩
  exact ⟨a, ha, b, hb, tag, h⟩

/-- 给定载体和谓词迹都属于原层，实际编码关系也属于原层。 -/
theorem ja_rel_mem_l (Z : M.Models ZF) {A α C d U B R : M.Domain} (oa : M.IsOrdinal α)
    (hC : Ja_value_d A α C) (uC : M.mem U C) (bC : M.mem B C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) d U B R) : M.mem R C := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have tr := ja_value_trans_l K hC
  have cl := (ja_value_closed_l K oa hC).1
  have h := ra_rel_of_spred_l Z hs
  obtain_dep ⟨P, pC, prod⟩ := cl.exists_l k .prod uC uC uC
  obtain_dep ⟨V, vC, tv, pV⟩ := ja_transitive_enclosure_l Z hC pC
  obtain_dep ⟨W, wC, tw, sub, hW⟩ := rd_finite_enclosed_l k cl vC tv [U, B] (by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ja_transitive_enclosure_l Z hC uC
    · exact ja_transitive_enclosure_l Z hC bC)
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ ra_rel_pair_m (.bound 2) (.bound 1) .newest
    delta0 := deltaₛ ra_rel_pair_delta_l .. }
  let ρ : Env M 2 := ⟨Fin.cases B (fun _ => U), fun _ => U⟩
  have args : ∀ i, M.mem (ρ.bound i) W := Fin.cases (hW B (by simp)) (fun _ => hW U (by simp))
  obtain_dep ⟨Q, qC, q⟩ := rd_separation_l k cl tr wC tw φ ρ args (sub P pV)
  have sat p : φ.toUnarySchema.denote ρ p ↔ Ra_rel_pair_d U B p := by
    simp only [φ, schema_read, ra_rel_pair_sat_l Z.1]; rfl
  have eq : Q = R := by
    refine Z.1.eq_of_same_members Q R fun p => (q p).trans ⟨?_, ?_⟩
    · rintro ⟨_, hp⟩
      obtain_dep ⟨a, ha, b, hb, tag, h'⟩ := (sat p).mp hp
      obtain_dep ⟨r, code, hr⟩ := h.2 a ha b hb h'
      exact I.unique code tag ▸ hr
    · intro hp
      obtain_dep ⟨a, ha, b, hb, tag, rel⟩ := h.1 p hp
      exact ⟨(prod p).mpr ⟨a, b, ha, hb, tag⟩, (sat p).mpr ⟨a, ha, b, hb, tag, rel⟩⟩
  exact eq ▸ qC

private theorem ja_transitive_cover_l (Z : M.Models ZF) {A α C : M.Domain}
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) :
    ∃ D, M.IsUnionOf C D ∧ (∀ U, M.mem U D ↔ M.mem U C ∧ M.TransitiveSet U) ∧
      ∀ U V, M.mem U D → M.mem V D → ∃ W, M.mem W D ∧ M.MemberSubset U W ∧ M.MemberSubset V W := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K hC
  have cl := (ja_value_closed_l K oa hC).1
  let φ : UnarySchema 0 := { code := closedₛ Formula.isTransitive .newest }
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => C⟩
  obtain_dep ⟨D, hD⟩ := ZF.separation_exists_d Z φ ρ C
  have read U : M.mem U D ↔ M.mem U C ∧ M.TransitiveSet U := (hD U).trans (and_congr_right fun _ => by
    simp only [φ, schema_read, Formula.satisfies_isTransitive_iff]; rfl)
  refine ⟨D, fun x => ⟨?_, fun ⟨U, hu, xu⟩ => tr U ((read U).mp hu).1 x xu⟩, read, ?_⟩
  · intro hx
    obtain_dep ⟨U, hu, trans, xu⟩ := ja_transitive_enclosure_l Z hC hx
    exact ⟨U, (read U).mpr ⟨hu, trans⟩, xu⟩
  · intro U V hu hv
    obtain ⟨uC, tu⟩ := (read U).mp hu
    obtain ⟨vC, tv⟩ := (read V).mp hv
    obtain_dep ⟨W, wC, un⟩ := cl.union_l k uC vC
    exact ⟨W, (read W).mpr ⟨wC, fun a ha b hb => (un b).mpr (((un a).mp ha).elim
      (fun hu => .inl (tu a hu b hb)) (fun hv => .inr (tv a hv b hb)))⟩,
      fun a ha => (un a).mpr (.inl ha), fun a ha => (un a).mpr (.inr ha)⟩

/-- 对原生内部 Σ₁ 码，真见证等价于在原层内选取传递小载体和有界真值证书。 -/
theorem ja_s1_witness_local_l (Z : M.Models ZF) {ω A B α C d R u a i s x l F r : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) d C B R)
    (same : ∀ y, M.mem y C → (M.mem y A ↔ M.mem y B))
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r) (aC : M.mem a C)
    (hu : M.mem u C) (hi : M.mem i ω) (hx : M.mem x C) :
    Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d C u a i s x ↔
      ∃ U, M.mem U C ∧ M.TransitiveSet U ∧ M.mem u U ∧ M.mem x U ∧
        ∃ D, M.mem D C ∧ Ra_cut_d B U D ∧ ∃ S W, M.mem S C ∧ M.mem W C ∧
          Ra_rel_d U D S ∧ Ra_fw_local_d (ZF.modelsKP Z) W U S u a i s x := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K hC
  have cl := ja_value_closed_l K oa hC
  have cutC {U D} (uC : M.mem U C) (cut : Ra_cut_d B U D) : M.mem D C :=
    cl.2 U uC D (ra_cut_iff_l.mpr (fun y => ((ra_cut_iff_l.mp cut) y).trans
      (and_congr_right fun h => (same y (tr U uC y h)).symm)))
  constructor
  · rintro ⟨n, f, g, nw, sf, fill, upd, truth⟩
    have sC := rd_finite_seq_mem_l Z hw cl.1 hu nw sf
    obtain_dep ⟨U₀, u₀C, tu₀, u₀u⟩ := ja_transitive_enclosure_l Z hC hu
    obtain_dep ⟨U, uC, tu, sub, inside⟩ := rd_finite_enclosed_l k cl.1 u₀C tu₀ [s, x] (by
      intro y h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ja_transitive_enclosure_l Z hC sC
      · exact ja_transitive_enclosure_l Z hC hx)
    have us := inside s (by simp)
    have uU := sub u u₀u
    have xU := inside x (by simp)
    have fn : M.IsSetFunctionFromTo I s n U := ⟨sf.1, sf.2.1, fun i hi => by
      obtain_dep ⟨y, _, h⟩ := sf.2.2 i hi
      exact ⟨y, (rd_entry_transitive_l tu us h).2, h⟩⟩
    have gn := upd.function_l I (fill.function_l I fn uU) hi xU
    obtain_dep ⟨Fam, union, fam, dir⟩ := ja_transitive_cover_l Z oa hC
    obtain_dep ⟨V, vF, uv, e, D, S, hv, same', valid⟩ :=
      ha.reflect_l I Z hs union (fun U h => ((fam U).mp h).2) dir ((fam U).mpr ⟨uC, tu⟩) gn truth
    obtain ⟨vC, tv⟩ := (fam V).mp vF
    have cut : Ra_cut_d B V D := ra_cut_iff_l.mpr fun y => ⟨fun h => ⟨hv.2.1 y h, (same' y (hv.2.1 y h)).mp h⟩,
      fun ⟨hy, hb⟩ => (same' y hy).mpr hb⟩
    have dC := cutC vC cut
    have rC := ja_rel_mem_l Z oa hC vC dC hv
    have uv' := uv u uU
    have xv := uv x xU
    have vv : Ssk_wit_d I ω e V u a i s x := ⟨n, f, g, nw, fn.mono_target_l I uv, fill, upd, valid⟩
    obtain_dep ⟨W, wC, cert⟩ := ja_fw_local_l Z hw oa hC vC rC aC hv.1 uv' hi xv vv
    exact ⟨V, vC, tv, uv', xv, D, dC, cut, S, W, rC, wC, ra_rel_of_spred_l Z hv, cert⟩
  · rintro ⟨U, uC, tu, uu, xu, D, _, cut, S, W, _, _, rel, cert⟩
    obtain_dep ⟨e, eu⟩ := rel.spred_l Z ⟨u, uu⟩ (fun y hy => ((ra_cut_iff_l.mp cut) y).mp hy |>.1)
    obtain_dep ⟨n, f, g, nw, sf, fill, upd, p⟩ := cert.witness_l Z hw eu.1 uu hi xu
    have gg := upd.function_l I (fill.function_l I sf uu) hi xu
    have ev := ha.upward_l I Z eu hs tu (tr U uC)
      (fun y hy => ((ra_cut_iff_l.mp cut) y).trans (and_iff_right hy)) gg p
    exact ⟨n, f, g, nw, sf.mono_target_l I (tr U uC), fill, upd, ev⟩

/-- 原生真值测试的统一矩阵接口，供存在量词和同一张证书上的额外检验共同使用。 -/
theorem ja_s1_witness_cert_l (Z : M.Models ZF) {ω A B α C d R u a i s x l F r : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) d C B R)
    (same : ∀ y, M.mem y C → (M.mem y A ↔ M.mem y B))
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r) (aC : M.mem a C)
    (hu : M.mem u C) (hi : M.mem i ω) (hx : M.mem x C) :
    Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d C u a i s x ↔ (∃ U D S W : {y // M.mem y C},
      Ra_cut_d B U.val D.val ∧ Ra_swc_d (ZF.modelsKP Z) x U.val D.val S.val W.val u a i s) := by
  refine (ja_s1_witness_local_l Z hw oa hC hs same ha aC hu hi hx).trans ⟨?_, ?_⟩
  · rintro ⟨U, uC, tr, uu, xu, D, dC, cut, S, W, sC, wC, rel, cert⟩
    exact ⟨⟨U, uC⟩, ⟨D, dC⟩, ⟨S, sC⟩, ⟨W, wC⟩, cut, tr, uu, xu, rel, cert⟩
  · rintro ⟨U, D, S, W, cut, tr, uu, xu, rel, cert⟩
    exact ⟨U.val, U.property, tr, uu, xu, D.val, D.property, cut, S.val, W.val, S.property, W.property, rel, cert⟩

private noncomputable def pr_swt_body_m : Formula 1 9 :=
  pr_swc_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest (.bound 5) (.bound 6) (.bound 7) (.bound 8)

/-- 五个槽依次为取值、默认值、原内部公式、更新位置与有限赋值。 -/
noncomputable def pr_swt_m : Formula 1 5 := rt_exists_m 4 pr_swt_body_m

theorem pr_swt_closed_l : pr_swt_m.FreeClosed :=
  (rt_exists_closed_l _).mpr (pr_swc_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)

theorem pr_swt_sigma1_l : Pr_sigma1_d pr_swt_m :=
  .existsE (.existsE (.existsE (.existsE (.bounded (pr_swc_delta_l ..)))))

/-- 所有合法内部 Σ₁ 码共享同一个层内 Σ₁ 真值式。 -/
theorem pr_swt_read_l (Z : M.Models ZF) {ω A B α c C R n F r : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B R) (same : ∀ y, M.mem y C → (M.mem y A ↔ M.mem y B))
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 5)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω (ρ.bound 2).val n F r) (hi : M.mem (ρ.bound 3).val ω) :
    Formula.satisfies ρ pr_swt_m ↔ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c C
      (ρ.bound 1).val (ρ.bound 2).val (ρ.bound 3).val (ρ.bound 4).val (ρ.bound 0).val := by
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) hC
  simp only [pr_swt_m, rt_exists_m, pr_swt_body_m, Formula.satisfies_exists_iff, pr_swc_sat_l (ZF.modelsKP Z) hs tr]
  exact (ja_s1_witness_cert_l Z hw oa hC hs same ha (ρ.bound 2).property (ρ.bound 1).property hi
    (ρ.bound 0).property (s := (ρ.bound 4).val)).symm

end YesMetaZFC.SetTheory.InnerModel

import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProofCodeOrdinal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalTruth

/-! # 以有限序数参数替换内部公式参数

把原公式码、取值坐标、有限参数列、默认值打包到一个原层元素。有限序数
参数唯一读回该元素，再用局部真值证书核验原公式。原程序可以有非标准有限长度。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private theorem si_pair_inside_l {T p a b : M.Domain} (tr : M.TransitiveSet T) (hp : M.mem p T)
    (code : KPair_d M p a b) : M.mem a T ∧ M.mem b T := by
  obtain_dep ⟨x, hx, ha⟩ := (kpair_union_l M code a).mpr (.inl rfl)
  obtain_dep ⟨y, hy, hb⟩ := (kpair_union_l M code b).mpr (.inr rfl)
  exact ⟨tr x (tr p hp x hx) a ha, tr y (tr p hp y hy) b hb⟩

/-- 容纳所有内部自然数的 rudimentary 闭包也容纳原生内部公式码。 -/
theorem rd_sformula_mem_l (Z : M.Models ZF) {ω C a n F r : M.Domain}
    (hw : M.IsOmega ω) (cl : Rd_closed_d C) (nt : M.MemberSubset ω C)
    (ha : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r) : M.mem a C := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let ow := hw.isOrdinal k
  have ins {o i j q} (ho : Sop_d I q o i j) (iw : M.mem i ω) (jw : M.mem j ω) : M.mem o C := by
    obtain_dep ⟨v, t, tag, hv, ht⟩ := ho
    have vC := cl .opair i j i (nt i iw) (nt j jw) (nt i iw) v (rd_opair_value_l Z.1 hv)
    have tC := nt t (num_mem_l Z.1 hw tag)
    balance [cl, rd_opair_value_l, Z.1]
  have hF := ha.2.1
  have fn : M.IsSetFunctionFromTo I F n C := ⟨hF.2.1.2.1, hF.2.1.2.2, fun i hi => by
    obtain_dep ⟨q, iq⟩ := (hF.2.1.2.2 i).mp hi
    have iw := ow.transitive n hF.1 i hi
    refine ⟨q, ?_, iq⟩
    rcases hF.2.2 i q iq with ⟨j, v, op, hj, hv⟩ | ⟨j, v, op, hj, hv⟩ |
      ⟨j, v, op, hj, hv⟩ | ⟨j, v, op, hj, hv⟩
    · exact ins op hj hv
    · exact ins op hj hv
    · balance [ins, ow.transitive]
    · exact ins op hj (ow.transitive i iw v hv)⟩
  have fC := rd_finite_seq_mem_l Z hw cl (nt n hF.1) hF.1 fn
  exact cl .opair F r F fC (nt r (ow.transitive n hF.1 r ha.2.2)) fC a (rd_opair_value_l Z.1 ha.1)

/-- 合法的原内部有限公式码本身属于每个非空相对层。 -/
theorem ja_sformula_mem_l (Z : M.Models ZF) {ω A α C x a n F r : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (hx : M.mem x C)
    (ha : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r) : M.mem a C := by
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨w, hw', nat⟩ := KPi.exists_omega_l K
  exact rd_sformula_mem_l Z hw (ja_value_closed_l K oa hC).1
    (fun b hb => ja_natural_mem_l Z hC hx ((nat b).mp ((hw'.eq_l Z.1 hw).symm ▸ hb))) ha

variable (k : M.Models KP) in
private set_predicate Ra_skp_check_d / ra_skp_check_m (T z U D S W x) in M using k, k.1 :=
  ⟪Formula.satisfies_isTransitive_iff(U) ∧ x ∈ U ∧ Ra_rel_d(U, D, S) ∧
    ∃ a ∈ T, ∃ p ∈ T, ∃ i ∈ T, ∃ s ∈ T, ∃ u ∈ U,
      kpair0_sat_l(z, a, p) ∧ rd_triple0_sat_l(p, i, s, u) ∧ Ra_fw_local_d(W, U, S, u, a, i, s, x)⟫

private theorem ra_skp_check_delta_l {n} (T z U D S W x : Term n) : (ra_skp_check_m T z U D S W x).IsDelta0 :=
  .conj (Formula.isTransitive_delta0 _) <| .conj (.mem ..) <| .conj (ra_rel_delta_l ..) <|
    .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .conj (kpair0_delta_l ..) <| .conj (rd_triple0_delta_l ..) (ra_fw_local_delta_l ..)

private noncomputable def pr_skp_mat_m : Formula 1 10 :=
  .conj (pr_cut_m (.bound 6) (.bound 4)) (.conj (pr_cut_m (.bound 3) (.bound 2))
    (pr_base_m (.conj (ra_si_name_m (.bound 4) (.bound 6) (.bound 5) (.bound 9) (.bound 7))
      (ra_skp_check_m (.bound 6) (.bound 7) (.bound 3) (.bound 2) (.bound 1) .newest (.bound 8)))))

noncomputable def pr_skp_m : Formula 1 2 :=
  .existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE pr_skp_mat_m)))))))

theorem pr_skp_closed_l : pr_skp_m.FreeClosed :=
  ⟨pr_cut_closed_l _ _ rfl rfl, pr_cut_closed_l _ _ rfl rfl,
    pr_base_closed_l _ ⟨ra_si_name_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
      ra_skp_check_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl⟩⟩

theorem pr_skp_sigma1_l : Pr_sigma1_d pr_skp_m :=
  .existsE <| .existsE <| .existsE <| .existsE <| .existsE <| .existsE <| .existsE <| .existsE <|
    .bounded (.conj (.cut ..) (.conj (.cut ..) (.pure (.conj (ra_si_name_delta_l ..) (ra_skp_check_delta_l ..)))))

private theorem pr_skp_mat_sat_l (Z : M.Models ZF) {e C B R : M.Domain}
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) e C B R) (tr : M.TransitiveSet C)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 10) :
    Formula.satisfies ρ pr_skp_mat_m ↔
      Ra_cut_d B (ρ.bound 6).val (ρ.bound 4).val ∧ Ra_cut_d B (ρ.bound 3).val (ρ.bound 2).val ∧
      Ra_si_name_d (ρ.bound 4).val (ρ.bound 6).val (ρ.bound 5).val (ρ.bound 9).val (ρ.bound 7).val ∧
      Ra_skp_check_d (ZF.modelsKP Z) (ρ.bound 6).val (ρ.bound 7).val (ρ.bound 3).val
        (ρ.bound 2).val (ρ.bound 1).val (ρ.bound 0).val (ρ.bound 8).val := by
  let k := ZF.modelsKP Z
  simp only [pr_skp_mat_m, Formula.satisfies_conj_iff, pr_cut_term_sat_l (kp_pair_l k) k hs tr]
  rw [pr_base_sat_l (kp_pair_l k) k hs tr _ _ (.conj (ra_si_name_delta_l ..) (ra_skp_check_delta_l ..))]
  simp only [Formula.satisfies_conj_iff, ra_si_name_sat_l k, ra_skp_check_sat_l k]
  rfl

/-- 任何原生 Σ₁ 见证公式的所有集合参数都可用单个有限序数集替换。 -/
theorem ja_skp_ordinal_l (Z : M.Models ZF) {ω A B α C d R u a i s l F r : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) d C B R)
    (same : ∀ y, M.mem y C → (M.mem y A ↔ M.mem y B))
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r)
    (hu : M.mem u C) (hi : M.mem i ω) (ss : M.mem s C) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ p, M.mem p C ∧ Finite_d I ω p ∧ (∀ b, M.mem b p → M.IsOrdinal b) ∧
      ∀ ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 2, (ρ.bound 1).val = p →
        (Formula.satisfies ρ pr_skp_m ↔ Ssk_wit_d I ω d C u a i s (ρ.bound 0).val) := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have tr := ja_value_trans_l K hC
  have cl := ja_value_closed_l K oa hC
  obtain_dep ⟨w, hw', nat⟩ := KPi.exists_omega_l K
  have iC := ja_natural_mem_l Z hC hu ((nat i).mp ((hw'.eq_l Z.1 hw).symm ▸ hi))
  have aC := ja_sformula_mem_l Z hw oa hC hu ha.1
  obtain_dep ⟨v, hv⟩ := pc_triple_exists_l k i s u
  have vC := cl.1 .triple i s u iC ss hu v (rd_triple_value_l Z.1 hv)
  obtain_dep ⟨z, hz⟩ := I.total a v
  have zC := cl.1 .opair a v a aC vC aC z (rd_opair_value_l Z.1 hz)
  obtain_dep ⟨p, pC, fin, ord, T, tC, V, v'C, name⟩ := ra_si_name_cover_l Z hw oa hC zC
  have cert := name.congr_l Z (fun y hy => same y (tr T tC y hy))
  have read (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 2) (z T V D U J S W : {x // M.mem x C}) :
      Formula.satisfies ((((((((ρ.push z).push T).push V).push D).push U).push J).push S).push W) pr_skp_mat_m ↔
      Ra_cut_d B T.val D.val ∧ Ra_cut_d B U.val J.val ∧
      Ra_si_name_d D.val T.val V.val (ρ.bound 1).val z.val ∧
      Ra_skp_check_d k T.val z.val U.val J.val S.val W.val (ρ.bound 0).val :=
    pr_skp_mat_sat_l Z hs tr _
  refine ⟨p, pC, fin, ord, fun ρ eq => ?_⟩
  have locality := ja_s1_witness_local_l Z (s := s) hw oa hC hs same ha aC hu hi (ρ.bound 0).property
  simp only [pr_skp_m, Formula.satisfies_exists_iff]
  constructor
  · rintro ⟨z', T', V', D, U, J, S, W, h⟩
    obtain_dep ⟨cut, cut', h, tu, xu, rel, a', _, v', _, i', _, s', _, u', uu, code, triple, fw⟩ :=
      (read ρ z' T' V' D U J S W).mp h
    have h' := h.congr_l Z (fun y hy => ((ra_cut_iff_l.mp cut) y).trans (and_iff_right hy))
    have zz : z'.val = z := ra_si_name_unique_l Z hw (eq ▸ h') cert
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M (zz ▸ code) hz
    obtain ⟨rfl, rfl, rfl⟩ := pc_triple_inj_l triple hv
    exact locality.mpr ⟨U.val, U.property, tu, uu, xu, J.val, J.property, cut', S.val, W.val, S.property, W.property, rel, fw⟩
  · intro p
    obtain_dep ⟨U, uC, tu, uu, xu, J, jC, cut', S, W, sC, wC, rel, fw⟩ := locality.mp p
    obtain_dep ⟨D, cut⟩ := ra_cut_exists_l k B T
    have dC := cl.2 T tC D (ra_cut_iff_l.mpr (fun y => ((ra_cut_iff_l.mp cut) y).trans
      (and_congr_right fun h => (same y (tr T tC y h)).symm)))
    have name' := cert.congr_l Z (fun y hy => (((ra_cut_iff_l.mp cut) y).trans (and_iff_right hy)).symm)
    have ⟨tT, zT⟩ := cert.output_l
    have ⟨aT, vT⟩ := si_pair_inside_l tT zT hz
    obtain ⟨q, hq, ht⟩ := hv
    have ⟨iT, qT⟩ := si_pair_inside_l tT vT ht
    have ⟨sT, _⟩ := si_pair_inside_l tT qT hq
    exact ⟨⟨z, zC⟩, ⟨T, tC⟩, ⟨V, v'C⟩, ⟨D, dC⟩, ⟨U, uC⟩, ⟨J, jC⟩, ⟨S, sC⟩, ⟨W, wC⟩,
      (read ρ _ _ _ _ _ _ _ _).mpr ⟨cut, cut', eq.symm ▸ name', tu, xu, rel, a, aT, v, vT,
        i, iT, s, sT, u, uu, hz, ⟨q, hq, ht⟩, fw⟩⟩

end YesMetaZFC.SetTheory.InnerModel

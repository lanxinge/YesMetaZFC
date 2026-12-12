import YesMetaZFC.SetTheory.Ord.Code.FiniteCertificate
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Finite
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCompile

/-! # 相对 Jensen 层内的自然数列解码

有限方块、坍塌图和折叠历史皆在原 Jensen 层内。一个自然数参数即可用同一
内部 Σ₁ 公式唯一指定一整条内部有限自然数列，包括非标准有限长度。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
theorem rd_nat_square_mem_l {ω C t X η P : M.Domain} (hw : M.IsOmega ω) (tr : M.TransitiveSet C)
    (cl : Rd_closed_d C) (nt : M.MemberSubset ω C) (tw : M.mem t ω) (sq : Oc_square_d t X η P) :
    M.mem X C ∧ M.mem η C ∧ M.mem P C := by
  let k := ZF.modelsKP Z
  have tc := nt t tw
  have ow := hw.isOrdinal k
  have prod := (oc_grid_read_l Z.1 (KP.exists_pair k)).mp sq.2.1
  obtain_dep ⟨U, hU, u⟩ := cl.exists_l k .prod tc tc tc
  have product : M.IsCartesianProduct I U t t := fun p => (u p).trans
    ⟨fun ⟨a, b, ha, hb, hp⟩ => ⟨a, ha, b, hb, hp⟩, fun ⟨a, ha, b, hb, hp⟩ => ⟨a, b, ha, hb, hp⟩⟩
  have eq : U = X := Z.1.eq_of_same_members U X fun p => (product p).trans (prod p).symm
  have xC : M.mem X C := eq ▸ hU
  have finiteT : Finite_d I ω t := ⟨t, tw, ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
  have finiteX := ZF.finite_product_l I Z hw finiteT finiteT prod
  have f := fn0_function_l k sq.2.2.2.1
  have onto : M.IsSetSurjectiveOnto I P X η := sq.2.2.2.2.1
  have finiteη := ZF.finite_image_l I Z hw finiteX f onto
  have inc : M.MemberSubset η ω := by
    intro d hd
    obtain_dep ⟨p, hp, pd⟩ := onto d hd
    obtain_dep ⟨a, ha, b, hb, tag⟩ := (prod p).mp hp
    exact oc_pair_natural_l I Z hw (ow.transitive t tw a ha) (ow.transitive t tw b hb)
      ((sq.codes_l Z a b d).mpr ⟨p, hp, tag, pd⟩).1
  have ηC := rd_finite_mem_l Z hw cl tc finiteη (fun a ha => nt a (inc a ha))
  obtain_dep ⟨V, vC, v⟩ := cl.exists_l k .prod xC ηC ηC
  have prod' : M.IsCartesianProduct I V X η := fun p => (v p).trans
    ⟨fun ⟨a, b, ha, hb, hp⟩ => ⟨a, ha, b, hb, hp⟩, fun ⟨a, ha, b, hb, hp⟩ => ⟨a, b, ha, hb, hp⟩⟩
  have sub : M.MemberSubset P V := fun p hp => (prod' p).mpr (sq.2.2.2.1.1 p hp)
  have finiteP := ZF.finite_subset_l I Z (ZF.finite_product_l I Z hw finiteX finiteη prod') sub
  exact ⟨xC, ηC, rd_finite_mem_l Z hw cl tc finiteP (fun p hp => tr V vC p (sub p hp))⟩

/-- 局部证书的所有存在见证都可在原层取到。 -/
theorem ja_nat_seq_cert_l {ω A α C n s c : M.Domain} (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (hC : Ja_value_d A α C) (hc : M.mem c C) (hf : M.IsSetFunctionFromTo I s n ω)
    (hn : M.mem n ω) (code : Oc_seq_d I ω s c) :
    ∃ t X η P H, M.mem t C ∧ M.mem X C ∧ M.mem η C ∧ M.mem P C ∧ M.mem H C ∧ Oc_nat_seq_d t X η P H s c := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K hC
  have cl := (ja_value_closed_l K oa hC).1
  obtain_dep ⟨w, hw', nat⟩ := KPi.exists_omega_l K
  have nt : M.MemberSubset ω C := fun i hi => ja_natural_mem_l Z hC hc ((nat i).mp ((hw'.eq_l Z.1 hw).symm ▸ hi))
  obtain_dep ⟨t, X, η, P, H, tw, cert⟩ := code.finite_certificate_l Z hw hf hn
  obtain ⟨xC, ηC, pC⟩ := rd_nat_square_mem_l Z hw tr cl nt tw cert.2.1
  have hH : M.mem H C := by
    obtain_dep ⟨n, _, m, mt, _, _, hg, _⟩ := cert.2.2
    exact rd_finite_seq_mem_l Z hw cl hc (hw.transitive k t tw m mt)
      ((fn0_function_l k hg).mono_target_l I (fun y yt => nt y (hw.transitive k t tw y yt)))
  exact ⟨t, X, η, P, H, nt t tw, xC, ηC, pC, hH, cert⟩

private noncomputable def pr_nat_seq_m : Formula 1 2 :=
  .existsE (.existsE (.existsE (.existsE (.existsE (pr_base_m
    (oc_nat_seq_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest (.bound 5) (.bound 6)))))))

private theorem pr_nat_seq_closed_l : pr_nat_seq_m.FreeClosed :=
  pr_base_closed_l _ (oc_nat_seq_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl)

private theorem pr_nat_seq_s1_l : Pr_sigma1_d pr_nat_seq_m :=
  .existsE (.existsE (.existsE (.existsE (.existsE (.bounded (.pure (oc_nat_seq_delta_l ..)))))))

private theorem pr_nat_seq_sat_l {ω A B α C R e : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (hs : Spred_d I e C B R)
    (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 2) :
    Formula.satisfies ρ pr_nat_seq_m ↔ Oc_seq_d I ω (ρ.bound 0).val (ρ.bound 1).val ∧
      ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo I (ρ.bound 0).val n ω := by
  let k := ZF.modelsKP Z
  let tr := ja_value_trans_l (ZF.models_kpi_l Z) hC
  have read (t X η P H : {x // M.mem x C}) :
      Formula.satisfies (((((ρ.push t).push X).push η).push P).push H)
        (pr_base_m (oc_nat_seq_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest (.bound 5) (.bound 6))) ↔
      Oc_nat_seq_d t.val X.val η.val P.val H.val (ρ.bound 0).val (ρ.bound 1).val := by
    rw [pr_base_sat_l I k hs tr _ _ (oc_nat_seq_delta_l ..), oc_nat_seq_sat_l k]
    rfl
  simp only [pr_nat_seq_m, Formula.satisfies_exists_iff]
  constructor
  · rintro ⟨t, X, η, P, H, h⟩
    have cert := (read t X η P H).mp h
    have code := (cert.sound_l Z hw).1
    obtain_dep ⟨w, hw', nat⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
    have tw : M.mem t.val ω := (hw'.eq_l Z.1 hw) ▸ (nat t.val).mpr cert.1
    obtain_dep ⟨n, nt, m, _, _, fn, _⟩ := cert.2.2
    exact ⟨code, n, hw.transitive k _ tw n nt,
      (fn0_function_l k fn).mono_target_l I (fun y yt => hw.transitive k _ tw y yt)⟩
  · rintro ⟨code, n, hn, hf⟩
    obtain_dep ⟨t, X, η, P, H, ht, hx, he, hp, hh, cert⟩ :=
      ja_nat_seq_cert_l Z hw oa hC (ρ.bound 1).property hf hn code
    exact ⟨⟨t, ht⟩, ⟨X, hx⟩, ⟨η, he⟩, ⟨P, hp⟩, ⟨H, hh⟩, (read _ _ _ _ _).mpr cert⟩

/-- 一个实际的内部 Σ₁ 公式读回自然数列。唯一性为原有限列编码的单射性。 -/
theorem ja_nat_seq_internal_l {ω : M.Domain} (hw : M.IsOmega ω) :
    ∃ a n F r u v, Ss1_formula_d I ω a n F r ∧ Num_d 0 u ∧ Num_d 1 v ∧
      ∀ {e α C A B R f b x}, M.IsOrdinal α → Ja_value_d A α C → Spred_d I e C B R →
        M.IsSetFunctionFromTo I f ω C → M.PairMember I v b f → M.PairMember I u x f →
        (Satisfies_d I ω e a f ↔ Oc_seq_d I ω x b ∧ ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo I x n ω) := by
  obtain_dep ⟨a, n, F, r, v, ha, hv, h⟩ := pr_s1_code_l I Z hw pr_nat_seq_s1_l pr_nat_seq_closed_l
  refine ⟨a, n, F, r, v 0, v 1, ha, hv 0, hv 1, fun {e α C A B R f b x} oa hC hs hf hb hx => ?_⟩
  let y : {z // M.mem z C} := ⟨x, hf.output_mem_of_pairMember hx⟩
  let z : {z // M.mem z C} := ⟨b, hf.output_mem_of_pairMember hb⟩
  let ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 2 := ⟨Fin.cases y (fun _ => z), fun _ => y⟩
  have par : ∀ i, M.PairMember I (v i) (ρ.bound i).val f := Fin.cases hx (Fin.cases hb (fun i => Fin.elim0 i))
  exact (h.sat_l I Z ha.1 hs (ja_value_trans_l (ZF.models_kpi_l Z) hC) hf ρ par).trans
    (pr_nat_seq_sat_l Z hw oa hC hs ρ)

end YesMetaZFC.SetTheory.InnerModel

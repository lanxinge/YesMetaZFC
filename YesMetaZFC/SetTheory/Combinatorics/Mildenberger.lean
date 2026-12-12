import YesMetaZFC.SetTheory.Combinatorics.CanjarRun
import YesMetaZFC.SetTheory.Combinatorics.NearCoherenceSplitting
import YesMetaZFC.SetTheory.Combinatorics.SplittingFusion
import YesMetaZFC.SetTheory.Card.Cofinality.Existence

/-! # Mildenberger 的不等式 s ≤ cf(d) -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project FilterZF
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 若 cf(d)<s，先构造两个低共尾度超滤子，再在支配数规模的见证族上逐项分离其投影。
    Blass–Mildenberger 的近相干定理与这些分离证书矛盾。 -/
theorem ev_s_le_cf_d_l (Z : M.Models ZFC) {ω P N s d δ} (hw : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hN : M.IsFunctionSpace I N ω ω)
    (sc : M.IsCardinal I s) (dc : M.IsCardinal I d) (split : Sp_s_d I ω P s)
    (hd : Ev_d_d I ω N d) (cf : M.IsCofinality I δ d) : M.CardinalLessOrEqual I s δ := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  rcases KP.ordinal_trichotomy_l K sc.1 cf.isCardinal.1 with eq | lt | δs
  · exact ZF.exists_inclusionInjection h I (eq ▸ fun _ h => h)
  · balance [ZF.exists_inclusionInjection, cf.isCardinal.1.transitive]
  exfalso
  have wd := ev_d_gt_omega_l I h hw hN dc hd
  have ws := sp_s_gt_omega_l I Z hw hP sc split
  have sd := ev_s_le_d_l I Z hw hP hN sc dc split hd
  have δd := (sc.eq_or_mem_of_cardinalLessOrEqual h I dc sd).elim (fun e => e ▸ δs)
    (fun lt => dc.1.transitive s lt δ δs)
  have di : M.IsInfiniteCardinal I ω d := ⟨dc, ZF.exists_inclusionInjection h I (dc.1.transitive ω wd)⟩
  obtain ⟨U, HU, hu, uf, domU, us⟩ := ev_canjar_exists_l I Z hw hP hN dc hd cf
  obtain ⟨D, e, dom, en, onto⟩ := ev_dom_enum_l I h hN hd
  have dn := dom.1
  have eN : M.IsSetFunctionFromTo I e d N := ⟨en.1, en.2.1, fun i hi =>
    (en.2.2 i hi).imp fun f hf => ⟨dn f hf.1, hf.2⟩⟩
  have ds := ZF.ordinal_image_bound_l I h dc.1 (ZF.exists_inclusionInjection h I (fun _ h => h)) en onto
  obtain ⟨L, ⟨g, hg⟩, typed, near⟩ := ev_near_witnesses_l I Z hw hP hN di dom ds
  obtain ⟨idω, idf⟩ := ZF.exists_identityBijection h I ω
  obtain ⟨f₀, _, ff, ft, _⟩ := ev_adjacent_rounds_l I Z hw idf.1.1
  obtain ⟨V₀, vf₀, _⟩ := fi_push_ultra_l I h ff hu
  obtain ⟨t₀, tL, _⟩ := near U U f₀ hu hu uf uf ⟨ff, ft, V₀, vf₀, vf₀⟩
  obtain ⟨l, lf, back⟩ := ZF.injection_retract_l I h hg (fun _ h => h) tL
  have lo : M.IsSetSurjectiveOnto I l d L := fun t ht =>
    (hg.1.2.2 t ht).imp fun i it => ⟨it.1, back t i it.2⟩
  obtain ⟨Seed, B, init, proper, free, basis, size, tails⟩ := ev_tail_base_l I h hw
  obtain ⟨F, seq, mark⟩ := ev_mildenberger_run_l I Z hw hN dc hd δd eN hu uf domU us lf.1
    (fun _ t it => typed t (lf.output_mem_of_pairMember it)) init proper free basis size tails
  obtain ⟨V, HV, hv, vf, domV, vs, extend⟩ := ev_cof_finish_l I Z hw hP hN cf dom onto init proper free tails seq
  obtain ⟨μ, μs, μi, ⟨u, uu⟩, _⟩ := ZF.common_cardinal_l I h sc.1 ws δs δs
  obtain ⟨a, ha⟩ := us
  obtain ⟨b, hb⟩ := vs
  obtain ⟨t, common⟩ := ev_small_cof_near_l I Z hw hP hN split μs μi hu hv uf vf domU domV
    (ZF.exists_compositionInjection h I ha uu) (ZF.exists_compositionInjection h I hb uu)
  obtain ⟨t', tl, _, _, Q, qu, qv⟩ := near U V t hu hv uf vf common
  obtain ⟨i, id, it⟩ := lo t' tl
  obtain ⟨p, B', g', row⟩ := ev_cof_at_l I seq id
  have avoided := ev_avoid_projection_mono_l I (extend i p B' g' row) (mark i p B' g' t' row it)
  exact ev_avoid_projection_ne_l I h avoided hv.2.1 hv.1 qu qv rfl

/-- s=c 时，s ≤ cf(d) ≤ d ≤ c 全部取等号，故连续统正则。 -/
theorem ev_split_continuum_regular_l (Z : M.Models ZFC) {ω P c} (hw : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hc : M.IsCardinalOf I c P) (split : Sp_s_d I ω P c) : M.IsRegularCardinal I c := by
  let h := ZFC.models_zf_l Z
  obtain ⟨N, hN⟩ := ZF.exists_functionSpace h I ω ω
  obtain ⟨d, dc, hd⟩ := ev_d_exists_l I Z hw hN
  have wd := ev_d_gt_omega_l I h hw hN dc hd
  have di : M.IsInfiniteCardinal I ω d := ⟨dc, ZF.exists_inclusionInjection h I (dc.1.transitive ω wd)⟩
  have lim := ZF.infiniteCardinal_isLimitOrdinal h I hw (ZF.omega_cardinal_l I h hw) di
  obtain ⟨δ, cf⟩ := ZF.cofinality_exists_l I h lim
  have cd := ev_s_le_cf_d_l I Z hw hP hN hc.1 dc split hd cf
  have dc' := ev_d_le_continuum_l I h hw hN hP hc dc hd
  have δd : M.CardinalLessOrEqual I δ d := (cf.minimal (lim.hasCofinalOrdinalSequence_self h I)).elim
    (fun e => ZF.exists_inclusionInjection h I (e ▸ fun _ h => h))
    (fun lt => ZF.exists_inclusionInjection h I (dc.1.transitive δ lt))
  obtain ⟨a, ha⟩ := cd
  obtain ⟨b, hb⟩ := δd
  obtain ⟨f, hf⟩ := dc'
  have eq := dc.eq_of_equinumerous h I hc.1 (ZF.equinumerous_of_cardinalLessOrEqual h I ⟨f, hf⟩
    (ZF.exists_compositionInjection h I ha hb))
  have eq' := cf.isCardinal.eq_of_equinumerous h I hc.1 (ZF.equinumerous_of_cardinalLessOrEqual h I
    (ZF.exists_compositionInjection h I hb hf) ⟨a, ha⟩)
  subst d
  subst δ
  exact cf

end YesMetaZFC.SetTheory.Combinatorics

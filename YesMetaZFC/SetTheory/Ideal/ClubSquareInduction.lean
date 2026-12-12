import YesMetaZFC.SetTheory.Ideal.ClubSquareTailLarge

/-! # Shelah 引理 4.4：对小共尾度极限序数的归纳 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Oc_shelah_ind_d / oc_shelah_ind_m (ω κ ν T G α) in M using I :=
  ⟪α ∈ T → Formula.satisfies_isLimitOrdinal_iff(α) → ∃ E, Oc_shelah_ready_d(ω,κ,ν,T,G,α,E)⟫

/-- Shelah 的闭集候选在一个 club 的层上给出小共尾度极限点所需的相容性。 -/
theorem oc_shelah_ready_l (Z : M.Models ZFC) {ω κ ν T G R z}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
    (sc : M.IsHartogsNumber I ν κ) (Tt : Oc_small_ordinals_d I κ ν T)
    (gf : M.IsSetFunctionFromTo I G ν R) (gd : ∀ α F, M.PairMember I α F G → Oc_shelah_series_d I κ z α F) :
    ∀ α, M.mem α T → M.IsLimitOrdinal α → ∃ E, Oc_shelah_ready_d I ω κ ν T G α E := by
  classical
  let h := ZFC.models_zf_l Z
  let kp := ZF.modelsKP h
  let ko := reg.isCardinal.1
  let no := sc.1
  let φ : UnarySchema 5 := {code := closedₛ (oc_shelah_ind_m (𝒞 := 𝒞)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push κ |>.push ν |>.push T |>.push G
  have sat α : φ.denote ρ α ↔ Oc_shelah_ind_d I ω κ ν T G α := readₛ oc_shelah_ind_sat_l I h.1 ..
  obtain ⟨D,dd⟩ := ZF.separation_exists_d h φ.neg ρ ν
  have bad α := (dd α).trans (and_congr_right fun _ => not_congr (sat α))
  have none : ¬ ∃ α, M.mem α D := by
    intro ex
    obtain ⟨α,ad,least⟩ := no.least_eq_l h.1 (fun α ad => ((bad α).mp ad).1) ex
    obtain ⟨αν,wrong⟩ := (bad α).mp ad
    have ao := no.mem αν
    have prior β (βα : M.mem β α) : Oc_shelah_ind_d I ω κ ν T G β :=
      Classical.byContradiction fun failed =>
        (least β ((bad β).mpr ⟨no.transitive α αν β βα,failed⟩)).elim
          (fun e => KP.mem_irrefl_d kp α (e ▸ βα))
          (fun h => KP.mem_irrefl_d kp α (ao.transitive β βα α h))
    apply wrong
    intro at' lim
    rcases oc_omega_tail_cases_l I h hw lim with ⟨b,bα,empty | bl,sum⟩ | dense
    · balance [oc_shelah_omega_small_ready_l, (Or.inl empty)]
    · by_cases bt : M.mem b T
      · exact oc_shelah_omega_small_ready_l I Z hw wk reg no αν bα sum Tt gf gd
          (Or.inr ⟨bl,prior b bα bt bl⟩)
      · obtain ⟨η,cf⟩ := ZF.cofinality_exists_l I h bl
        have bν := no.transitive α αν b bα
        have e : η = κ := by
          rcases KP.ordinal_trichotomy_l kp cf.isCardinal.1 ko with e | lt | gt
          · exact e
          · exact (bt ((Tt b).mpr ⟨bν,(oc_short_limit_cf_l I Z ko cf).mpr lt⟩)).elim
          · obtain ⟨e,ei⟩ := (sc.2 b bl.1).mp bν
            obtain ⟨f,fc⟩ := cf.hasCofinalSequence
            exact (ZF.cardinal_not_le_member_l I h cf.isCardinal gt
              (ZF.exists_compositionInjection h I (fc.isSetInjectionFromTo h I) ei)).elim
        exact oc_shelah_omega_large_ready_l I Z hw wk reg no αν bα sum (e ▸ cf) Tt gf gd prior
    · obtain ⟨η,cf⟩ := ZF.cofinality_exists_l I h lim
      exact oc_shelah_no_tail_ready_l I Z hw wk reg no αν cf
        ((oc_short_limit_cf_l I Z ko cf).mp ((Tt α).mp at').2) Tt gf gd dense prior
  intro α at' lim
  have good : Oc_shelah_ind_d I ω κ ν T G α :=
    Classical.byContradiction fun h => none ⟨α,(bad α).mpr ⟨((Tt α).mp at').1,h⟩⟩
  exact good at' lim

end YesMetaZFC.SetTheory.Ideal

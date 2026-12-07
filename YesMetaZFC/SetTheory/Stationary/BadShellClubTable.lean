import YesMetaZFC.SetTheory.Stationary.BadShellReflection

/-! # 同一秩窗中的可数避免函数表 -/

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

/-- 将所有截迹及其避免函数选成同一张内部表，供大壳整体携带。 -/
theorem bh_woodin_club_table_l {ω δ V A J a : M.Domain} (hω : M.IsOmega ω)
    (hd : Woodin_d I δ) (rank : V_d I δ V) (ha : M.mem a V)
    (fn : M.IsSetFunctionFromTo I A ω J)
    (tasks : ∀ n D, M.PairMember I n D A → Ct_predense_d I ω V D) :
    ∃ κ K U T C Q H, M.mem κ δ ∧ Measurable_d I κ ∧ V_d I κ K ∧ M.mem a K ∧
      M.IsPowerSetOf U K ∧ Fseq_space_d I ω U T ∧ M.IsCartesianProduct I Q U C ∧ M.IsSetFunctionFromTo I H ω Q ∧
      ∀ n D p, M.PairMember I n D A → M.PairMember I n p H →
        ∃ E F, KPair_d M p E F ∧ Sp_inter_d D K E ∧ M.IsSetFunctionFromTo I F T U ∧
          ∀ Z, Bh_elem_d I ω U Z → M.CardinalLessOrEqual I Z ω → M.mem κ Z → M.mem E Z →
            Fs_closed_d I ω F Z → Bh_extension_d I ω κ K U E Z := by
  obtain_dep ⟨κ,K,U,hκ,meas,rankK,haK,pow,reflect⟩ :=
    bh_woodin_common_reflect_l hZFC hω hd rank ha fn tasks
  obtain_dep ⟨T,fs⟩ := ZF.fseq_space_exists_l I Z₀ hω U
  obtain_dep ⟨B,hB⟩ := ZF.exists_functionSpace Z₀ I T U
  obtain_dep ⟨Q,hQ⟩ := ZF.exists_cartesianProduct Z₀ I U B
  let ρ : Env M 6 :=
    ⟨Fin.cases A (Fin.cases T (Fin.cases U (Fin.cases K (Fin.cases κ (fun _ => ω))))),fun _ => A⟩
  let φ : BinarySchema 6 := {
    code := closedₛ .existsE (.existsE (.existsE
      (.conj (Formula.orderedPairMem kpair_convention_l (.bound 4) (.bound 2) (.bound 5))
        (.conj (kpair0_m (.bound 3) (.bound 1) .newest)
          (.conj (sp_inter_m (.bound 2) (.bound 8) (.bound 1))
            (.conj (Formula.isFunctionFromTo kpair_convention_l .newest (.bound 6) (.bound 7))
              (.forallE (.imp
                (bh_bad_m (𝒞 := kpair_convention_l) (.bound 11) (.bound 10)
                  (.bound 9) (.bound 8) (.bound 2) .newest)
                (.neg (fs_closed_m (𝒞 := kpair_convention_l) (.bound 11) (.bound 1) .newest)))))))))) }
  have read n p : φ.denote ρ n p ↔ ∃ D E F, M.PairMember I n D A ∧
      KPair_d M p E F ∧ Sp_inter_d D K E ∧ M.IsSetFunctionFromTo I F T U ∧
      ∀ Z, Bh_bad_d I ω κ K U E Z → ¬ Fs_closed_d I ω F Z := by
    simp only [φ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_orderedPairMem_iff I, kpair0_sat_l Z₀.1, sp_inter_sat_l,
      Formula.satisfies_isFunctionFromTo_iff I Z₀.1, Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff, Formula.satisfies_neg_iff, bh_bad_sat_l I Z₀.1, fs_closed_sat_l I Z₀.1]
    rfl
  obtain_dep ⟨H,hH,spec⟩ := ZFC.uniformize_formula_l I hZFC φ ρ (X := ω) (Y := Q) (by
    intro n hn
    obtain_dep ⟨D,_,hD⟩ := fn.2.2 n hn
    obtain_dep ⟨E,C,S,F,hE,hC,hS,hF,avoid,_⟩ := reflect n D hD
    have eq := Z₀.1.eq_of_same_members S T (fun x => (hS x).trans (fs x).symm)
    subst S
    obtain_dep ⟨p,hp⟩ := (kp_pair_l (ZF.modelsKP Z₀)).total E F
    have he := (pow E).mpr (fun x hx => ((hE x).mp hx).1)
    exact ⟨p,(hQ p).mpr ⟨E,he,F,(hB F).mpr hF,hp⟩,
      (read n p).mpr ⟨D,E,F,hD,hp,hE,hF,fun Z hZ => avoid Z ((hC Z).mpr hZ)⟩⟩)
  refine_pack ⟨κ,K,U,T,B,Q,H,hκ,meas,rankK,haK,pow,fs,hQ,hH,fun n D p hD hp => ?_⟩
  obtain_dep ⟨D',E,F,hD',pair,inter,club,avoid⟩ := (read n p).mp (spec n p hp)
  have eq := fn.1.2 n D D' hD hD'
  subst D'
  exact_pack ⟨E,F,pair,inter,club,fun Z elem small hk he closed =>
    Classical.byContradiction fun no => avoid Z ⟨elem,small,hk,he,no⟩ closed⟩

end YesMetaZFC.SetTheory.Stationary

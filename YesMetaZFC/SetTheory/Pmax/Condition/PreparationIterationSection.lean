import YesMetaZFC.SetTheory.Pmax.Condition.PreparationLargeTheory
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationIterationUniform
import YesMetaZFC.SetTheory.Pmax.Iteration.SectionTheory
import YesMetaZFC.SetTheory.Pmax.Hull.LosSource
import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperBudgetStep
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence

/-! # 迫后大壳的任意正则候选截面 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 对每个实际正则遗传截面成立的句子，在整个大壳中可限制到其内部候选。 -/
theorem co_section_valid_l (s : Sentence)
    (valid : Il_regular_sentence_d.{u} s) :
    Co_large_sentence_d.{u} (co_section_sentence_l s) := by
  intro F CF ω θ H hw wθ lim strong layer nH
  let Z := ZFC.models_zf_l CF
  let kp := ZF.modelsKP Z
  let I := kp_pair_l kp
  let L := rt_model_l H nH
  have tr := ZF.h_transitive_l I Z layer
  have kL := (co_large_native_theory_l F CF hw wθ lim strong layer nH).1
  refine (Structure.satisfiesSentence_iff L _).mpr fun f => (co_section_sentence_sat_l kL s ⟨Fin.elim0,f⟩).mpr ?_
  intro w χ D given
  obtain_dep ⟨ow,wχ,rχ,hD⟩ := given
  let ρ : Env L 1 := ⟨fun _ => χ,fun _ => χ⟩
  let η : Env L 2 := ⟨Fin.cases χ (fun _ => D),fun _ => χ⟩
  have reg := (mh_h_regular_absolute_l Z hw lim wθ layer nH χ).mp
    ((Formula.satisfies_isRegularCardinal_iff (kp_pair_l kL) kL.1 ρ .newest).mpr rχ)
  have χθ := Prep.h_ordinal_lt_of_mem_l CF strong.1 layer reg.isCardinal.1 χ.property
  have hD' := (mh_h_absolute_l Z hw lim wθ layer nH η (.bound 0) (.bound 1) χθ).mp
    ((h_sat_l (kp_pair_l kL) kL.1 η (.bound 0) (.bound 1)).mpr hD)
  have ww := rt_omega_eq_l tr nH kp hw w (ow.isOrdinal kL) ow
  have wχ' : F.mem ω χ.val := ww ▸ wχ
  have wD := ZF.h_ordinal_l I Z reg.isLimitOrdinal hD' wχ'
  let nd : Nonempty {x // F.mem x D.val} := ⟨⟨ω,wD⟩⟩
  obtain_dep ⟨c,R,model,read⟩ := smdl_membership_l I Z ⟨ω,wD⟩
  let src : Smem_d I c D.val R := ⟨model,read⟩
  let ξ : Env (rt_model_l D.val nd) 0 := ⟨Fin.elim0,fun _ => ⟨ω,wD⟩⟩
  have sat := (smem_formula_l I src nd s.formula ξ).mpr
    ((Structure.satisfiesSentence_iff _ s).mp (valid F CF hw reg wχ' hD' src) ξ.free)
  let τ : Env L 3 := (((⟨Fin.elim0,f⟩ : Env L 0).push w).push χ).push D
  let φ := lr_rel_m s.formula (.newest : Term 3) Fin.elim0
  exact (rt_model_delta_l tr nH (lr_rel_delta_l ..) τ (φ := φ)).mpr
    ((sc_relative_sat_l (ZF.h_transitive_l I Z hD') nd s.formula s.freeClosed ξ
      (image_env_l Subtype.val τ) .newest Fin.elim0 rfl (fun i => Fin.elim0 i)).mpr sat)

/-- 实际大遗传片段中的正则候选具有完整 KP 理论，包括原模式的每个实例。 -/
theorem co_regular_kp_l (s : Sentence) (hs : KP s) : Il_regular_sentence_d.{u} s :=
  fun _ CF _ _ _ _ _ hw reg wχ hD src => (mh_h_kp_l CF hw reg.isLimitOrdinal wχ hD src).2 s hs

/-- 正则候选上的有限关系代数也由同一限制句保持。 -/
theorem co_regular_algebra_l : Il_regular_sentence_d.{u} ⟨sc_algebra_m,sc_algebra_closed_l⟩ :=
  fun _ CF _ _ _ _ _ hw reg wχ hD src =>
    (Structure.satisfiesSentence_iff _ _).mpr fun g =>
      (mh_h_coded_theory_l CF hw reg.isLimitOrdinal wχ hD src).algebra src.1.2.1 ⟨Fin.elim0,g⟩

theorem co_large_algebra_valid_l : Co_large_sentence_d.{u} ⟨sc_algebra_m,sc_algebra_closed_l⟩ := by
  intro F CF w θ H hw wθ lim _ layer nH
  let Z := ZFC.models_zf_l CF
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨c,R,src⟩ := smdl_membership_l I Z (nH.elim fun x => ⟨x.val,x.property⟩)
  refine (Structure.satisfiesSentence_iff _ _).mpr fun g => ?_
  let ρ : Env (rt_model_l H nH) 0 := ⟨Fin.elim0,g⟩
  exact (smem_formula_l I src nH sc_algebra_m ρ).mpr
    ((mh_h_coded_theory_l CF hw lim wθ layer src).algebra src.1.2.1 ⟨ρ.bound,ρ.free⟩)

/-- 任意标准分离实例在每个实际正则截面上成立，随后用良基背景解码全部实际公式码。 -/
theorem co_regular_sep_l {n} (φ : UnarySchema n) : Il_regular_sentence_d.{u} (Axioms.Schema.separation φ) :=
  fun _ CF _ _ _ _ _ _ reg _ hD src =>
    (Structure.satisfiesSentence_iff _ _).mpr fun g =>
      (Formula.satisfies_forallClosure_iff g (Axioms.Schema.separationCore φ)).mpr fun v =>
        (Axioms.Schema.separation_sat_iff_d ⟨v,g⟩ φ).mpr
          (mh_h_separation_l CF reg.isLimitOrdinal hD src φ ⟨v,g⟩)

theorem co_regular_uniform_l {n} (φ : BinarySchema n) : Il_regular_sentence_d.{u} (co_ordinal_uniform_s φ) :=
  fun _ CF _ _ _ _ _ hw reg wχ hD src => co_ordinal_uniform_h_l CF hw reg wχ hD src φ

theorem co_regular_axiom_l (s : Sentence) (hs : Il_cut_axiom_d s) : Il_regular_sentence_d.{u} s := by
  cases hs with
  | kp_axiom s h => exact co_regular_kp_l s h
  | sep φ => exact co_regular_sep_l φ
  | uniform φ => exact co_regular_uniform_l φ
  | algebra => exact co_regular_algebra_l

end YesMetaZFC.SetTheory.Pmax

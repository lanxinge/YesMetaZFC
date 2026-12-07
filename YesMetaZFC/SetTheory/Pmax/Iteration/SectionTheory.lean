import YesMetaZFC.Model.SetTheory.Source.UniformFormula
import YesMetaZFC.Model.SetTheory.Source.WellFoundedTheory
import YesMetaZFC.Model.SetTheory.Internal.MembershipSlice
import YesMetaZFC.SetTheory.Pmax.Iteration.AuxiliaryCandidateRoot

/-! # 任意正则候选截面的原语言理论及其实际集合解释 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

/-- 任意实际正则遗传截面在其原生成员关系中满足的句子。 -/
noncomputable def Il_regular_sentence_d (s : Sentence) : Prop :=
  ∀ (F : Structure.{u}) (CF : F.Models ZFC) {w χ D c R : F.Domain},
    let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CF))
    F.IsOmega w → F.IsRegularCardinal I χ → F.mem w χ → H_d I χ D →
    ∀ src : Smem_d I c D R, (smdl_structure_l I (R := R) src.1.2.1).SatisfiesSentence s

variable (kp : M.Models KP) in
set_predicate Co_regular_section_d / co_regular_section_m (w χ D) in M using (kp_pair_l kp), kp.1 :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ w ∈ χ ∧ Formula.satisfies_isRegularCardinal_iff(χ) ∧ H_d(χ,D)⟫

/-- 在大壳中量化候选根，然后把原句子的量词限制到该根。 -/
noncomputable def co_section_sentence_l (s : Sentence) : Sentence :=
  ⟨.forallE (.forallE (.forallE (.imp (co_regular_section_m (.bound 2) (.bound 1) .newest)
    (lr_rel_m s.formula .newest Fin.elim0)))),⟨co_regular_section_m_freeClosed _ _ _ rfl rfl rfl,
      lr_rel_closed_l _ s.freeClosed .newest Fin.elim0 rfl (fun i => Fin.elim0 i)⟩⟩

theorem co_section_sentence_sat_l (kp : M.Models KP) (s : Sentence) (ρ : Env M 0) :
    Formula.satisfies ρ (co_section_sentence_l s).formula ↔
      ∀ w χ D, Co_regular_section_d kp w χ D →
        Formula.satisfies (((ρ.push w).push χ).push D) (lr_rel_m s.formula .newest Fin.elim0) := by
  simp only [co_section_sentence_l,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    co_regular_section_sat_l kp,Definitional.Term.eval_newest,Term.eval_bound_one_push,
    Term.eval_bound_zero_push]
  rfl

/-- 原集合模型直接解码候选根所满足的句子，根的参数都是迫后对象。 -/
theorem co_section_decode_l (kp : M.Models KP) (s : Sentence)
    (sat : M.SatisfiesSentence (co_section_sentence_l s)) {w χ D : M.Domain}
    (hw : M.IsOmega w) (wχ : M.mem w χ) (reg : M.IsRegularCardinal (kp_pair_l kp) χ) (hered : H_d (kp_pair_l kp) χ D)
    (tr : M.TransitiveSet D) (nd : Nonempty {x // M.mem x D}) : (rt_model_l D nd).SatisfiesSentence s := by
  refine (Structure.satisfiesSentence_iff _ s).mpr fun g => ?_
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => w⟩
  have h := (co_section_sentence_sat_l kp s ρ).mp
    ((Structure.satisfiesSentence_iff M _).mp sat ρ.free) w χ D ⟨hw,wχ,reg,hered⟩
  exact (sc_relative_sat_l tr nd s.formula s.freeClosed ⟨Fin.elim0,g⟩ (((ρ.push w).push χ).push D)
    .newest Fin.elim0 rfl (fun i => Fin.elim0 i)).mp h

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

inductive Il_cut_axiom_d : Sentence → Prop
  | kp_axiom (s : Sentence) : KP s → Il_cut_axiom_d s
  | sep {n} (φ : UnarySchema n) : Il_cut_axiom_d (Axioms.Schema.separation φ)
  | uniform {n} (φ : BinarySchema n) : Il_cut_axiom_d (co_ordinal_uniform_s φ)
  | algebra : Il_cut_axiom_d ⟨sc_algebra_m,sc_algebra_closed_l⟩

/-- 把任意实际截面的原语言理论还原为迭代所用的完整内部理论。 -/
theorem il_cut_theory_l (wf : WellFounded M.mem) {ω D c R : M.Domain} (hw : M.IsOmega ω)
    (cut : Smem_d I c D R) (trD : M.TransitiveSet D)
    (theory : (smdl_structure_l I (R := R) cut.1.2.1).Models Il_cut_axiom_d) :
    (smdl_structure_l I (R := R) cut.1.2.1).Models KP ∧ Sc_theory_d I ω D R ∧
    ∀ κ, M.mem κ D → M.IsOrdinal κ → Sc_uniform_d I ω D R κ := by
  let L := smdl_structure_l I (R := R) cut.1.2.1
  have sepD : Sep_schema_d L := by
    intro n φ ρ A
    have h := (Structure.satisfiesSentence_iff L _).mp (theory.2 _ (.sep φ)) ρ.free
    exact (Axioms.Schema.separation_sat_iff_d ρ φ).mp
      ((Formula.satisfies_forallClosure_iff ρ.free (Axioms.Schema.separationCore φ)).mp h ρ.bound) A
  have alg : Sc_algebra_d D := (sc_algebra_mem_l I (ZF.modelsKP Z) cut trD).mp fun _ ρ => by
    have sat := (Structure.satisfiesSentence_iff L ⟨sc_algebra_m,sc_algebra_closed_l⟩).mp
      (theory.2 _ .algebra) ρ.free
    exact (Formula.closed_env_l sc_algebra_m sc_algebra_closed_l (funext fun i => Fin.elim0 i)).mp sat
  let kL : L.Models KP := ⟨theory.1,fun s hs => theory.2 s (.kp_axiom s hs)⟩
  refine ⟨kL,sc_theory_of_schema_l Z wf hw cut trD sepD alg,fun κ kD oκ => ?_⟩
  let q : L.Domain := ⟨κ,kD⟩
  let ρ : Env L 1 := ⟨fun _ => q,fun _ => q⟩
  let η := image_env_l (M := L) (N := M) Subtype.val ρ
  have ord : L.IsOrdinal q := (KP.ord0_sat_l kL ρ .newest).mp
    ((smem_delta_image_l I cut trD (KP.ord0_delta_l .newest) ρ).mpr
      ((KP.ord0_sat_l (ZF.modelsKP Z) η .newest).mpr oκ))
  exact sc_uniform_of_schema_l Z wf hw cut trD kD
    (co_ordinal_uniform_decode_l theory.1 ord (fun φ => theory.2 _ (.uniform φ)))

/-- 将实际根所满足的候选句读回母背景中的同一个截面，成员赋值逐点固定。 -/
theorem il_section_theory_l (wf : WellFounded M.mem) {ω c N R : M.Domain} (hw : M.IsOmega ω)
    (src : Smem_d I c N R) (tr : M.TransitiveSet N)
    (kp : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (valid : ∀ s, Il_cut_axiom_d s →
      (smdl_structure_l I (R := R) src.1.2.1).SatisfiesSentence (co_section_sentence_l s)) :
    Il_section_theory_d Z ω src kp := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  intro w χ D ow wχ reg hered trD a S cut
  obtain_dep ⟨x,hx⟩ := cut.1.2.1
  let nD : Nonempty {x // M.mem x D.val} := ⟨⟨x,hx⟩⟩
  let u : L.Domain := ⟨x,tr D.val D.property x hx⟩
  let nL : Nonempty {x : L.Domain // L.mem x D} := ⟨⟨u,(smem_member_l I src.1 src.2 u D).mpr hx⟩⟩
  have readCut (s : Sentence) (sat : L.SatisfiesSentence (co_section_sentence_l s)) :
      (smdl_structure_l I (R := S) cut.1.2.1).SatisfiesSentence s := by
    have h := co_section_decode_l kp s sat ow wχ reg hered (src.slice_transitive_l I D trD) nL
    refine (Structure.satisfiesSentence_iff _ s).mpr fun f => ?_
    let ρ : Env (rt_model_l D.val nD) 0 := ⟨Fin.elim0,f⟩
    let η := src.native_env_d I D (tr D.val D.property) nL nD ρ
    have hs := (Structure.satisfiesSentence_iff _ s).mp h η.free
    have q : Formula.satisfies η s.formula :=
      (Formula.closed_env_l s.formula s.freeClosed (funext fun i => Fin.elim0 i)).mp hs
    exact (smem_formula_l I cut nD s.formula ρ).mp
      ((src.native_formula_l I D (tr D.val D.property) nL nD s.formula ρ).mpr q)
  exact il_cut_theory_l Z wf hw cut trD
    ⟨smem_ext_l I cut.1 cut.2 trD Z.1,fun s hs => readCut s (valid s hs)⟩

end YesMetaZFC.SetTheory.Pmax

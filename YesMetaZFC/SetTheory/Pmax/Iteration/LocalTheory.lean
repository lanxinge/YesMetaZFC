import YesMetaZFC.SetTheory.Pmax.Iteration.SectionTheory
import YesMetaZFC.SetTheory.Pmax.Iteration.WindowCover
import YesMetaZFC.SetTheory.Pmax.Iteration.OrdinalWindow
import YesMetaZFC.SetTheory.Pmax.Hull.WeakGround

/-! # 外部迭代反证所用的大根理论 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u

noncomputable def il_local_s : Sentence :=
  ⟨.conj il_local_rank_m (.conj il_window_covers_m mh_enum_m),
    ⟨il_local_rank_m_freeClosed,il_window_covers_m_freeClosed,mh_enum_closed_l⟩⟩

noncomputable abbrev il_power_s : Sentence := ⟨sc_power_m,
  by simp -implicitDefEqProofs [sc_power_m,Definitional.Formula.FreeClosed]⟩

/-- 所需闭性按原句子给出，因而在可数反射中逐式保留。 -/
inductive Il_source_axiom_d : Sentence → Prop
  | kp_axiom (s : Sentence) : KP s → Il_source_axiom_d s
  | sep {n} (φ : UnarySchema n) : Il_source_axiom_d (Axioms.Schema.separation φ)
  | local_axiom : Il_source_axiom_d il_local_s
  | power : Il_source_axiom_d il_power_s
  | algebra : Il_source_axiom_d ⟨sc_algebra_m,sc_algebra_closed_l⟩
  | section_axiom (s : Sentence) : Il_cut_axiom_d s → Il_source_axiom_d (co_section_sentence_l s)

variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 把逐式反射后的闭性还原为坏窗口、关系迭代和辅助力迫所用的实际证书。 -/
theorem il_source_theory_l (wf : WellFounded M.mem) {ω N c R : M.Domain} (hw : M.IsOmega ω)
    (src : Smem_d I c N R) (tr : M.TransitiveSet N)
    (theory : (smdl_structure_l I (R := R) src.1.2.1).Models Il_source_axiom_d) :
    let L := smdl_structure_l I (R := R) src.1.2.1
    ∃ kp : L.Models KP, Mh_weak_ground_d kp ∧ Il_local_rank_d (M := L) ∧ Il_window_covers_d kp ∧
      Sc_theory_d I ω N R ∧ Il_section_theory_d Z ω src kp := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let kp : L.Models KP := ⟨theory.1,fun s hs => theory.2 s (.kp_axiom s hs)⟩
  have sep : Sep_schema_d L := by
    intro n φ ρ A
    have h := (Structure.satisfiesSentence_iff L _).mp (theory.2 _ (.sep φ)) ρ.free
    exact (Axioms.Schema.separation_sat_iff_d ρ φ).mp
      ((Formula.satisfies_forallClosure_iff ρ.free (Axioms.Schema.separationCore φ)).mp h ρ.bound) A
  obtain_dep ⟨x,hx⟩ := src.1.2.1
  let ρ : Env L 0 := ⟨Fin.elim0,fun _ => ⟨x,hx⟩⟩
  have h := (Structure.satisfiesSentence_iff L il_local_s).mp (theory.2 _ .local_axiom) ρ.free
  obtain_dep ⟨rk,rest⟩ := (Formula.satisfies_conj_iff ρ ..).mp h
  obtain_dep ⟨cov,en⟩ := (Formula.satisfies_conj_iff ρ ..).mp rest
  have pow : ∀ A, ∃ P, L.IsPowerSetOf P A := by
    have h := (Structure.satisfiesSentence_iff L il_power_s).mp (theory.2 _ .power) ρ.free
    simpa only [il_power_s,sc_power_m,Formula.satisfies_forall_iff,Formula.satisfies_exists_iff,
      Formula.satisfies_isPowerSet_iff,Definitional.Term.eval_weaken,Definitional.Term.eval_newest] using h
  have alg : Sc_algebra_d N := (sc_algebra_mem_l I (ZF.modelsKP Z) src tr).mp fun _ η => by
    have h := (Structure.satisfiesSentence_iff L _).mp (theory.2 _ .algebra) η.free
    exact (Formula.closed_env_l sc_algebra_m sc_algebra_closed_l (funext fun i => Fin.elim0 i)).mp h
  exact_pack ⟨kp,⟨sep,pow,(mh_enum_sat_l kp ρ).mp en⟩,(il_local_rank_sat_l kp ρ).mp rk,
    (il_window_covers_sat_l kp ρ).mp cov,sc_theory_of_schema_l Z wf hw src tr sep alg,
    il_section_theory_l Z wf hw src tr kp (fun s hs => theory.2 _ (.section_axiom s hs))⟩

end YesMetaZFC.SetTheory.Pmax

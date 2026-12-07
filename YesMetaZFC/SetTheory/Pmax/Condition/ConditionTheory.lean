import YesMetaZFC.SetTheory.Pmax.Iteration.SectionTheory
import YesMetaZFC.SetTheory.Pmax.Hull.WeakGround
import YesMetaZFC.SetTheory.Pmax.Hull.BranchClosure
import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperBudgetStep

/-! # Pmax 条件的 ZFC° 公理及正则遗传片段中的两个模式 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

/-- ZFC° 的基本 ZF 公理保留全分离。选择、双幂集及类树分支另外列出。 -/
inductive Co_zf_core_d : Theory where
  | extensionality : Co_zf_core_d Axioms.extensionality
  | emptySet : Co_zf_core_d Axioms.emptySet
  | pairing : Co_zf_core_d Axioms.pairing
  | union : Co_zf_core_d Axioms.union
  | infinity : Co_zf_core_d Axioms.infinity
  | foundation : Co_zf_core_d Axioms.foundation
  | separation {n} (φ : UnarySchema n) : Co_zf_core_d (Axioms.Schema.separation φ)

/-- Larson 的 ZFC°，κ 由条件中单独的第一不可数序数判据指定。 -/
structure Co_zfc_circle_d (I : kpair_convention_l.Interpretation M) (κ : M.Domain) : Prop where
  core : M.Models Co_zf_core_d
  choice : ∀ A, ∃ ν f, M.IsOrdinal ν ∧ M.IsSetBijectionFromTo I f ν A
  double_power : ∃ P Q, M.IsPowerSetOf P κ ∧ M.IsPowerSetOf Q P
  branch : Mb_branch_schema_d M κ

/-- 条件公理中的全分离可直接用于原关系递归。 -/
theorem Co_zf_core_d.separates_l (h : M.Models Co_zf_core_d) : Sep_schema_d M := by
  intro n φ ρ A
  have sentence := h.2 (Axioms.Schema.separation φ) (.separation φ) ρ.free
  exact (Axioms.Schema.separation_sat_iff_d ρ φ).mp
    ((Formula.satisfies_forallClosure_iff ρ.free (Axioms.Schema.separationCore φ)).mp sentence ρ.bound) A

theorem co_cut_core_l (h : M.Models Il_cut_axiom_d) : M.Models Co_zf_core_d := by
  refine ⟨h.1,fun s hs => ?_⟩
  cases hs with
  | extensionality => exact h.2 _ (.kp_axiom _ .extensionality)
  | emptySet => exact h.2 _ (.kp_axiom _ .emptySet)
  | pairing => exact h.2 _ (.kp_axiom _ .pairing)
  | union => exact h.2 _ (.kp_axiom _ .union)
  | infinity => exact h.2 _ (.kp_axiom _ .infinity)
  | foundation => exact h.2 _ (.kp_axiom _ .foundation)
  | separation φ => exact h.2 _ (.sep φ)

variable (I : kpair_convention_l.Interpretation M) in
private set_predicate Co_ordinal_choice_d / co_ordinal_choice_m () bound in M using I :=
  ⟪∀ A, ∃ ν f, Formula.satisfies_isOrdinal_iff(ν) ∧ Formula.satisfies_isBijectionFromTo_iff(f,ν,A)⟫

private noncomputable def co_ordinal_choice_s : Sentence :=
  ⟨co_ordinal_choice_m,co_ordinal_choice_m_freeClosed⟩

/-- 旧行的序数选择沿原初等图保持，所得双射属于目标行自身。 -/
theorem co_ordinal_choice_image_l (Z : M.Models ZF) {ω c X R d Y S f : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (dst : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y f)
    (K : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.2.1).Models KP)
    (H : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) dst.2.1).Models KP) :
    let L := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.2.1
    let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) dst.2.1
    (∀ A, ∃ ν e, L.IsOrdinal ν ∧ L.IsSetBijectionFromTo (kp_pair_l K) e ν A) →
      ∀ A, ∃ ν e, N.IsOrdinal ν ∧ N.IsSetBijectionFromTo (kp_pair_l H) e ν A := by
  dsimp only
  intro choice
  obtain ⟨a,ax⟩ := src.2.1
  obtain ⟨b,by'⟩ := dst.2.1
  let ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.2.1) 0 := ⟨Fin.elim0,fun _ => ⟨a,ax⟩⟩
  let η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) dst.2.1) 0 := ⟨Fin.elim0,fun _ => ⟨b,by'⟩⟩
  have h := smap_source_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst map co_ordinal_choice_s.formula
    co_ordinal_choice_s.freeClosed ρ η (fun i => i.elim0)
  exact (co_ordinal_choice_sat_l (kp_pair_l H) H.1 η).mp
    (h.mp ((co_ordinal_choice_sat_l (kp_pair_l K) K.1 ρ).mpr choice))

/-- 正则遗传片段中的选择使用真正的序数双射。 -/
theorem co_regular_ordinal_choice_l : Il_regular_sentence_d.{u} co_ordinal_choice_s := by
  intro F CF w χ D c R I hw reg wχ layer src
  let kp := mh_h_kp_l CF hw reg.isLimitOrdinal wχ layer src
  exact (Structure.satisfiesSentence_iff _ _).mpr fun g =>
    (co_ordinal_choice_sat_l (kp_pair_l kp) kp.1 ⟨Fin.elim0,g⟩).mpr fun a =>
      mh_h_ordinal_bijection_l CF hw reg.isLimitOrdinal wχ layer src a

private noncomputable def co_ordinal_branch_m {n} (T : UnarySchema n) (R H : BinarySchema n) : Formula 1 (n+1) :=
  .imp (Formula.isOrdinal .newest) (mb_class_branch_m T R H (fun i => .bound i.succ) .newest)

private theorem co_ordinal_branch_closed_l {n} (T : UnarySchema n) (R H : BinarySchema n) :
    (co_ordinal_branch_m T R H).FreeClosed :=
  ⟨Formula.isOrdinal_freeClosed _ rfl,mb_class_branch_closed_l T R H _ _ (fun _ => rfl) rfl⟩

private noncomputable def co_ordinal_branch_s {n} (T : UnarySchema n) (R H : BinarySchema n) : Sentence :=
  Sentence.forallClosure (co_ordinal_branch_m T R H) (co_ordinal_branch_closed_l T R H)

/-- 只要高度是实际正则片段中的一个序数，背景极大链就能返回该片段。 -/
theorem co_regular_ordinal_branch_l {n} (T : UnarySchema n) (R H : BinarySchema n) :
    Il_regular_sentence_d.{u} (co_ordinal_branch_s T R H) := by
  intro F CF w χ D c S I hw reg wχ layer src
  let Z := ZFC.models_zf_l CF
  let L := smdl_structure_l I (R := S) src.1.2.1
  let kp := mh_h_kp_l CF hw reg.isLimitOrdinal wχ layer src
  have tr := ZF.h_transitive_l I Z layer
  refine (Structure.satisfiesSentence_iff L _).mpr fun g =>
    (Formula.satisfies_forallClosure_iff g (co_ordinal_branch_m T R H)).mpr fun v => ?_
  let ρ : Env L (n+1) := ⟨v,g⟩
  let κ := v 0
  change Formula.satisfies ρ (co_ordinal_branch_m T R H)
  apply (Formula.satisfies_imp_iff ..).mpr
  intro ord
  have localOrd := (Formula.satisfies_isOrdinal_iff ρ .newest).mp ord
  have ambientOrd := (KP.ord0_sat_l (ZF.modelsKP Z) (image_env_l (M := L) (N := F) Subtype.val ρ) .newest).mp
    ((smem_delta_image_l I src tr (KP.ord0_delta_l _) ρ).mp ((KP.ord0_sat_l kp ρ .newest).mpr localOrd))
  have hκχ := Prep.h_ordinal_lt_of_mem_l CF reg.isCardinal layer ambientOrd κ.property
  exact (mb_class_branch_sat_l kp.1 ρ T R H (fun i => .bound i.succ) .newest).mpr
    (mb_h_branch_l CF hw reg wχ layer src κ hκχ hκχ T R H ⟨fun i => v i.succ,g⟩)

/-- 从规范小壳已经验证的全部正则片段句子解出选择与类树分支。 -/
theorem co_regular_circle_l (kp : M.Models KP) {κ : M.Domain} (ord : M.IsOrdinal κ)
    (cut : M.Models Il_cut_axiom_d) (pow : ∃ P Q, M.IsPowerSetOf P κ ∧ M.IsPowerSetOf Q P)
    (theory : ∀ s, Il_regular_sentence_d.{u} s → M.SatisfiesSentence s) : Co_zfc_circle_d (kp_pair_l kp) κ := by
  let f : Nat → M.Domain := fun _ => κ
  have choice := (Structure.satisfiesSentence_iff _ co_ordinal_choice_s).mp
    (theory _ co_regular_ordinal_choice_l) f
  refine ⟨co_cut_core_l cut,(co_ordinal_choice_sat_l (kp_pair_l kp) kp.1 ⟨Fin.elim0,f⟩).mp choice,pow,?_⟩
  intro n T R H ρ
  have sat := (Structure.satisfiesSentence_iff M (co_ordinal_branch_s T R H)).mp
    (theory _ (co_regular_ordinal_branch_l T R H)) ρ.free
  have h := (Formula.satisfies_forallClosure_iff ρ.free (co_ordinal_branch_m T R H)).mp sat (ρ.push κ).bound
  have branch := (Formula.satisfies_imp_iff ..).mp h
    ((Formula.satisfies_isOrdinal_iff (ρ.push κ) .newest).mpr ord)
  exact (mb_class_branch_sat_l kp.1 (ρ.push κ) T R H (fun i => .bound i.succ) .newest).mp branch

end YesMetaZFC.SetTheory.Pmax

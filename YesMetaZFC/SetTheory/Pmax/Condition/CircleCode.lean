import YesMetaZFC.SetTheory.Pmax.Condition.ConditionTheory
import YesMetaZFC.SetTheory.Pmax.Hull.BranchCode
import YesMetaZFC.Model.SetTheory.Source.SeparationCode
import YesMetaZFC.Model.SetTheory.Source.RelativeCollectionCode

/-! # 原 ZFC° 公理的一阶条件检验 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

private noncomputable def co_fixed_core_m : Formula 1 0 :=
  .conj Axioms.extensionality.formula (.conj Axioms.emptySet.formula
    (.conj Axioms.pairing.formula (.conj Axioms.union.formula
      (.conj Axioms.infinity.formula Axioms.foundation.formula))))

private theorem co_fixed_core_closed_l : co_fixed_core_m.FreeClosed :=
  ⟨Axioms.extensionality.freeClosed,Axioms.emptySet.freeClosed,Axioms.pairing.freeClosed,
    Axioms.union.freeClosed,Axioms.infinity.freeClosed,Axioms.foundation.freeClosed⟩

private theorem co_fixed_core_l (ext : Extensional M) (ρ : Env M 0) (sep : Sep_schema_d M) :
    Formula.satisfies ρ co_fixed_core_m ↔ M.Models Co_zf_core_d := by
  have read (s : Sentence) : Formula.satisfies ρ s.formula ↔ M.SatisfiesSentence s := by
    rw [Structure.satisfiesSentence_iff]
    have eq (g : Nat → M.Domain) : ρ.bound = (⟨Fin.elim0,g⟩ : Env M 0).bound := funext fun i => i.elim0
    exact ⟨fun h g => (Formula.closed_env_l _ s.freeClosed (eq g)).mp h,
      fun h => (Formula.closed_env_l _ s.freeClosed (eq ρ.free)).mpr (h ρ.free)⟩
  simp only [co_fixed_core_m, Formula.satisfies_conj_iff, read]
  constructor
  · rintro ⟨he,h₀,hp,hu,hi,hf⟩
    refine ⟨ext,fun _ hs => ?_⟩
    cases hs with
    | extensionality => exact he
    | emptySet => exact h₀
    | pairing => exact hp
    | union => exact hu
    | infinity => exact hi
    | foundation => exact hf
    | separation φ =>
      refine (Structure.satisfiesSentence_iff _ _).mpr fun g => ?_
      refine (Formula.satisfies_forallClosure_iff g (Axioms.Schema.separationCore φ)).mpr fun v => ?_
      exact (Axioms.Schema.separation_sat_iff_d ⟨v,g⟩ φ).mpr (sep φ ⟨v,g⟩)
  · intro h
    exact_pack ⟨h.2 _ .extensionality,h.2 _ .emptySet,h.2 _ .pairing,h.2 _ .union,h.2 _ .infinity,h.2 _ .foundation⟩

variable (J : kpair_convention_l.Interpretation M) in
private set_predicate Co_circle_fixed_d / co_circle_fixed_m (κ) in M using J :=
  ⟪(∀ A, ∃ ν f, Formula.satisfies_isOrdinal_iff(ν) ∧ Formula.satisfies_isBijectionFromTo_iff(f,ν,A)) ∧
    ∃ P Q, Formula.satisfies_isPowerSet_iff(P,κ) ∧ Formula.satisfies_isPowerSet_iff(Q,P)⟫

noncomputable def co_circle_axioms_m : Formula 1 1 :=
  .conj (co_fixed_core_m.rename Fin.elim0) (co_circle_fixed_m .newest)

@[local simp] theorem co_circle_axioms_closed_l : co_circle_axioms_m.FreeClosed :=
  ⟨(Definitional.Formula.freeClosed_rename _ _).mpr co_fixed_core_closed_l,co_circle_fixed_m_freeClosed _ rfl⟩

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 同一传递模型的固定公理、全分离、选择、双幂集及类树分支均用背景集合检验。 -/
set_predicate Co_circle_code_d / co_circle_code_m (ω X R κ) in M using Z, I, Z.1 :=
  ⟪rr_truth_sat_l[co_circle_axioms_m] (X,R,constₛ(1,κ)) ∧
    Sc_separation_d(ω,X,R) ∧ Mb_branch_code_d(ω,X,R,κ)⟫

theorem co_circle_check_sat_l {n} (ρ : Env M n) (ω X R κ : Term n) :
    Formula.satisfies ρ (co_circle_code_m ω X R κ) ↔ Co_circle_code_d Z (ω.eval ρ) (X.eval ρ) (R.eval ρ) (κ.eval ρ) :=
  co_circle_code_sat_l Z co_circle_axioms_closed_l ρ ..

private theorem co_circle_axioms_l {X R κ : M.Domain} (ne : ∃ x, M.mem x X) (kX : M.mem κ X)
    (ρ : Env (smdl_structure_l I (R := R) ne) 0) :
    Rr_truth_d I X R co_circle_axioms_m (fun _ : Fin 1 => κ) ↔ Formula.satisfies ρ co_fixed_core_m ∧
      Formula.satisfies (ρ.push ⟨κ,kX⟩) (co_circle_fixed_m .newest) := by
  let L := smdl_structure_l I (R := R) ne
  let k : L.Domain := ⟨κ,kX⟩
  let η : Env L 1 := ρ.push k
  have core : Formula.satisfies η (co_fixed_core_m.rename Fin.elim0) ↔ Formula.satisfies ρ co_fixed_core_m :=
    (Formula.satisfies_rename η Fin.elim0 co_fixed_core_m).trans
      (Formula.closed_env_l _ co_fixed_core_closed_l (funext fun i => i.elim0))
  have read : Rr_truth_d I X R co_circle_axioms_m (fun _ : Fin 1 => κ) ↔ Formula.satisfies η co_circle_axioms_m :=
    (rr_truth_native_l I ne co_circle_axioms_m co_circle_axioms_closed_l (fun _ : Fin 1 => k)).trans
      (Formula.closed_env_l _ co_circle_axioms_closed_l (funext (Fin.cases rfl (fun i => i.elim0))))
  exact read.trans ((Formula.satisfies_conj_iff η (co_fixed_core_m.rename Fin.elim0) (co_circle_fixed_m .newest)).trans
    (and_congr core Iff.rfl))

/-- 良基背景中的上述检查逐项等价于条件原有的 ZFC° 公理记录。 -/
theorem co_circle_code_iff_l (wf : WellFounded M.mem) {ω c X R κ : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d I c X R) (tr : M.TransitiveSet X) (kX : M.mem κ X)
    (J : kpair_convention_l.Interpretation (smdl_structure_l I (R := R) src.1.2.1)) :
    Co_circle_code_d Z ω X R κ ↔ Co_zfc_circle_d J ⟨κ,kX⟩ := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let k : L.Domain := ⟨κ,kX⟩
  let ρ : Env L 0 := ⟨Fin.elim0,fun _ => k⟩
  let η : Env L 1 := ρ.push k
  have ext := smem_ext_l I src.1 src.2 tr Z.1
  have fixed : Formula.satisfies η (co_circle_fixed_m .newest) ↔ Co_circle_fixed_d J k :=
    co_circle_fixed_sat_l J ext η .newest
  have sat : Rr_truth_d I X R co_circle_axioms_m (fun _ : Fin 1 => κ) ↔
      Formula.satisfies ρ co_fixed_core_m ∧ Co_circle_fixed_d J k :=
    (co_circle_axioms_l Z src.1.2.1 kX ρ).trans (and_congr Iff.rfl fixed)
  have sep := sc_separation_iff_l Z wf hw src tr
  have branch := mb_branch_code_iff_l Z wf hw src tr kX
  constructor
  · rintro ⟨base,hs,hb⟩
    obtain_dep ⟨b,choice,power⟩ := sat.mp base
    exact ⟨(co_fixed_core_l ext ρ (sep.mp hs)).mp b,choice,power,branch.mp hb⟩
  · intro h
    have hs : Sep_schema_d L := Co_zf_core_d.separates_l h.core
    exact ⟨sat.mpr ⟨(co_fixed_core_l ext ρ hs).mpr h.core,h.choice,h.double_power⟩,sep.mpr hs,branch.mpr h.branch⟩

/-- 在原 ZFC° 检查之上，容器与相对收集检查精确恢复 KP 的有界收集。 -/
theorem co_circle_code_kp_l {ω c X R κ : M.Domain} (hw : M.IsOmega ω)
    (src : Smem_d I c X R) (tr : M.TransitiveSet X) (kX : M.mem κ X) (code : Co_circle_code_d Z ω X R κ)
    (cover : Sc_trans_cover_d X) (collect : Sc_rel_collect_d Z ω X) :
    (smdl_structure_l I (R := R) src.1.2.1).Models KP := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let k : L.Domain := ⟨κ,kX⟩
  let ρ : Env L 0 := ⟨Fin.elim0,fun _ => k⟩
  have ext := smem_ext_l I src.1 src.2 tr Z.1
  have sep : Sep_schema_d L := sc_separation_schema_l Z hw src code.2.1
  have core := (co_fixed_core_l ext ρ sep).mp (((co_circle_axioms_l Z src.1.2.1 kX ρ).mp code.1).1)
  have mem (a b : L.Domain) := smem_member_l I src.1 src.2 a b
  have pair a b (aX : M.mem a X) (bX : M.mem b X) : ∃ p, M.mem p X ∧ Pair_d M p a b := by
    let a₀ : L.Domain := ⟨a,aX⟩
    let b₀ : L.Domain := ⟨b,bX⟩
    obtain_dep ⟨p,pair⟩ := (Axioms.satisfies_pairing_iff ρ.free).mp (core.2 _ .pairing ρ.free) a₀ b₀
    refine ⟨p.val,p.property,fun x => ⟨fun xp => ?_,fun h => ?_⟩⟩
    · let x₀ : L.Domain := ⟨x,tr p.val p.property x xp⟩
      exact ((pair x₀).mp ((mem x₀ p).mpr xp)).elim (fun h => .inl (congrArg Subtype.val (ext.eq_of_same_members _ _ h)))
        (fun h => .inr (congrArg Subtype.val (ext.eq_of_same_members _ _ h)))
    · rcases h with rfl | rfl
      · exact (mem a₀ p).mp ((pair a₀).mpr (.inl (fun _ => Iff.rfl)))
      · exact (mem b₀ p).mp ((pair b₀).mpr (.inr (fun _ => Iff.rfl)))
  have union a (aX : M.mem a X) : ∃ p, M.mem p X ∧ M.IsUnionOf p a := by
    let a₀ : L.Domain := ⟨a,aX⟩
    obtain_dep ⟨p,union⟩ := (Axioms.satisfies_union_iff ρ.free).mp (core.2 _ .union ρ.free) a₀
    refine ⟨p.val,p.property,fun x => ⟨fun xp => ?_,fun ⟨y,ya,xy⟩ => ?_⟩⟩
    · let x₀ : L.Domain := ⟨x,tr p.val p.property x xp⟩
      obtain_dep ⟨y,ya,xy⟩ := (union x₀).mp ((mem x₀ p).mpr xp)
      exact ⟨y.val,(mem y a₀).mp ya,(mem x₀ y).mp xy⟩
    · let y₀ : L.Domain := ⟨y,tr a aX y ya⟩
      let x₀ : L.Domain := ⟨x,tr y y₀.property x xy⟩
      exact (mem x₀ p).mp ((union x₀).mpr ⟨y₀,(mem y₀ a₀).mpr ya,(mem x₀ y₀).mpr xy⟩)
  refine ⟨ext,fun _ s => ?_⟩
  cases s with
  | extensionality => exact core.2 _ .extensionality
  | emptySet => exact core.2 _ .emptySet
  | pairing => exact core.2 _ .pairing
  | union => exact core.2 _ .union
  | infinity => exact core.2 _ .infinity
  | foundation => exact core.2 _ .foundation
  | separation φ => exact core.2 _ (.separation φ.toUnarySchema)
  | collection φ =>
    refine (Structure.satisfiesSentence_iff _ _).mpr fun f => ?_
    refine (Formula.satisfies_forallClosure_iff f (Axioms.Schema.collectionCore φ.toBinarySchema)).mpr fun v => ?_
    exact (Axioms.Schema.collection_sat_iff_d ⟨v,f⟩ φ.toBinarySchema).mpr fun A total =>
      sc_rel_collect_schema_l Z hw src tr pair union cover collect φ ⟨v,f⟩ A total

section
universe v
variable {N : Structure.{v}} (f : M.Domain → N.Domain) (onto : Function.Surjective f)
  (rel : ∀ a b, M.mem a b ↔ N.mem (f a) (f b))
include onto rel

/-- 同一个成员结构的两种呈示满足完全相同的原理论。 -/
theorem co_native_models_image_l {𝒯 : Theory} (ext : Extensional N) (h : M.Models 𝒯) : N.Models 𝒯 := by
  refine ⟨ext,fun s hs => (Structure.satisfiesSentence_iff _ s).mpr fun g => ?_⟩
  obtain ⟨g₀,eg⟩ := Classical.axiomOfChoice (fun i => onto (g i))
  let ρ : Env M 0 := ⟨Fin.elim0,g₀⟩
  have old := (Structure.satisfiesSentence_iff _ s).mp (h.2 s hs) ρ.free
  have new := (formula_image_l f onto rel s.formula ρ).mp old
  have eq : image_env_l f ρ = (⟨Fin.elim0,g⟩ : Env N 0) := by
    have h₀ : (image_env_l f ρ).bound = Fin.elim0 := funext fun i => i.elim0
    have h₁ : (image_env_l f ρ).free = g := funext eg
    cases h : image_env_l f ρ
    simp only [h] at h₀ h₁
    cases h₀
    cases h₁
    rfl
  exact eq ▸ new

/-- 类树的每一个原公式实例随载体同构运输，量词依旧遍历整个原载体。 -/
private theorem co_branch_image_l (ext : Extensional M) (ext' : Extensional N)
    {κ : M.Domain} (branch : Mb_branch_schema_d M κ) : Mb_branch_schema_d N (f κ) := by
  intro n T R H η
  obtain_dep ⟨g,eg⟩ := Classical.axiomOfChoice onto
  let ρ : Env M n := ⟨fun i => g (η.bound i),fun i => g (η.free i)⟩
  let φ := mb_class_branch_m T R H (fun i => .bound i.succ) (.bound (0 : Fin (n + 1)))
  have source : Formula.satisfies (ρ.push κ) φ :=
    (mb_class_branch_sat_l ext (ρ.push κ) T R H (fun i => .bound i.succ) (.bound 0)).mpr (branch T R H ρ)
  have target := (formula_image_l f onto rel φ (ρ.push κ)).mp source
  have eq : image_env_l f ρ = η := by
    cases η
    simp [image_env_l,ρ,eg]
  rw [image_env_push_l,eq] at target
  exact (mb_class_branch_sat_l ext' (η.push (f κ)) T R H (fun i => .bound i.succ) (.bound 0)).mp target

/-- 原 ZFC° 的选择、双幂集与全部类树模式均留在同一个成员结构内。 -/
theorem co_circle_image_l (p : M.Models KP) (q : N.Models KP)
    {κ : M.Domain} (h : Co_zfc_circle_d (kp_pair_l p) κ) :
    Co_zfc_circle_d (kp_pair_l q) (f κ) := by
  let ρ : Env M 1 := ⟨fun _ => κ,fun _ => κ⟩
  have old := (co_circle_fixed_sat_l (kp_pair_l p) p.1 ρ .newest).mpr ⟨h.choice,h.double_power⟩
  have new := (formula_image_l f onto rel (co_circle_fixed_m .newest) ρ).mp old
  obtain_dep ⟨choice,pow⟩ := (co_circle_fixed_sat_l (kp_pair_l q) q.1 (image_env_l f ρ) .newest).mp new
  exact ⟨co_native_models_image_l f onto rel q.1 h.core,choice,pow,co_branch_image_l f onto rel p.1 q.1 h.branch⟩

end

end YesMetaZFC.SetTheory.Pmax

import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateIteration

/-! # 任意有限实数量词模板的迭代正确性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel Relative Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 实数域缩小后，正存在句及反例的统一回收足以保持所有原模板的真值。 -/
private theorem kq_truth_restrict_l {A A' B C : M.Domain}
    (sub : M.MemberSubset C B) (trace : ∀ x, M.mem x C → (M.mem x A' ↔ M.mem x A))
    (witness : ∀ {n : Nat} (φ : Rt_form_m (n+1)) (v : Fin n → M.Domain), (∀ i, M.mem (v i) C) →
      Rt_truth_d A B (.existsR φ) v → ∃ y, M.mem y C ∧ Rt_truth_d A B φ (Fin.cases y v))
    {n : Nat} (φ : Rt_form_m n) (v : Fin n → M.Domain) (vC : ∀ i, M.mem (v i) C) :
    Rt_truth_d A' C φ v ↔ Rt_truth_d A B φ v := by
  induction φ with
  | falsum => rfl
  | equal i j => rfl
  | member i j => rfl
  | holds i => exact trace (v i) (vC i)
  | bounded φ hc _ => exact Formula.closed_env_l φ hc rfl
  | neg φ ih => exact not_congr (ih v vC)
  | conj φ ψ ih jh => exact and_congr (ih v vC) (jh v vC)
  | existsR φ ih =>
    constructor
    · rintro ⟨y,yC,truth⟩
      exact ⟨y,sub y yC,(ih (Fin.cases y v) (Fin.cases yC vC)).mp truth⟩
    · intro yes
      obtain_dep ⟨y,yC,truth⟩ := witness φ v vC yes
      exact ⟨y,yC,(ih (Fin.cases y v) (Fin.cases yC vC)).mpr truth⟩
  | forallR φ ih =>
    constructor
    · intro yes y yB
      apply Classical.byContradiction
      intro no
      obtain_dep ⟨z,zC,bad⟩ := witness (.neg φ) v vC ⟨y,yB,no⟩
      exact bad ((ih (Fin.cases z v) (Fin.cases zC vC)).mp (yes z zC))
    · intro yes y yC
      exact (ih (Fin.cases y v) (Fin.cases yC vC)).mpr (yes y (sub y yC))

/-- 准备后实际迭代保留任意有限实数量词模板。存在句沿子树回收见证，全称句沿否定子树回收反例。 -/
theorem kq_stage_truth_l {ω X c R Y e U l j A A' B C C' L J : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem) (ba : Baire_d I ω B)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I e Y U)
    (iterate : Smap_d I ω c e X Y j)
    (theory : (smdl_structure_l I (R := R) src.1.2.1).Models Il_source_axiom_d)
    (rank : (smdl_structure_l I (R := R) src.1.2.1).SatisfiesSentence mh_branch_rank_s)
    (wX : M.mem ω X) (lX : M.mem L X) (jX : M.mem J X)
    (cc : Rd_entry_d C C' j) (aY : M.mem A' Y)
    (prod : M.IsCartesianProduct I L ω ω) (fn : M.IsSetFunctionFromTo I J L ω)
    (table : ∀ a b k, Kq_pair_d L J a b k ↔ M.mem a ω ∧ M.mem b ω ∧ Oc_pair_d I a b k)
    (realsX : ∀ x, M.mem x X → (M.mem x C ↔ Fn0_d ω ω x))
    (trace : ∀ x, M.mem x Y → (M.mem x A' ↔ M.mem x A))
    (charts : ∀ n (φ : Rt_form_m n), Nonempty (Kq_stage_template_d I ω A B Y l j φ))
    {n : Nat} (φ : Rt_form_m n) (v : Fin n → M.Domain) (vC : ∀ i, M.mem (v i) C') :
    let N := smdl_structure_l I (R := U) dst.1.2.1
    let cY := iterate.1.1.output_mem_of_pairMember cc
    let vN (i : Fin n) : N.Domain := ⟨v i,trY C' cY (v i) (vC i)⟩
    Rt_truth_d (M := N) ⟨A',aY⟩ ⟨C',cY⟩ φ vN ↔ Rt_truth_d A B φ v := by
  let N := smdl_structure_l I (R := U) dst.1.2.1
  let cY := iterate.1.1.output_mem_of_pairMember cc
  let vN (i : Fin n) : N.Domain := ⟨v i,trY C' cY (v i) (vC i)⟩
  have wj := iterate.omega_l I Z hw trX trY src dst wX
  have realsY := (kq_reals_move_l Z hw trX trY src dst iterate wj cc).mp realsX
  have into x (hc : M.mem x C') : M.mem x Y := trY C' cY x hc
  have sub : M.MemberSubset C' B := fun x hc => (ba.2 x).mpr (fn0_function_l kp ((realsY x (into x hc)).mp hc))
  have recover {m : Nat} (ψ : Rt_form_m (m+1)) (w : Fin m → M.Domain) (wC : ∀ i, M.mem (w i) C')
      (yes : Rt_truth_d A B (.existsR ψ) w) : ∃ y, M.mem y C' ∧ Rt_truth_d A B ψ (Fin.cases y w) := by
    obtain ⟨child⟩ := charts (m+1) ψ
    obtain_dep ⟨y,yY,yB,truth⟩ := kq_stage_witness_prepared_l Z hw wf ba trX trY src dst iterate theory rank
      wX lX jX cc prod fn table realsX child w (fun i => into (w i) (wC i)) (fun i => sub (w i) (wC i)) yes
    exact ⟨y,(realsY y yY).mpr (fn0_of_function_l kp ((ba.2 y).mp yB)),truth⟩
  let e₀ : N.Domain → M.Domain := Subtype.val
  have inj : Function.Injective e₀ := fun _ _ h => Subtype.ext h
  exact (rt_truth_image_l (smem_ext_l I dst.1 dst.2 trY Z.1) Z.1 e₀ inj (smem_full_l I dst trY) φ
    ⟨A',aY⟩ ⟨C',cY⟩ vN).trans (kq_truth_restrict_l sub (fun x hc => trace x (into x hc)) recover φ v vC)

end YesMetaZFC.SetTheory.Pmax

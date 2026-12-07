import YesMetaZFC.Model.SetTheory.OmegaLogic.Forcing
import YesMetaZFC.Model.Forcing.Boolean.RegularExtension
import YesMetaZFC.Model.Forcing.Reflection.Criterion
import YesMetaZFC.Model.Forcing.Truth.Isomorphism

/-! # Ω 后承的泛型判据

在外部可数地模型中，可用任意集合偏序的实际泛型检验 Ω 后承。由力迫真值
取得一个前提条件，其主正则开区间把原条件的前提力迫化为完全代数顶元的力迫。
-/
namespace YesMetaZFC.SetTheory.OmegaLogic
open Definitional.Project InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

noncomputable def Ol_generic_d (Z : M.Models ZF) (ω T a : M.Domain) : Prop :=
  ∀ {B R z : M.Domain} (O : Cond_order_d M B R z)
    {G} (g : Generic_d M B R z G) {b} (_gb : G b),
    let E := extension_l M Z B R z G
    let J := kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))
    ∀ j : M.Domain → E.Domain, (∀ x t, Check_d M b x t → Qval_d M B R z G t (j x)) →
      ∀ α, M.IsOrdinal α → Ol_rank_d J (j ω) (j α) (j T) → Ol_sentence_d J (j ω) (j α) (j a)

theorem ol_valid_generic_l (Z : M.Models ZF) (d : Nat → M.Domain) (onto : Function.Surjective d)
    {ω T a : M.Domain} (valid : Ol_valid_d (kp_pair_l (ZF.modelsKP Z)) ω T a) :
    Ol_generic_d Z ω T a := by
  intro B R z O G g b gb E J j check α ord rank
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  obtain_dep ⟨p, gp, hpForce⟩ := (ol_force_truth_l O Z g gb j check ol_rank_body_m ol_rank_body_closed_l ω α T).mpr
    ((ol_rank_sat_l J (preserves_zf_l O Z g).1 _ (.bound 2) (.bound 1) .newest).mpr rank)
  have hp := g.proper p gp
  obtain_dep ⟨C, cone, pC, minimal⟩ := ropen_condition_l Z O hp.1 hp.2
  obtain_dep ⟨K₀, S, e, regular, empty, order, complete⟩ := ropen_completion_l Z O
  obtain ⟨A, interval⟩ := BooleanZF.bi_exists_l I Z K₀ S C ((regular C).mpr cone)
  have alg := interval.complete_l I complete
  have cA := (interval.carrier C).mpr ⟨interval.bound, complete.order.refl C interval.bound⟩
  have nz : C ≠ e := fun eq => empty p (eq ▸ pC)
  have top X (hX : M.mem X A) : Entry_d M X C S := ((interval.carrier X).mp hX).2
  have family X : M.mem X A ↔ Ropen_d B R z X ∧ M.MemberSubset X C := by
    rw [interval.carrier X]
    exact ⟨fun ⟨hX, le⟩ => ⟨(regular X).mp hX, ((order X C).mp le).2.2⟩,
      fun ⟨hX, le⟩ => ⟨(regular X).mpr hX, (order X C).mpr ⟨(regular X).mpr hX, interval.bound, le⟩⟩⟩
  have rel X Y (hX : M.mem X A) (hY : M.mem Y A) : Entry_d M X Y S ↔ M.MemberSubset X Y :=
    (order X Y).trans (by simp only [((interval.carrier X).mp hX).1, ((interval.carrier Y).mp hY).1, true_and])
  let L := cond_order_l M Z.1 (KP.exists_pair K) alg.toBoolean_d
  let V (U : M.Domain → Prop) (X : M.Domain) := M.mem X A ∧ ∃ q, U q ∧ M.mem q X
  have compare {U} (hU : Generic_d M B R z U) (up : U p)
      (i : M.Domain → (extension_l M Z B R z U).Domain)
      (ic : ∀ x t, Check_d M p x t → Qval_d M B R z U t (i x))
      (hV : Generic_d M A S e (V U))
      (k : M.Domain → (extension_l M Z A S e (V U)).Domain)
      (kc : ∀ x t, Check_d M C x t → Qval_d M A S e (V U) t (k x))
      (φ : Formula 1 3) (x : M.Domain) :
      Formula.satisfies ⟨fun n => i ([x, α, ω].get n), fun _ => i x⟩ φ ↔
      Formula.satisfies ⟨fun n => k ([x, α, ω].get n), fun _ => k x⟩ φ := by
    have hit : V U C := ⟨cA, p, up, pC⟩
    have iso := ropen_extension_l Z O cone family rel alg.toBoolean_d empty hU ⟨p, up, pC⟩
    exact iso.formula_l i k
      (fun y => (gval_check_map_l O Z hU up i ic y (i y)).mpr rfl)
      (fun y => (gval_check_map_l L Z hV hit k kc y (k y)).mpr rfl)
      (fun _ _ _ h₁ h₂ => h₁.unique_l L Z hV h₂) φ _ x
  have premise : Ol_force_d ol_rank_body_m A S e C ω α T := by
    let v : Fin 3 → M.Domain := fun n => [T, α, ω].get n
    obtain_dep ⟨ρ, hρ, names⟩ := check_env_l Z cA v
    apply (ol_force_env_l Z ol_rank_body_m ol_rank_body_closed_l ρ hρ).mpr
    apply Classical.byContradiction
    intro no
    obtain_dep ⟨X, hX, negative⟩ := regular_neg_witness_l (forces_regular_l L Z ol_rank_body_m ρ names) cA nz no
    have xs := (family X).mp hX.1
    have ne : ∃ t, M.mem t X := by
      apply Classical.byContradiction
      intro none
      exact hX.2.1 (Z.1.eq_of_same_members X e (fun x => iff_of_false (fun hx => none ⟨x, hx⟩) (empty x)))
    obtain ⟨t, ht⟩ := ne
    obtain_dep ⟨q, hq, qX⟩ := ropen_condition_refine_l Z O hp.1 hp.2 minimal xs.1 xs.2 ht
    obtain_dep ⟨U, hU, uq⟩ := internal_generic_l O d onto hq.1 hq.2.1
    have up := hU.upward q p uq hp.1 hq.2.2
    have hV := ropen_local_generic_l Z O family rel empty cone hU ⟨p, up, pC⟩
    have hit : V U C := ⟨cA, p, up, pC⟩
    obtain_dep ⟨i, ic, _, _⟩ := check_map_l O Z hU up
    obtain_dep ⟨k, kc, _, _⟩ := check_map_l L Z hV hit
    have hT := (ol_force_truth_l O Z hU up i ic ol_rank_body_m ol_rank_body_closed_l ω α T).mp ⟨p, up, hpForce⟩
    let η : Env (extension_l M Z A S e (V U)) 3 := ⟨fun n => k (v n), fun _ => k T⟩
    have notT := (Formula.satisfies_neg_iff η ol_rank_body_m).mp
      ((forcing_closed_truth_l Z L hV (.neg ol_rank_body_m) ol_rank_body_closed_l ρ η
        (fun n => kc _ _ (hρ n))).mp ⟨X, ⟨hX.1, q, uq, qX⟩, (forces_neg_l Z.1 _ _ X).mpr negative⟩)
    exact notT ((compare hU up i ic hV k kc ol_rank_body_m T).mp hT)
  have force := valid A S e alg α ord C cA nz top premise
  have hV := ropen_local_generic_l Z O family rel empty cone g ⟨p, gp, pC⟩
  have hit : V G C := ⟨cA, p, gp, pC⟩
  obtain_dep ⟨k, kc, _, _⟩ := check_map_l L Z hV hit
  have check' := check_map_change_l O Z g gb gp j check
  have truth := (ol_force_truth_l L Z hV hit k kc ol_sentence_body_m ol_sentence_body_closed_l ω α a).mp ⟨C, hit, force⟩
  exact (ol_sentence_sat_l J (preserves_zf_l O Z g).1 _ (.bound 2) (.bound 1) .newest).mp
    ((compare g gp j check' hV k kc ol_sentence_body_m a).mpr truth)

theorem ol_generic_valid_l (Z : M.Models ZF) (d : Nat → M.Domain) (onto : Function.Surjective d)
    {ω T a : M.Domain} (valid : Ol_generic_d Z ω T a) : Ol_valid_d (kp_pair_l (ZF.modelsKP Z)) ω T a := by
  intro B R z alg α ord p hp nz _ premise
  let O := cond_order_l M Z.1 (KP.exists_pair (ZF.modelsKP Z)) alg.toBoolean_d
  obtain_dep ⟨ρ, hρ, names⟩ := check_env_l Z hp (fun i : Fin 3 => [a, α, ω].get i)
  apply (ol_force_env_l Z ol_sentence_body_m ol_sentence_body_closed_l ρ hρ).mpr
  refine forces_countable_l O Z d onto ol_sentence_body_m ol_sentence_body_closed_l ρ
    (fun i => names (.bound i)) hp nz (fun G g gp η vals => ?_)
  have ZE := preserves_zf_l O Z g
  let J := kp_pair_l (ZF.modelsKP ZE)
  obtain_dep ⟨j, check, _, _⟩ := check_map_l O Z g gp
  have read := (ol_force_truth_l O Z g gp j check ol_rank_body_m ol_rank_body_closed_l ω α T).mp ⟨p, gp, premise⟩
  have rank := (ol_rank_sat_l J ZE.1 _ (.bound 2) (.bound 1) .newest).mp read
  have h := valid O g gp j check _ ord rank
  have eq (i : Fin 3) : η.bound i = j ([a, α, ω].get i) := qval_unique_l (vals i) (check _ _ (hρ i))
  apply (ol_sentence_sat_l J ZE.1 η (.bound 2) (.bound 1) .newest).mpr
  change Ol_sentence_d J (η.bound 2) (η.bound 1) (η.bound 0)
  rw [eq 2, eq 1, eq 0]
  exact h

end YesMetaZFC.SetTheory.OmegaLogic

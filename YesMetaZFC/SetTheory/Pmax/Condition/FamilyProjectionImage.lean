import YesMetaZFC.SetTheory.Pmax.Condition.FamilyBudget
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingFamily
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.TwinTreeOutward

/-! # 在实际外部小泛型中解释准备族的参数与检验集 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private theorem co_projection_set_l {N : Structure.{u}} (ZN : N.Models ZF) {ω B Q F T : N.Domain}
    (reals : Baire_d (kp_pair_l (ZF.modelsKP ZN)) ω B) :
    ∃ A, N.MemberSubset A B ∧
      ∀ x, N.mem x A ↔ Tp_projection_d (kp_pair_l (ZF.modelsKP ZN)) ω ω Q F T x := by
  obtain_dep ⟨A,sep⟩ := tp_payoff_l ZN ω ω Q F T B
  exact ⟨A,fun x hx => ((sep x).mp hx).1,fun x =>
    (sep x).trans (and_iff_right_of_imp fun h => (reals.2 x).mpr (h.elim fun _ p => p.2.2.1))⟩

/-- 对准备构造实际使用的整个可数树族共用同一提升池，并在扩张中形成两个真实参数集合。 -/
theorem co_family_projection_image_l {ω Ω Λ A P τ : M.Domain}
    (d : Co_family_budget_d CM ω Ω Λ A) (hw : M.IsOmega ω) (oβ : M.IsOrdinal d.β)
    (pow : M.IsPowerSetOf P ω) (size : M.CardinalLessOrEqual I P τ) (τβ : M.mem τ d.β)
    {B R S W μ b : M.Domain} (O : Cond_order_d M B R B) {G : M.Domain → Prop} (gen : Generic_d M B R B G)
    (e : M.Domain → (extension_l M Z B R B G).Domain) (gb : G b) (ei : Function.Injective e)
    (ef : ∀ x y, (extension_l M Z B R B G).mem y (e x) ↔ ∃ d, M.mem d x ∧ e d = y)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R B G t (e a))
    (μκ : M.mem μ d.β) (prod : M.IsCartesianProduct I S ω B) (pow' : M.IsPowerSetOf W S)
    (size' : M.CardinalLessOrEqual I W μ) :
    let X := extension_l M Z B R B G
    let Z' := preserves_zf_l O Z gen
    let J := kp_pair_l (ZF.modelsKP Z')
    ∃ B' A' E' U', Baire_d J (e ω) B' ∧ X.MemberSubset A' B' ∧ X.MemberSubset E' B' ∧
      Rq_complete_pool_d (e ω) (e d.P) (e d.β) U' ∧ X.CardinalLessOrEqual J U' (e ω) ∧
      (∀ T, X.mem T (e d.W) → Tree_d (e d.F) T ∧ ∀ x,
        Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) T x → Td_measured_projection_d (e ω) (e d.P) (e d.Q) T U' x) ∧
      (∀ x, (X.mem x A' ↔ Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e d.Tpos) x) ∧
        (X.mem x E' ↔ Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e d.Te) x)) ∧
      (∀ x, Fn0_d (e ω) (e ω) x →
        (X.mem x A' ↔ ¬ Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e d.Tneg) x)) ∧
      (∀ x, X.mem (e x) A' ↔ M.mem x A) ∧ (∀ x, X.mem (e x) E' ↔ M.mem x d.E) ∧
      (∀ T S, M.mem T d.W → M.mem S d.W →
        (∀ x, Fn0_d ω ω x → (Tp_projection_d I ω ω d.Q d.F T x ↔ ¬ Tp_projection_d I ω ω d.Q d.F S x)) →
        ∀ x, Fn0_d (e ω) (e ω) x →
          (Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e T) x ↔
            ¬ Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e S) x)) := by
  let X := extension_l M Z B R B G
  let Z' := preserves_zf_l O Z gen
  let K' := ZF.modelsKP Z'
  have wβ := oβ.transitive d.χ d.measure_lt ω d.omega_lt
  obtain_dep ⟨U',pool,count,family,compl⟩ := rq_forcing_family_l CM hw d.pair d.words d.count_measures d.pool
    (fun T tW => ⟨d.tree T tW,d.represent T tW⟩) pow size oβ wβ τβ O gen e gb ei ef ec μκ prod pow' size'
  have hw' := image_omega_l (hEN := Z'.1) e ei ef Z (internal_foundation_l O Z gen) hw
    (fun x => KP.difference_exists_d K' x (e ω))
  obtain_dep ⟨B',reals⟩ := baire_exists_l (kp_pair_l K') Z' hw'
  obtain_dep ⟨A',aB,aRead⟩ := co_projection_set_l Z' (Q := e d.Q) (F := e d.F) (T := e d.Tpos) reals
  obtain_dep ⟨E',eB,eRead⟩ := co_projection_set_l Z' (Q := e d.Q) (F := e d.F) (T := e d.Te) reals
  have fin (x : M.Domain) : Fn0_d ω ω x ↔ Fn0_d (e ω) (e ω) (e x) := by
    let ρ : Env M 2 := ⟨Fin.cases ω (fun _ => x),fun _ => x⟩
    exact (fn0_sat_l Z.1 ρ (.bound 0) (.bound 0) (.bound 1)).symm.trans
      ((delta0_image_l e ei ef (fn0_delta_l ..) ρ).trans (fn0_sat_l Z'.1 (image_env_l e ρ) ..))
  have preserve T (tW : M.mem T d.W) (x : M.Domain) :
      Tp_projection_d (kp_pair_l K') (e ω) (e ω) (e d.Q) (e d.F) (e T) (e x) ↔
        Tp_projection_d I ω ω d.Q d.F T x := by
    refine ⟨fun h => ?_,fun h => h.image_l Z Z' e ei ef d.pair⟩
    have fx := (fin x).mpr (fn0_of_function_l K' (h.elim fun _ h => h.2.2.1))
    exact tp_projection_reflect_l Z Z' e ei ef hw hw' (ZFC.dc_l I CM hw) d.pair d.words (d.tree T tW)
      (fn0_function_l K fx) h
  exact_pack ⟨B',A',E',U',reals,aB,eB,pool,count,fun T h => ⟨(family T h).1,fun x p =>
    ((family T h).2 x (fn0_of_function_l K' (p.elim fun _ h => h.2.2.1))).mp p⟩,
    fun x => ⟨aRead x,eRead x⟩,
    fun x hx => (aRead x).trans (compl d.Tpos d.Tneg d.pos d.neg d.complement x hx),
    fun x => (aRead (e x)).trans ((preserve d.Tpos d.pos x).trans (d.pos_eq x).symm),
    fun x => (eRead (e x)).trans ((preserve d.Te d.test x).trans (d.test_eq x).symm),compl⟩

end YesMetaZFC.SetTheory.Pmax

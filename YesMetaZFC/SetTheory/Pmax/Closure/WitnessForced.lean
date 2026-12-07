import YesMetaZFC.SetTheory.Pmax.Closure.WitnessMaximality
import YesMetaZFC.Model.Forcing.Truth.CheckGroundExistence

/-! # 指定参数解释下的原 Pmax 最大性定理 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "N" => InnerModel.Relative.lr_model_l Z

/-- 指定 W1 的互补树解释，使 W2 成立的非零力迫条件足以推出 §13 的泛型结论。
    偏序和关系的实际秩低于准备 Woodin 即可，名称幂集及其界由原预算导出。 -/
theorem co_pmax_max_l {ω Ω Λ m B₀ K₀ ξ V B R z : M.Domain} {A₀ : (N).Domain}
    (d : Co_family_budget_d CM ω Ω Λ A₀.val) (wf : WellFounded M.mem)
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (zero : ∀ y, ¬ M.mem y z)
    (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I c)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀)
    (sub : M.MemberSubset A₀.val B₀) (ψ : Co_matrix_m 2)
    (rank : V_d I ξ V) (bV : M.mem B V) (rV : M.mem R V) (ξη : M.mem ξ d.η)
    (O : Cond_order_d M B R B)
    (force : Some_check_forces_d B R B (co_w2_m ψ (.bound 0) (.bound 1) (.bound 2) (.bound 3))
      (fun i : Fin 4 => [ω,d.Q,d.F,d.Tpos].get i)) : Co_pmax_max_d CM ω Ω z B₀ A₀ ψ := by
  obtain_dep ⟨_,U,_,_,reg,_,hU,_⟩ := d.woodin
  have up := ZF.v_mono_l I Z rank hU (reg.isCardinal.1.transitive.memberSubset ξη)
  have bu := up B bV
  have ru := up R rV
  obtain_dep ⟨W,τ,Y,W',ρ,oβ,pow,size,τβ,prod,pow',size',ρβ⟩ := d.forcing_names_l CM hw hΛ hU bu
  let φ : Formula 1 4 := co_w2_m ψ (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  let a : Fin 4 → M.Domain := fun i => [ω,d.Q,d.F,d.Tpos].get i
  have closed : φ.FreeClosed := co_w2_m_freeClosed ψ _ _ _ _ rfl rfl rfl rfl
  obtain_dep ⟨q,qB,qn,b,p,bb,pB,qb,qp,t,names,tf⟩ := force
  obtain_dep ⟨ν,checks,_⟩ := check_env_l Z qB a
  let ρ₀ : Env M 4 := ⟨t,fun _ => B⟩
  let ρ₁ : Env M 4 := ⟨ν.bound,fun _ => B⟩
  have regular := forces_closed_regular_l O Z φ closed ρ₀ (fun i => check_name_l M (check_range_l M Z) bb (names i))
  have qf := regular.1 p q pB ⟨qB,qn,qp⟩ tf
  have qf' := (check_forces_bases_l O Z φ closed a ρ₀ ρ₁ bb qB names checks ⟨qB,qn,qb⟩ (O.refl q qB)).mp qf
  exact co_pmax_max_forced_l CM d wf hw hΩ zero hΛ wΛ cof Λm meas baire tc sub ψ
    hU bu ru oβ pow size τβ prod pow' size' ρβ O qB ν.bound checks qf'

/-- 从原 Woodin 极限内的力迫秩界及实际 L(ℝ) 参数选出 W1 的解释。
    在该解释下，只需某个非零条件力迫 W2。 -/
theorem co_pmax_max_local_l {ω Ω Λ m B₀ K₀ ξ V B R z : M.Domain} {A₀ : (N).Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω)
    (zero : ∀ y, ¬ M.mem y z) (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I c)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀)
    (sub : M.MemberSubset A₀.val B₀) (ψ : Co_matrix_m 2)
    (rank : V_d I ξ V) (bV : M.mem B V) (rV : M.mem R V) (ξΛ : M.mem ξ Λ) (O : Cond_order_d M B R B) :
    ∃ d : Co_family_budget_d CM ω Ω Λ A₀.val, M.mem ξ d.η ∧
      (Some_check_forces_d B R B (co_w2_m ψ (.bound 0) (.bound 1) (.bound 2) (.bound 3))
        (fun i : Fin 4 => [ω,d.Q,d.F,d.Tpos].get i) → Co_pmax_max_d CM ω Ω z B₀ A₀ ψ) := by
  have la := (lr_iff_l Z ⟨baire,tc⟩ A₀.val).mp A₀.property
  obtain ⟨d,ξη⟩ := co_family_budget_above_l CM hw hΩ hΛ ξΛ cof Λm meas (wf.apply m) baire tc la sub
  exact ⟨d,ξη,co_pmax_max_l CM d wf hw hΩ zero hΛ wΛ cof Λm meas baire tc sub ψ rank bV rV ξη O⟩

end YesMetaZFC.SetTheory.Pmax

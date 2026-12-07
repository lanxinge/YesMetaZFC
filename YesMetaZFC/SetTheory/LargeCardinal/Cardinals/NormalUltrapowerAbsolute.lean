import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerCover
import YesMetaZFC.SetTheory.InnerModel.Separation.Formula

/-! # 共同低秩幂集上的全部公式真值

量词的两个方向分别消费实际子集种子与地面迹分离。有限赋值以副本关系
对应，不选择跨结构的宿主函数，也不把公式保持作为输入。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω κ U V P : M.Domain} (hU : FilterZF.Maximal_d (ℳ := M) κ U)
local_alias "N" => nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (And.left hU) (ZFC.models_zf_l hZFC)
variable (hω : M.IsOmega ω) (hωκ : M.mem ω κ) (hκ : M.IsOrdinal κ)
  (hn : Ed_nonprincipal_d U) (complete : Ed_complete_d κ κ U) (normal : Nm_normal_d κ U)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ V)
  (power : M.IsPowerSetOf P V)
  {B Q : (nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (And.left hU) (ZFC.models_zf_l hZFC)).Domain}
  (copy : Nu_copy_d hZFC hU V B)
  (target : (nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (And.left hU) (ZFC.models_zf_l hZFC)).IsPowerSetOf Q B)
include hω hωκ hκ hn complete normal rank power copy target

theorem nu_power_forward_l {A : M.Domain} (hA : M.mem A P) :
    ∃ q, (N).mem q Q ∧ Nu_copy_d hZFC hU A q := by
  obtain_dep ⟨q, hc⟩ := nu_rank_subset_copy_l hZFC hU hω hωκ hκ hn complete normal rank ((power A).mp hA)
  refine ⟨q, (target q).mpr (fun v hv => ?_), hc⟩
  obtain_dep ⟨x, hx, image⟩ := (hc v).mp hv
  exact (copy v).mpr ⟨x, ((power A).mp hA) x hx, image⟩

omit hω hωκ hκ hn complete normal rank in
theorem nu_power_backward_l {q : (N).Domain} (hq : (N).mem q Q) :
    ∃ A, M.mem A P ∧ Nu_copy_d hZFC hU A q := by
  obtain_dep ⟨A, sub, read⟩ := nu_trace_l hZFC hU V q
  refine ⟨A, (power A).mpr sub, fun v => ?_⟩
  constructor
  · intro hv
    obtain_dep ⟨x, hx, image⟩ := (copy v).mp (((target q).mp hq) v hv)
    exact ⟨x, (read x v hx image).mp hv, image⟩
  · rintro ⟨x, hx, image⟩
    exact (read x v (sub x hx) image).mpr hx


/-- 完整共同层的原公式同构真值；复杂度任意，量词遍历全部实际子集。 -/
theorem nu_power_pure_truth_l {n : Nat} (φ : Formula 0 n) (hφ : φ.FreeClosed)
    (ρ : Env (rt_model_l P ⟨⟨V, (power V).mpr (fun _ h => h)⟩⟩) n) (η : Env (rt_model_l Q ⟨⟨B, (target B).mpr (fun _ h => h)⟩⟩) n)
    (images : ∀ i, Nu_copy_d hZFC hU (ρ.bound i).val (η.bound i).val) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ φ ↔
      Definitional.Semantics.satisfies Semantics.interpretation η φ := by
  induction φ <;> simp only [Definitional.Formula.FreeClosed] at hφ
  case truth | falsum => rfl
  case mem a b =>
    cases a with
    | free i => cases hφ.1
    | bound i =>
      cases b with
      | free j => cases hφ.2
      | bound j => exact (nu_rank_copy_member_l hZFC hU hω hωκ hκ hn complete rank
          ((power (ρ.bound j).val).mp (ρ.bound j).property) (images i) (images j)).symm
  case atom s h ts => exact (Nat.not_lt_zero _ h).elim
  case neg φ ih => exact not_congr (ih hφ ρ η images)
  case conj φ ψ ih jh => exact and_congr (ih hφ.1 ρ η images) (jh hφ.2 ρ η images)
  case disj φ ψ ih jh => exact or_congr (ih hφ.1 ρ η images) (jh hφ.2 ρ η images)
  case imp φ ψ ih jh => exact imp_congr (ih hφ.1 ρ η images) (jh hφ.2 ρ η images)
  case iff φ ψ ih jh => exact iff_congr (ih hφ.1 ρ η images) (jh hφ.2 ρ η images)
  case existsE φ ih =>
    constructor
    · rintro ⟨x, hx⟩
      obtain_dep ⟨q, hq, xq⟩ := nu_power_forward_l hZFC hU hω hωκ hκ hn complete normal rank power copy target x.property
      exact ⟨⟨q, hq⟩, (ih hφ (ρ.push x) (η.push ⟨q, hq⟩) (Fin.cases xq images)).mp hx⟩
    · rintro ⟨q, hq⟩
      obtain_dep ⟨x, hx, xq⟩ := nu_power_backward_l hZFC hU power copy target q.property
      exact ⟨⟨x, hx⟩, (ih hφ (ρ.push ⟨x, hx⟩) (η.push q) (Fin.cases xq images)).mpr hq⟩
  case forallE φ ih =>
    constructor
    · intro all q
      obtain_dep ⟨x, hx, xq⟩ := nu_power_backward_l hZFC hU power copy target q.property
      exact (ih hφ (ρ.push ⟨x, hx⟩) (η.push q) (Fin.cases xq images)).mp (all ⟨x, hx⟩)
    · intro all x
      obtain_dep ⟨q, hq, xq⟩ := nu_power_forward_l hZFC hU hω hωκ hκ hn complete normal rank power copy target x.property
      exact (ih hφ (ρ.push x) (η.push ⟨q, hq⟩) (Fin.cases xq images)).mpr (all ⟨q, hq⟩)

theorem nu_power_truth_l {n : Nat} (φ : Formula 1 n) (hφ : φ.FreeClosed)
    (ρ : Env (rt_model_l P ⟨⟨V, (power V).mpr (fun _ h => h)⟩⟩) n) (η : Env (rt_model_l Q ⟨⟨B, (target B).mpr (fun _ h => h)⟩⟩) n)
    (images : ∀ i, Nu_copy_d hZFC hU (ρ.bound i).val (η.bound i).val) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ :=
  (source_core_sat_l φ ρ).symm.trans
    ((nu_power_pure_truth_l hZFC hU hω hωκ hκ hn complete normal rank power copy target
      (source_core_l φ) (source_core_closed_l φ hφ) ρ η images).trans (source_core_sat_l φ η))

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω κ U V : M.Domain} (hU : FilterZF.Maximal_d (ℳ := M) κ U)
local_alias "N" => nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (And.left hU) (ZFC.models_zf_l hZFC)

/-- 同一副本关系的 Δ₀ 真值直接在两个完整模型中对应，无需切片模型公理。 -/
theorem nu_delta_l (hω : M.IsOmega ω) (hωκ : M.mem ω κ) (hκ : M.IsOrdinal κ)
    (hn : Ed_nonprincipal_d U) (complete : Ed_complete_d κ κ U) (normal : Nm_normal_d κ U)
    (rank : V_d I κ V) {n : Nat} (φ : Formula 1 n) (closed : φ.FreeClosed) (delta : φ.IsDelta0)
    (ρ : Env M n) (η : Env (N) n)
    (bounds : ∀ i, M.MemberSubset (ρ.bound i) V)
    (images : ∀ i, Nu_copy_d hZFC hU (ρ.bound i) (η.bound i)) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
  obtain_dep ⟨B, copy, _⟩ := nu_rank_transitive_copy_l hZFC hU hω hωκ hκ hn complete normal rank
  let A : Structure := {
    Domain := {p : M.Domain × (N).Domain // M.MemberSubset p.1 V ∧ Nu_copy_d hZFC hU p.1 p.2}
    nonempty := ⟨⟨(V, B), (fun _ h => h), copy⟩⟩
    mem a b := M.mem a.val.1 b.val.1 }
  let f : A.Domain → M.Domain := fun a => a.val.1
  let g : A.Domain → (N).Domain := fun a => a.val.2
  have fi : Function.Injective f := by
    intro a b eq
    change a.val.1 = b.val.1 at eq
    exact Subtype.ext (Prod.ext eq ((eq ▸ a.property.2).unique_l hZFC hU b.property.2))
  have gi : Function.Injective g := by
    intro a b eq
    change a.val.2 = b.val.2 at eq
    exact Subtype.ext (Prod.ext (a.property.2.source_unique_l hZFC hU (eq.symm ▸ b.property.2)) eq)
  have fp a x : M.mem x (f a) ↔ ∃ b : A.Domain, A.mem b a ∧ f b = x := by
    constructor
    · intro hx
      have hxV := a.property.1 x hx
      obtain_dep ⟨q, image⟩ := nu_image_total_l I hU.1 Z x
      have c : Nu_copy_d hZFC hU x q := nu_rank_pred_l Z hZFC hω hωκ hκ hU hn complete rank hxV image
      exact ⟨⟨(x, q), (v_transitive_l I rank) x hxV, c⟩, hx, rfl⟩
    · rintro ⟨b, h, eq⟩
      exact eq ▸ h
  have gp a q : (N).mem q (g a) ↔ ∃ b : A.Domain, A.mem b a ∧ g b = q := by
    constructor
    · intro h
      obtain_dep ⟨x, hx, image⟩ := (a.property.2 q).mp h
      have hxV := a.property.1 x hx
      have c : Nu_copy_d hZFC hU x q := nu_rank_pred_l Z hZFC hω hωκ hκ hU hn complete rank hxV image
      exact ⟨⟨(x, q), (v_transitive_l I rank) x hxV, c⟩, hx, rfl⟩
    · rintro ⟨b, h, eq⟩
      exact eq ▸ (nu_rank_copy_member_l hZFC hU hω hωκ hκ hn complete rank a.property.1 b.property.2 a.property.2).mpr h
  let θ : Env A n := ⟨fun i => ⟨(ρ.bound i, η.bound i), bounds i, images i⟩,
    fun _ => ⟨(V, B), (fun _ h => h), copy⟩⟩
  exact (Formula.closed_env_l φ closed (ρ := image_env_l f θ) (η := ρ) rfl).symm.trans
    ((delta0_image_l f fi fp delta θ).symm.trans
      ((delta0_image_l g gi gp delta θ).trans
        (Formula.closed_env_l φ closed (ρ := image_env_l g θ) (η := η) rfl)))

end YesMetaZFC.SetTheory.LargeCardinal

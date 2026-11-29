import YesMetaZFC.SetTheory.Stationary.CountableHullSandwich
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinCountableRecovery
import YesMetaZFC.Model.SetTheory.Reflection.ElementaryRecovery

/-! # 坏壳反证中的同一目标内部壳

用背景中的实际 Skolem 图生成壳，最小性使其留在原大壳中；同一 Woodin
强目标的可数闭性回收壳和编号图，再回收完整内部初等性。Skolem 图本身
只须属于原大壳，不必额外要求它属于强目标。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

/-- ST8 的实际壳同时保留种子、原大壳包含、目标归属和目标内部初等性。 -/
theorem ch_target_hull_l {ω χ H c R X d S κ ℓ V R₀ A₀ V₀ N S₀ B₀ i κ' : M.Domain}
    (hω : M.IsOmega ω) (regular : M.IsRegularCardinal I χ) (above : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (hwX : M.mem ω X)
    (strong : Wd_closed_strength_d Z ω κ ℓ V R₀ A₀ V₀ N S₀ B₀ i κ')
    {e U T u C Q D K A : M.Domain} (hUN : M.mem U N)
    (target : Smem_d I e U T) (skolem : Ssk_d I ω e U u C Q D K A)
    (hDX : M.mem D X) (hAX : M.mem A X)
    {B : M.Domain} (hBU : M.MemberSubset B U) (hBX : M.MemberSubset B X)
    (count : M.CardinalLessOrEqual I B ω) : ∃ Y b W g,
      Ssub_d I e b U T Y W ∧ Selem_d I ω e b ∧
      M.MemberSubset B Y ∧ M.MemberSubset Y X ∧ M.mem Y N ∧ M.mem g N ∧
      M.IsSetInjectionFromTo I g Y ω ∧ M.mem e N ∧ M.mem b N ∧
      Rr_truth_d I (n := 2) N S₀ (selem_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 1) .newest)
        (Fin.cases b (Fin.cases e (fun _ => ω))) := by
  obtain ⟨Y,b,W,sy,ey,by',yx,small⟩ := ch_hull_inside_l hZFC hω regular above hH model sub elem
    hwX target.1 skolem hDX hAX hBU hBX count
  obtain ⟨hYN,g,hgN,inj⟩ := strong.countable_l hω
    (fun y hy => strong.transitive U hUN y (sy.subset y hy)) small
  obtain ⟨_,n,_,mn,_,_,zn⟩ := strong.models
  let nn : Nonempty {x // M.mem x N} := ⟨⟨ω,strong.omega_mem⟩⟩
  let 𝒩 := rt_model_l N nn
  have native := ZFC.models_zf_l (zn.membership_l I Z hω mn nn)
  let J := kp_pair_l (ZF.modelsKP native)
  obtain ⟨e',T',b',W',_,_,inside,eqe,eqb⟩ := rt_selem_recover_l Z strong.transitive nn native
    hω strong.omega_mem hUN hYN target sy ey
  let φ : Formula 1 3 := selem_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 1) .newest
  let ρ : Env 𝒩 3 := ⟨Fin.cases b' (Fin.cases e' (fun _ => ⟨ω,strong.omega_mem⟩)),fun _ => b'⟩
  have truth : Formula.satisfies ρ φ := (selem_sat_l J native.1 ρ (.bound 2) (.bound 1) .newest).mpr inside
  have transported := (smem_formula_l I mn nn φ ρ).mp truth
  have rr := (rr_truth_native_l I mn.1.2.1 φ (selem_m_freeClosed _ _ _ rfl rfl rfl) ρ.bound).mpr transported
  have values : (fun k => (ρ.bound k).val) = Fin.cases b'.val (Fin.cases e'.val (fun _ => ω)) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
  rw [values] at rr
  rw [eqe,eqb] at rr
  exact ⟨Y,b,W,g,sy,ey,by',yx,hYN,hgN,inj,eqe ▸ e'.property,eqb ▸ b'.property,rr⟩

end YesMetaZFC.SetTheory.Stationary

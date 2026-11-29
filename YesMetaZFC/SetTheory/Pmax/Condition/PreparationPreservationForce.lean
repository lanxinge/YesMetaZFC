import YesMetaZFC.SetTheory.Pmax.Condition.PreparationSliceNS
import YesMetaZFC.Model.Forcing.Reflection.Criterion
import YesMetaZFC.Model.Forcing.Truth.ClosedReading
import YesMetaZFC.SetTheory.Ideal.TwoStepStationary

/-! # 旧 NS 与第一不可数序数的原片段力迫句 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

def co_prepared_cut_m : Formula 1 4 :=
  .conj (Formula.isOmega (.bound 1)) (.conj (hartogs_m kpair_convention_l (.bound 0) (.bound 1))
    (co_old_ns_m (.bound 0) (.bound 2) (.bound 3)))

theorem co_prepared_cut_closed_l : co_prepared_cut_m.FreeClosed :=
  ⟨Formula.isOmega_freeClosed _ rfl,hartogs_m_freeClosed _ _ _ rfl rfl,co_old_ns_m_freeClosed _ _ _ rfl rfl rfl⟩

section
variable (I₀ : kpair_convention_l.Interpretation M)

/-- 原片段只消费两种已经证明的保持情形。二步情形记录原偏序及尾项的实际名称。 -/
set_predicate Co_cut_order_d / co_cut_order_m (ω Q R z) in M using I₀, (Extensional M) :=
  ⟪Proper_d(ω,Q,R,z) ∨ (Formula.satisfies_extensionalEq_iff_eq(z,Q) ∧
    ∃ B R₀ z₀ b A T W, cond_order_sat_l(B,R₀,z₀) ∧ Proper_d(ω,B,R₀,z₀) ∧
    two_step_sat_l(B,R₀,z₀,b,A,T,W,Q,R) ∧ name_sat_l(B,T) ∧
    force_closed_read_l[⟨(preord_m (.bound 0) (.bound 1) : Formula 1 2), preord_m_freeClosed _ _ rfl rfl⟩]
      (consₛ(A, constₛ(1,T)),B,R₀,z₀,b,T) ∧
    force_closed_read_l[⟨(ccc_exists_m (.bound 0) (.bound 1) : Formula 1 2), ccc_exists_m_freeClosed _ _ rfl rfl⟩]
      (consₛ(A, constₛ(1,T)),B,R₀,z₀,b,T))⟫

private set_predicate Co_cut_data_d / co_cut_data_m (v:15) in M using I₀, (Extensional M) :=
  ⟪Formula.satisfies_isOmega_iff(v[0]) ∧ Hartogs_d(v[1],v[0]) ∧ Formula.satisfies_isRegularCardinal_iff(v[2]) ∧
    v[0] ∈ v[2] ∧ H_d(v[2],v[3]) ∧ v[0] ∈ v[3] ∧ v[1] ∈ v[3] ∧ v[6] ∈ v[3] ∧
    Formula.satisfies_isPowerSet_iff(v[4],v[1]) ∧ Ns_ideal_d(v[1],v[5]) ∧ Co_cut_order_d(v[0],v[6],v[7],v[8]) ∧
    ng_name_sat_l(v[6],v[3],v[10]) ∧ Check_d(v[9],v[1],v[11]) ∧ Check_d(v[9],v[0],v[12]) ∧
    Check_d(v[9],v[4],v[13]) ∧ Check_d(v[9],v[5],v[14]) ∧
    v[11] ∈ v[3] ∧ v[12] ∈ v[3] ∧ v[13] ∈ v[3] ∧ v[14] ∈ v[3]⟫

end

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 两种准备呈示都在背景的实际求值扩张中保持同一组检查参数。 -/
theorem co_cut_order_preserves_l {ω κ Q R z b : M.Domain} (hw : M.IsOmega ω)
    (hκ : M.IsHartogsNumber I κ ω) (O : Cond_order_d M Q R z) (prep : Co_cut_order_d I ω Q R z)
    {G : M.Domain → Prop} (g : Generic_d M Q R z G) (bg : G b)
    (e : M.Domain → (extension_l M Z Q R z G).Domain) (ei : Function.Injective e)
    (ef : ∀ a x, (extension_l M Z Q R z G).mem x (e a) ↔ ∃ y, M.mem y a ∧ e y = x)
    (ev : ∀ a s, Check_d M b a s → Qval_d M Q R z G s (e a)) :
    let E := extension_l M Z Q R z G
    E.IsOmega (e ω) ∧
      E.IsHartogsNumber (kpair_interpretation_l E (extension_ext_l O Z g) (internal_pair_l O Z g)) (e κ) (e ω) ∧
      ∀ X, Oc_stationary_d κ X → Oc_stationary_d (e κ) (e X) := by
  rcases prep with proper | ⟨zero,B,R₀,z₀,b₀,A,T,W,ord,proper,step,nT,pre,ccc⟩
  · have ZE := preserves_zf_l O Z g
    have wE := image_omega_l (hEN := ZE.1) e ei ef Z (internal_foundation_l O Z g) hw
      (fun T => KP.difference_exists_d (ZF.modelsKP ZE) T (e ω))
    exact ⟨wE,proper_omega_one_l O CM g hw proper bg e ei ef ev hκ,
      fun X => (proper_stationary_l O CM g hw hκ proper bg e ei ef ev X).mpr⟩
  · subst z
    have hpre : Forces_d M B R₀ z₀ (preord_m (.bound 0) (.bound 1)) (ord_env_l M A T) b₀ :=
      (forces_env_l Z.1 _ (preord_m_freeClosed _ _ rfl rfl) _ _ (Fin.cases rfl (fun _ => rfl)) _).mp pre
    have hccc : Forces_d M B R₀ z₀ (ccc_exists_m (.bound 0) (.bound 1)) (ord_env_l M A T) b₀ :=
      (forces_env_l Z.1 _ (ccc_exists_m_freeClosed _ _ rfl rfl) _ _ (Fin.cases rfl (fun _ => rfl)) _).mp ccc
    obtain ⟨wE,kE,stat⟩ := oc_two_step_preservation_l CM hw hκ ord proper step O nT hpre hccc g bg e ev
    exact ⟨wE,kE,fun X => (stat X).mpr⟩

/-- 在原正则遗传片段内，任意非零条件力迫旧 NS 迹和第一不可数序数保持。
    使用原片段构造的四个检查名，避免在弱片段内调用背景 ZFC 的强迫保持定理。 -/
theorem co_preparation_cut_force_l {χ H c S : M.Domain} (reg : M.IsRegularCardinal I χ)
    (hH : H_d I χ H) (src : Smem_d I c H S)
    {Q R z b : (smdl_structure_l I (R := S) src.1.2.1).Domain}
    (v : Fin 4 → (smdl_structure_l I (R := S) src.1.2.1).Domain)
    (hw : M.IsOmega (v 1).val) (hκ : M.IsHartogsNumber I (v 0).val (v 1).val)
    (wχ : M.mem (v 1).val χ) (power : M.IsPowerSetOf (v 2).val (v 0).val)
    (ns : Ns_ideal_d (v 0).val (v 3).val)
    (O : Cond_order_d M Q.val R.val z.val) (pr : Co_cut_order_d I (v 1).val Q.val R.val z.val)
    (bQ : M.mem b.val Q.val) (bz : b.val ≠ z.val) :
    let L := smdl_structure_l I (R := S) src.1.2.1
    ∃ s : Fin 4 → L.Domain, (∀ i, Check_d L b (v i) (s i)) ∧
      Forces_d L Q R z co_prepared_cut_m ⟨s,fun _ => Q⟩ b := by
  let L := smdl_structure_l I (R := S) src.1.2.1
  obtain ⟨s,checks⟩ := Classical.axiomOfChoice (fun i =>
    co_slice_check_l CM hw reg.isLimitOrdinal wχ hH src bQ (v i))
  obtain ⟨μ,hμ⟩ := ng_name_exists_l M Z Q.val H
  let ρ : Env M 15 := ⟨fun i => [(v 1).val,(v 0).val,χ,H,(v 2).val,(v 3).val,Q.val,R.val,z.val,b.val,
    μ,(s 0).val,(s 1).val,(s 2).val,(s 3).val].get i,fun _ => μ⟩
  let t : Fin 15 → Term 15 := .bound
  let f : Fin 5 → Term 15 := Fin.cases (.bound 10) (fun i => .bound ⟨i.val + 11, by omega⟩)
  let α := co_cut_data_m t
  let φ := lr_rel_m co_prepared_cut_m (.bound 0) (fun i => .bound i.succ)
  have closed : φ.FreeClosed := lr_rel_closed_l _ co_prepared_cut_closed_l _ _ rfl (fun _ => rfl)
  have fc : ∀ i, (f i).freeSupport = [] := Fin.cases rfl (fun _ => rfl)
  have valid (N : Structure.{u}) (CN : N.Models ZFC) (ZN : N.Models ZF) (η : Env N 15)
      (O : Cond_order_d N (η.bound 6) (η.bound 7) (η.bound 8)) (premise : Formula.satisfies η α)
      {U : N.Domain → Prop} (g : Generic_d N (η.bound 6) (η.bound 7) (η.bound 8) U) (bu : U (η.bound 9))
      (ξ : Env (extension_l N ZN (η.bound 6) (η.bound 7) (η.bound 8) U) 5)
      (hξ : ∀ i, Qval_d N (η.bound 6) (η.bound 7) (η.bound 8) U ((f i).eval η) (ξ.bound i)) :
      Formula.satisfies ξ φ := by
    let Iₙ := kp_pair_l (ZF.modelsKP ZN)
    obtain ⟨w,k,r,wχ,H,wH,kH,qH,pow,ns,pr,hμ,cκ,cω,cP,cJ,nκ,nω,nP,nJ⟩ :=
      (co_cut_data_sat_l Iₙ CN.1 η t).mp premise
    obtain ⟨c₀,S₀,s₀⟩ := smdl_membership_l Iₙ ZN ⟨η.bound 1,kH⟩
    let E := extension_l N ZN (η.bound 6) (η.bound 7) (η.bound 8) U
    let Y := ξ.bound 0
    obtain ⟨e,ev,ef,ei⟩ := check_map_l O ZN g bu
    have get := ng_value_l O ZN g hμ (hξ 0)
    have xκ : ξ.bound 1 = e (η.bound 1) := qval_unique_l (hξ 1) (ev _ _ cκ)
    have xω : ξ.bound 2 = e (η.bound 0) := qval_unique_l (hξ 2) (ev _ _ cω)
    have xP : ξ.bound 3 = e (η.bound 4) := qval_unique_l (hξ 3) (ev _ _ cP)
    have xJ : ξ.bound 4 = e (η.bound 5) := qval_unique_l (hξ 4) (ev _ _ cJ)
    let a : {x : E.Domain // E.mem x Y} := ⟨ξ.bound 1,(get _).mpr ⟨η.bound 11,nκ,hξ 1⟩⟩
    let w₀ : {x : E.Domain // E.mem x Y} := ⟨ξ.bound 2,(get _).mpr ⟨η.bound 12,nω,hξ 2⟩⟩
    let p : {x : E.Domain // E.mem x Y} := ⟨ξ.bound 3,(get _).mpr ⟨η.bound 13,nP,hξ 3⟩⟩
    let j : {x : E.Domain // E.mem x Y} := ⟨ξ.bound 4,(get _).mpr ⟨η.bound 14,nJ,hξ 4⟩⟩
    let ny : Nonempty {x : E.Domain // E.mem x Y} := ⟨a⟩
    let F := rt_model_l (M := E) Y ny
    let ζ : Env F 4 := ⟨Fin.cases a (Fin.cases w₀ (Fin.cases p (Fin.cases j (fun i => Fin.elim0 i)))),fun _ => a⟩
    have trans := ng_transitive_l O ZN g (ZF.h_transitive_l Iₙ ZN H) get
    have kept := co_cut_order_preserves_l CN w k O pr g bu e ei ef ev
    have result := co_slice_preservation_l CN w k r.isLimitOrdinal wχ H s₀ wH kH qH pow ns O g bu
      e ei ef ev kept get ny a w₀ p j xκ xω xP xJ
    apply (sc_relative_sat_l trans ny co_prepared_cut_m co_prepared_cut_closed_l ζ ξ (.bound 0)
      (fun i => .bound i.succ) rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (fun i => Fin.elim0 i)))))).mpr
    apply (Formula.satisfies_conj_iff ..).mpr
    refine ⟨(Formula.satisfies_isOmega_iff ζ (.bound 1)).mpr result.1,(Formula.satisfies_conj_iff ..).mpr
      ⟨?_,(co_old_ns_sat_l ζ (.bound 0) (.bound 2) (.bound 3)).mpr result.2.2⟩⟩
    let u : Fin 2 → Term 4 := Fin.cases (.bound 0) (fun _ => .bound 1)
    have h := (Formula.satisfies_bind ζ u (hartogs_m kpair_convention_l (.bound 0) (.bound 1))).mpr
      ((Formula.closed_env_l _ (hartogs_m_freeClosed _ _ _ rfl rfl)
        (funext (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))).mpr result.2.1)
    exact h
  have input : Formula.satisfies ρ α := (co_cut_data_sat_l I Z.1 ρ t).mpr
    ⟨hw,hκ,reg,wχ,hH,(v 1).property,(v 0).property,Q.property,power,ns,pr,hμ,
      (checks 0).2.1,(checks 1).2.1,(checks 2).2.1,(checks 3).2.1,
      (s 0).property,(s 1).property,(s 2).property,(s 3).property⟩
  have names : ∀ i, Name_d M Q.val ((f i).eval ρ) := Fin.cases hμ.1 (Fin.cases (checks 0).2.2
    (Fin.cases (checks 1).2.2 (Fin.cases (checks 2).2.2 (Fin.cases (checks 3).2.2 (fun i => Fin.elim0 i)))))
  have force := forces_of_countable_generics_l (Γ := ZFC) φ closed α
    (co_cut_data_m_freeClosed t (fun _ => rfl)) f (.bound 6) (.bound 7) (.bound 8) (.bound 9)
    fc rfl rfl rfl rfl (fun N ZN CN _ η O _ _ _ h U g bu ξ hξ => valid N CN ZN η O h g bu ξ hξ)
    Z CM ρ O names bQ bz input
  have ev : (fun i => (f i).eval ρ) = Fin.cases μ (fun i => (s i).val) := funext (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))))
  rw [ev] at force
  exact ⟨s,fun i => (checks i).1,co_slice_force_l CM hw reg.isLimitOrdinal wχ hH src O bQ bz hμ
    co_prepared_cut_m co_prepared_cut_closed_l ⟨s,fun _ => Q⟩ (fun i => (checks i).2.2) force⟩

end YesMetaZFC.SetTheory.Pmax

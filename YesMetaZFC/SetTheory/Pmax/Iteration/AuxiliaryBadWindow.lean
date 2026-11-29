import YesMetaZFC.SetTheory.Pmax.Iteration.AuxiliaryArchiveGround
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationArchiveWindow

/-! # 原地面公式和同一辅助扩张中的实际坏窗口 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing Model.Forcing.Internal
universe u v
variable {M N : Structure.{u}}

/-- 十个原值依次为 ω、指令域、公式码、阶段域、零、临界参数、理想、末阶段、
    窗口的根值、根模型码。 -/
def il_window_fixed_m : List (Fin 22 × Fin 10) :=
  il_archive_window_slots_m 0 1 2 3 4 5 6 7 8 9

private def Il_aux_window_result_d {F : Structure.{v}} (Z : F.Models ZF) (b : Fin 10 → F.Domain)
    (P : F.Domain) (good ground : Prop) : Prop :=
  let I := kp_pair_l (ZF.modelsKP Z)
  ∀ (X R : F.Domain) (src : Smdl_d I (b 9) X R),
    F.mem (b 5) X → F.mem (b 6) X → (smdl_structure_l I (R := R) src.2.1).Models KP →
    Sc_theory_d I (b 0) X R → Sc_uniform_d I (b 0) X R (b 5) →
    F.IsCartesianProduct I (b 1) (b 0) P → Scode_d I (b 0) (b 2) →
    let bad : Prop := Il_bad_window_d Z (b 0) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9)
    (good ↔ bad) ∧ (bad → ground)

/-- 一个符合预算公式的非零条件被真实泛型接受，当且仅当在该扩张中
    同一个固定根码、长度和根窗口存在实际坏历史。 -/
theorem il_aux_bad_window_l (kp : M.Models KP) (zc : N.Models ZFC)
    (sep : Sep_schema_d M) (power : ∀ A, ∃ P, M.IsPowerSetOf P A)
    (enum : ∀ A, ∃ ν H, M.IsOrdinal ν ∧ M.IsSetFunctionFromTo (kp_pair_l kp) H ν A ∧
      M.IsSetSurjectiveOnto (kp_pair_l kp) H ν A)
    (wf : WellFounded M.mem) (wn : WellFounded N.mem) (j : M.Domain → N.Domain)
    (ji : Function.Injective j) (jf : ∀ a x, N.mem x (j a) ↔ ∃ y, M.mem y a ∧ j y = x)
    (a : Fin 10 → M.Domain) (hw : M.IsOmega (a 0)) (s : Fin 8 → M.Domain) (frame : Il_ground_frame_d 0 a s)
    {G : N.Domain → Prop} (g : Generic_d N (j (s 6)) (j (s 7)) (j (s 6)) G) :
    let kn := ZF.modelsKP (ZFC.models_zf_l zc)
    let F := ext_structure_l (il_weak_names_l kn wn (j (s 6))) G
    ∃ (f : M.Domain → F.Domain) (zfc : F.Models ZFC),
      (∀ x, (f x).val = ground_map_l N wn (j x)) ∧ Function.Injective f ∧
      (∀ x y, F.mem y (f x) ↔ ∃ t, M.mem t x ∧ f t = y) ∧
      Il_aux_window_result_d (ZFC.models_zf_l zfc) (f ∘ a) (f (s 1))
        (∃ q, G (j q) ∧ Check_forces_at_d (s 6) (s 7) (s 6) q
          (il_frame_test_m 0 il_window_fixed_m) (il_frame_values_m a s))
        (Formula.satisfies ⟨a,fun _ => a 0⟩ (il_bad_ground_m 0 il_window_fixed_m .bound)) := by
  obtain ⟨f,zfc,V,U,W,E,S,e,D,T,k,fmap,fi,full,ωF,prod,lim,rV,aV,_,νμ,lim',rU,μθ,lim'',rW,_,
    ew,ord,dw,ref,eq,_⟩ := il_aux_ground_budget_l kp zc sep power enum wf wn j ji jf 0 il_window_fixed_m a hw s frame g
  refine ⟨f,zfc,fmap,fi,full,?_⟩
  intro X R src κX JX kX th un ops codes
  let F := ext_structure_l (il_weak_names_l (ZF.modelsKP (ZFC.models_zf_l zc)) wn (j (s 6))) G
  let b := f ∘ a
  let wanted := il_archive_window_slots_m (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9)
  have fixed q (hq : q ∈ wanted) : F.mem q.2 (f (s 0)) := by
    change q ∈ il_window_fixed_m.map (fun p => (p.1,f (a p.2))) at hq
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
    exact (image_member_l f fi full).mpr (frame.2.2.2 p.2)
  have exact_window : Il_param_archive_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc)))
      (b 0) (f (s 1)) (f (s 4)) (f (s 0)) wanted ↔
      Il_bad_window_d (ZFC.models_zf_l zfc) (b 0) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9) := by
    exact il_bad_window_archive_iff_l zfc ωF src κX JX kX th un prod ops codes
      lim rV aV νμ lim' rU μθ lim'' rW ew ord dw ref fixed
  have compare := eq.trans exact_window
  refine ⟨compare,fun bad => ?_⟩
  obtain ⟨q,_,hq⟩ := compare.mpr bad
  exact (il_bad_ground_sat_l kp ⟨a,fun _ => a 0⟩ 0 il_window_fixed_m .bound).mpr ⟨s,frame,q,hq⟩

end YesMetaZFC.SetTheory.Pmax

import YesMetaZFC.SetTheory.Pmax.Condition.ConditionOrder
import YesMetaZFC.SetTheory.Pmax.Condition.ConditionUniform
import YesMetaZFC.SetTheory.Pmax.Condition.UlamMatrix
import YesMetaZFC.SetTheory.Pmax.Hull.TransitiveKP

/-! # 从条件公理恢复第一行的原生迭代数据 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- KP 给出实际基本运算，序数枚举给出已界定纤维的选择图。 -/
private theorem co_condition_algebra_l {D c R : M.Domain} (src : Smem_d I c D R)
    (tr : M.TransitiveSet D) (kD : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (choice : let E := smdl_structure_l I (R := R) src.1.2.1
      ∀ A, ∃ ν f, E.IsOrdinal ν ∧ E.IsSetBijectionFromTo (kp_pair_l kD) f ν A) :
    Sc_algebra_d D := by
  let E := smdl_structure_l I (R := R) src.1.2.1
  have close := il_kp_rudimentary_l Z src tr kD
  have op k a b (aD : M.mem a D) (bD : M.mem b D) : ∃ d, M.mem d D ∧ Rd_fun_d k a b a d := by
    obtain_dep ⟨d,hd⟩ := rd_fun_exists_l kp k a b a
    exact ⟨d,close k a b a aD bD aD d hd,hd⟩
  refine ⟨fun a b => op .pair a b,fun a aD => op .union a a aD aD,?_,?_,fun a b => op .fibers a b⟩
  · intro a b aD bD
    obtain_dep ⟨d,dD,pr⟩ := op .prod a b aD bD
    exact ⟨d,dD,fun t => (pr t).trans ⟨fun ⟨x,y,xa,yb,tag⟩ => ⟨x,xa,y,yb,tag⟩,
      fun ⟨x,xa,y,yb,tag⟩ => ⟨x,y,xa,yb,tag⟩⟩⟩
  · intro A B R aD bD rD total
    let a : E.Domain := ⟨A,aD⟩
    let b : E.Domain := ⟨B,bD⟩
    let r : E.Domain := ⟨R,rD⟩
    have mem (x y : E.Domain) := smem_member_l I src.1 src.2 x y
    have entry (x y f : E.Domain) : Rd_entry_d x y f ↔ Rd_entry_d x.val y.val f.val := by
      let ρ : Env E 3 := ⟨fun i => [x,y,f].get i,fun _ => x⟩
      exact (rd_entry0_sat_l kD.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
        ((smem_delta_image_l I src tr (rd_entry0_delta_l ..) ρ).trans (rd_entry0_sat_l Z.1 ..))
    obtain_dep ⟨ν,e,ord,bij⟩ := choice b
    obtain_dep ⟨f,fn,sub⟩ := co_ordinal_bounded_choice_l kD ord bij (R := r) (A := a) (by
      intro x xa
      obtain_dep ⟨y,yB,xy⟩ := total x.val ((mem x a).mp xa)
      let y₀ : E.Domain := ⟨y,tr B bD y yB⟩
      exact ⟨y₀,(mem y₀ b).mpr yB,(entry x y₀ r).mpr xy⟩)
    let ρ : Env E 3 := ⟨fun i => [a,b,f].get i,fun _ => a⟩
    let η : Env E 2 := ⟨fun i => [f,r].get i,fun _ => a⟩
    refine ⟨f.val,f.property,?_,?_⟩
    · exact (fn0_sat_l Z.1 (image_env_l (M := E) (N := M) Subtype.val ρ) (.bound 0) (.bound 1) (.bound 2)).mp
        ((smem_delta_image_l I src tr (fn0_delta_l ..) ρ).mp
          ((fn0_sat_l kD.1 ρ (.bound 0) (.bound 1) (.bound 2)).mpr fn))
    · exact (Formula.satisfies_subset_iff (image_env_l (M := E) (N := M) Subtype.val η) (.bound 0) (.bound 1)).mp
        ((smem_delta_image_l I src tr (.atom ..) η).mp
          ((Formula.satisfies_subset_iff η (.bound 0) (.bound 1)).mpr sub))

/-- 原根的 KP、ZFC° 与原生高度已经给出分离运算、选择和统一化。 -/
theorem co_condition_theory_l {ω D c R : M.Domain} (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (src : Smem_d I c D R) (tr : M.TransitiveSet D)
    (kD : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    {w k : (smdl_structure_l I (R := R) src.1.2.1).Domain}
    (ow : (smdl_structure_l I (R := R) src.1.2.1).IsOmega w)
    (height : (smdl_structure_l I (R := R) src.1.2.1).IsHartogsNumber (kp_pair_l kD) k w)
    (circle : Co_zfc_circle_d (kp_pair_l kD) k) :
    Sc_theory_d I ω D R ∧ Sc_uniform_d I ω D R k.val :=
  ⟨sc_theory_of_schema_l Z wf hw src tr (Co_zf_core_d.separates_l circle.core)
      (co_condition_algebra_l Z src tr kD circle.choice),
    sc_uniform_of_schema_l Z wf hw src tr k.property
      (co_branch_uniform_l kD (co_hartogs_omega_limit_l kD ow height) circle.branch)⟩

/-- 在良基背景中，条件自己的公理给出后继迭代需要的完整原生行。
    相对幂集是条件内的原集合，统一化来自临界长的实际部分函数树。 -/
theorem Co_pmax_condition_d.row_l {ω Ω z p : M.Domain} (P : Co_pmax_condition_d Z ω Ω z p)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) :
    ∃ B, Co_row_d Z ω P.c P.D P.R P.k.val P.J.val B := by
  let E := smdl_structure_l I (R := P.R) P.src.1.2.1
  have lim := co_hartogs_omega_limit_l P.kpD P.omega P.height
  let ρ : Env E 1 := ⟨fun _ => P.k,fun _ => P.k⟩
  have lim₀ : M.IsLimitOrdinal P.k.val := (KP.limit0_sat_l kp (image_env_l (M := E) (N := M) Subtype.val ρ) .newest).mp
    ((smem_delta_image_l I P.src P.transitive (KP.limit0_delta_l _) ρ).mp
      ((KP.limit0_sat_l P.kpD ρ .newest).mpr lim))
  obtain_dep ⟨theory,uniform⟩ := co_condition_theory_l Z wf hw P.src P.transitive P.kpD P.omega P.height P.circle
  obtain_dep ⟨B,C,pow,_⟩ := P.circle.double_power
  have mem (a b : E.Domain) := smem_member_l I P.src.1 P.src.2 a b
  have sub (a b : E.Domain) : E.MemberSubset a b ↔ M.MemberSubset a.val b.val := by
    refine ⟨fun h x xa => ?_,fun h x xa => (mem x b).mpr (h x.val ((mem x a).mp xa))⟩
    let x₀ : E.Domain := ⟨x,P.transitive a.val a.property x xa⟩
    exact (mem x₀ b).mp (h x₀ ((mem x₀ a).mpr xa))
  have power : FilterZF.Source_d P.D P.k.val B.val := by
    intro a
    constructor
    · intro ha
      have aD := P.transitive B.val B.property a ha
      let a₀ : E.Domain := ⟨a,aD⟩
      exact ⟨aD,(sub a₀ P.k).mp ((pow a₀).mp ((mem a₀ B).mpr ha))⟩
    · rintro ⟨aD,ha⟩
      let a₀ : E.Domain := ⟨a,aD⟩
      exact (mem a₀ B).mp ((pow a₀).mpr ((sub a₀ P.k).mpr ha))
  exact_pack ⟨B.val,P.transitive,P.src,P.k.property,P.J.property,B.property,P.kpD,lim₀,P.bounded,theory,uniform,
    power,P.ideal,P.normal⟩

/-- 直接在实际 Pmax 条件的传递载体内运行调度。条件的理想与临界点就是调度的原参数。 -/
theorem Co_pmax_condition_d.ulam_l {ω Ω z p : M.Domain}
    (P : Co_pmax_condition_d Z ω Ω z p) (hw : M.IsOmega ω) :
    let W := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := P.R) P.src.1.2.1
    ∃ L B F : W.Domain, W.IsCartesianProduct (kp_pair_l P.kpD) L P.k P.w ∧
      W.IsPowerSetOf B P.k ∧ Fn0_d L B F ∧
      (∀ q S, Rd_entry_d q S F → Id_pos_d P.k P.J S ∧ Oc_stationary_d P.k S) ∧
      ∀ q r S T, Rd_entry_d q S F → Rd_entry_d r T F → q ≠ r →
        ∀ a, W.mem a S → ¬ W.mem a T := by
  let W := smdl_structure_l I (R := P.R) P.src.1.2.1
  have nw : M.IsOmega P.w.val := by
    rw [P.omega_eq]
    exact hw
  have bounded : Id_bounded_d (M := W) P.k P.J := fun a ak =>
    (smem_member_l I P.src.1 P.src.2 a P.J).mpr (P.bounded a.val ((smem_member_l I P.src.1 P.src.2 a P.k).mp ak))
  exact co_ulam_schedule_circle_l Z P.kpD Subtype.val (fun _ _ h => Subtype.ext h)
    (smem_full_l I P.src P.transitive) P.omega nw P.height P.circle P.ideal bounded P.normal

end YesMetaZFC.SetTheory.Pmax

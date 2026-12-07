import YesMetaZFC.SetTheory.Pmax.Iteration.ReflectedIterability
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationLiftedFilters

/-! # 实际小模型的泛型迭代良基性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 任意实际小迭代由其原滤子逐段提升。各比较图反映成员关系，故大行的良基性
    保证同一阶段的小行良基，包括母背景的 ω₁ 末端。 -/
theorem il_small_history_wf_l
    {ω N c R α T Q G V z d D S m P Ω : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (src : Smem_d I c N R) (trN : M.TransitiveSet N)
    (theory : (smdl_structure_l I (R := R) src.1.2.1).Models Il_source_axiom_d) {wN : M.mem ω N}
    (wω : (smdl_structure_l I (R := R) src.1.2.1).IsOmega ⟨ω,wN⟩)
    (κ J : (smdl_structure_l I (R := R) src.1.2.1).Domain)
    (oκ : (smdl_structure_l I (R := R) src.1.2.1).IsOrdinal κ)
    (ideal : Id_ideal_d κ J) (points : Id_nonprincipal_d κ J)
    (prec : Id_precipitous_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨ω,wN⟩ κ J)
    (small : It_diagram_d I ω α T Q G)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (hz : ∀ x, ¬ M.mem x z) (zd : Rd_entry_d z d Q)
    (steps : Il_input_successors_d Z ω α Q G z κ.val J.val V) (limits : Il_input_limits_d Z α Q G)
    (sub : Ssub_d I c d N R D S) (hm : M.mem m N) (cut : ∀ x, M.mem x D ↔ Rd_entry_d x m R)
    (kD : M.mem κ.val D) (jD : M.mem J.val D) (pN : M.mem P N)
    (kpD : (smdl_structure_l I (R := S) sub.target.2.1).Models KP)
    (thD : Sc_theory_d I ω D S) (uD : Sc_uniform_d I ω D S κ.val) (uN : Sc_uniform_d I ω N R κ.val)
    (bd : Il_budget_d κ ⟨m,hm⟩ ⟨P,pN⟩) (hΩ : M.IsHartogsNumber I Ω ω) (inside : M.MemberSubset Ω N) :
    ∃ Q' G' A' F, Il_lifted_d Z ω z κ.val J.val V c m D (fun j : Fin 8 => [α,T,Q,G,Q',G',A',F].get j) ∧
      ∀ i, (i = Ω ∨ M.mem i Ω) →
        (∀ b B W, Rd_entry_d i b Q' → ∀ dst : Smdl_d I b B W,
          WellFounded (smdl_structure_l I (R := W) dst.2.1).mem) ∧
        (∀ b B W, Rd_entry_d i b Q → ∀ dst : Smdl_d I b B W,
          WellFounded (smdl_structure_l I (R := W) dst.2.1).mem) := by
  obtain_dep ⟨kpN,_,_,_,thN,_⟩ := il_source_theory_l Z wf hw src trN theory
  obtain_dep ⟨H,Q',G',A',F,_,lift⟩ := il_history_lift_l CM hw small linear hz zd steps limits sub hm cut kD jD pN
    kpD kpN thD thN uD uN bd ideal
  let v : Fin 8 → M.Domain := fun j => [α,T,Q,G,Q',G',A',F].get j
  change Il_lifted_d Z ω z κ.val J.val V c m D v at lift
  obtain_dep ⟨V',largeSteps⟩ := il_lifted_filters_l CM lift steps.1
  have large := lift.1
  have pairs := lift.2.1
  have zc := lift.2.2.1.1
  have largeLimits := lift.2.2.2.2
  refine_pack ⟨Q',G',A',F,lift,fun i bound => ?_⟩
  have good b B W (ib : Rd_entry_d i b Q') (dst : Smdl_d I b B W) :
      WellFounded (smdl_structure_l I (R := W) dst.2.1).mem := by
    rcases bound with rfl | hi
    · exact il_history_omega1_wf_l CM wf hw src trN theory wω κ J oκ ideal points prec
        uN large linear hz zc largeSteps largeLimits hΩ inside ib dst
    · exact il_history_wf_l CM wf hw src trN theory wω κ J oκ ideal points prec
        uN large linear hz zc largeSteps largeLimits (inside i hi) ib dst
  refine ⟨good,fun b B W ib dst => ?_⟩
  have iα := (small.model_domain i).mpr ⟨b,ib⟩
  obtain_dep ⟨b',C,E,ib',largeDst⟩ := large.model_l Z iα
  obtain ⟨n,in₀⟩ := (pairs.marker_domain i).mp iα
  obtain ⟨f,if₀⟩ := (pairs.factor_domain i).mp iα
  obtain_dep ⟨_,fn,_,rel⟩ := pairs.row i n f b B W b' C E in₀ if₀ ib ib' dst largeDst
  classical
  let j (x : (smdl_structure_l I (R := W) dst.2.1).Domain) :=
    (fn.1.2.2 x.val x.property).choose
  have jf (x : (smdl_structure_l I (R := W) dst.2.1).Domain) :=
    (fn.1.2.2 x.val x.property).choose_spec
  let e (x : (smdl_structure_l I (R := W) dst.2.1).Domain) :
      (smdl_structure_l I (R := E) largeDst.2.1).Domain := ⟨j x,(jf x).1⟩
  exact Subrelation.wf (fun {x y} xy => (rel x.val y.val (j x) (j y) (jf x).2 (jf y).2).mp xy)
    (InvImage.wf e (good b' C E ib' largeDst))

end YesMetaZFC.SetTheory.Pmax

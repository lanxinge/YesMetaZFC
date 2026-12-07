import YesMetaZFC.SetTheory.Pmax.Closure.CriticalPairedSeed
import YesMetaZFC.SetTheory.Pmax.Condition.FamilyBudget

/-! # 带规范函数比较证书的实际严格加强 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Relative Descriptive LargeCardinal
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
/-- 见证集、比较俱乐部和两张像图都在指定的条件载体内。 -/
set_predicate Cl_paired_in_d / cl_paired_in_m (Y κ j A B) in M using K :=
  ⟪∃ γ ∈ Y, ∃ π ∈ Y, ∃ D ∈ Y, ∃ U ∈ Y, ∃ V ∈ Y, ∃ W ∈ Y,
    Cl_paired_cert0_d(κ,j,A,B,γ,π,D,U,V,W)⟫

theorem cl_paired_in_delta_l {n} (Y κ j A B : Term n) : (cl_paired_in_m Y κ j A B).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (cl_paired_cert0_delta_l ..))))))

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 以配对 NS 历史运行原条件工厂，同一末箭头见证严格加强与规范函数比较。 -/
theorem cl_pmax_paired_prepare_l {ω Ω Λ m B₀ K₀ A z p U V W : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem) (hΩ : M.IsHartogsNumber I Ω ω)
    (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ b, M.mem b Λ ∧ M.mem a b ∧ Woodin_d I b)
    (Λm : M.mem Λ m) (meas : Measurable_d I m)
    (b₀ : Baire_d I ω B₀) (k₀ : Tc_d B₀ K₀) (la : La_d K₀ A) (sub : M.MemberSubset A B₀)
    (zero : ∀ y, ¬ M.mem y z) (P : Co_pmax_condition_d Z ω Ω z p)
    (uP : M.mem U P.D) (vP : M.mem V P.D) (wP : M.mem W P.D)
    (uκ : M.MemberSubset U P.k.val) (vp : Id_pos_d P.k.val P.J.val V)
    (wp : Id_pos_d P.k.val P.J.val W) (dis : ∀ x, M.mem x V → ¬ M.mem x W) :
    ∃ (p₁ j : M.Domain) (Q : Co_pmax_condition_d Z ω Ω z p₁),
      Kh_counted_in_d Q.D ω p ∧ Co_strength_at_d Z P Q j ∧ Cl_paired_in_d Q.D Q.k.val j U V := by
  obtain_dep ⟨x,hx⟩ := P.parameter
  obtain_dep ⟨B,root⟩ := P.row_l Z wf hw
  have wD : M.mem ω P.D := Eq.mp (congrArg (fun u => M.mem u P.D) P.omega_eq) P.w.property
  have param : Co_parameter_witness_d root.kp ⟨ω,wD⟩ ⟨P.k.val,root.kappa_mem⟩ P.a x := by
    have eq : (⟨ω,wD⟩ : (smdl_structure_l I (R := P.R) root.model.1.2.1).Domain) = P.w :=
      Subtype.ext P.omega_eq.symm
    rw [eq]
    exact hx
  let cert {NS C : M.Domain} (s : Co_c1_seed_d CM ω Ω z P.c P.D P.k.val P.J.val P.a.val NS C) (e : M.Domain) :=
    ∃ v : Fin 6 → M.Domain, Rt_tuple_d v e ∧ Cl_paired_cert0_d Ω (s.v 23) U V (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
  obtain ⟨d⟩ := co_family_budget_l CM hw hΩ hΛ wΛ cof Λm meas (wf.apply m) b₀ k₀ la sub
  obtain_dep ⟨v,s,q,hz,hk,hJ,hc,ha,mark⟩ :=
    co_prepare_budget_l CM d (@cert) (fun Y κ j _ _ => Cl_paired_in_d Y κ j U V)
      hw wf hΩ zero root wD P.a.property x.property param P.code
      (fun ns pow powC => by
        obtain_dep ⟨s,e,v,eC,code,h⟩ := cl_paired_seed_l CM wf hw hΩ zero meas ns root P.count P.iterable
          P.a.property uP uκ vP wP vp wp dis d.regular d.first_lt d.layer pow powC
        exact_pack ⟨s,e,eC,v,code,h⟩)
      (fun trD trC src dst map _ mark ee kΩ jr _ fix keep _ _ => by
        obtain_dep ⟨v,code,h⟩ := mark
        obtain_dep ⟨w,pull,img,checks⟩ := cl_paired_cert_pull_l CM hw trD trC src dst map ee kΩ jr (fix _ uP) (fix _ vP) code h
        have inside i := keep _ (map.1.1.input_mem_of_pairMember (img i))
        exact_pack ⟨w 0,inside 0,w 1,inside 1,w 2,inside 2,w 3,inside 3,w 4,inside 4,w 5,inside 5,checks⟩)
  obtain ⟨p₁,code⟩ := q.code
  obtain ⟨count,at₀⟩ := q.lt_at_l CM P code hz hc hk hJ ha
  exact_pack ⟨p₁,v 23,q.condition_l CM code,count,at₀,mark⟩

end YesMetaZFC.SetTheory.Pmax

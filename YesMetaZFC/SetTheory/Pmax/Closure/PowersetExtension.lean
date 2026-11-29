import YesMetaZFC.SetTheory.Pmax.Closure.PowersetGround
import YesMetaZFC.SetTheory.Pmax.Closure.GenericFilterDefinable
import YesMetaZFC.SetTheory.Pmax.Closure.CriticalPairedAxiom
import YesMetaZFC.Model.Forcing.Names.ActualValuation

/-! # 实际 Pmax 名字商等于 L(P(ω₁)) -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Descriptive Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)
local notation "LR" => InnerModel.Relative.lr_model_l Z
local notation "W" => InnerModel.Relative.lr_model_zf_l Z

/-- (E8) 在实际商中恢复滤子，逐个对地面名字支撑作良基求值。 -/
theorem co_pmax_powerset_lr_l {ω Ω Λ m B₀ K₀ z : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I c)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀) :
    ∃ w k z₀ B R : (LR).Domain, w.val = ω ∧ k.val = Ω ∧ z₀.val = z ∧ Co_pmax_poset_d W w k z₀ B R ∧
      ∀ G, Generic_d LR B R B G →
        let E := extension_l LR W B R B G
        ∃ ZE : E.Models ZF, ∃ j : (LR).Domain → E.Domain, ∃ P S μ f X,
          Function.Injective j ∧ (∀ a y, E.mem y (j a) ↔ ∃ b, (LR).mem b a ∧ j b = y) ∧
          (∀ a, Gval_d LR B R B G a (j a)) ∧ E.IsOmega (j w) ∧
          E.IsHartogsNumber (kp_pair_l (ZF.modelsKP ZE)) (j k) (j w) ∧
          (∃ r : (LR).Domain, r.val = B₀ ∧ Baire_d (kp_pair_l (ZF.modelsKP ZE)) (j w) (j r)) ∧
          E.IsPowerSetOf P (j k) ∧ Tc_d P S ∧ E.IsOrdinal μ ∧
          E.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP ZE)) f P μ ∧
          (∀ x, E.mem x X ↔ ∃ p, G p ∧ j p = x) ∧ (∀ x, La_d S x) := by
  obtain ⟨w,k,z₀,B,R,ew,ek,ez,ord,canonical⟩ :=
    co_pmax_canonical_lr_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc
  obtain ⟨w',k',z',B',R',ew',ek',ez',ord',_,hcExt⟩ :=
    co_pmax_extension_lr_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc
  have eqw : w' = w := Subtype.ext (ew'.trans ew.symm)
  have eqk : k' = k := Subtype.ext (ek'.trans ek.symm)
  have eqz : z' = z₀ := Subtype.ext (ez'.trans ez.symm)
  subst w' k' z'
  obtain ⟨eB,eR⟩ := co_generic_poset_eq_l W ord ord'
  subst B' R'
  refine ⟨w,k,z₀,B,R,ew,ek,ez,ord,fun G gen => ?_⟩
  dsimp only
  let E := extension_l LR W B R B G
  obtain ⟨ZE,j,A,NS,ji,jf,gv,aΩ,ns,_,P,μ,f,H,_,pow,hμ,finj,layer,_,cert⟩ := canonical G gen
  obtain ⟨_,j',_,_,_,⟨b,gb,check⟩,_,_,ωE,hκE,_,_,hc⟩ := hcExt G gen
  have eqj : j' = j := funext fun a => (gv a).unique_l ord.order W gen
    ((gval_check_map_l ord.order W gen gb j' check a (j' a)).mpr rfl) |>.symm
  subst j'
  obtain ⟨S,seed⟩ := ZF.tc_exists_l (kp_pair_l (ZF.modelsKP ZE)) ZE P
  obtain ⟨hL,_⟩ := cl_lpowerset_archive_l ZE ωE hκE hμ pow seed layer ns
  obtain ⟨reals,ground⟩ := cl_lpowerset_ground_l Z ZE ji jf ew baire tc ωE hκE hμ
    (fun x hx => ((hc x).mp hx).imp fun _ h => h.1) seed layer hL
  have oz : E.IsOrdinal (j z₀) := Structure.IsOrdinal.of_no_members fun y hy => by
    obtain ⟨a,ha,rfl⟩ := (jf z₀ y).mp hy
    exact zero a.val (ez ▸ ha)
  obtain ⟨X,xL,read⟩ := cl_lpowerset_filter_l ZE ωE hκE hμ oz pow seed layer ns (ground B) aΩ
  have imageG x : E.mem x X ↔ ∃ p, G p ∧ j p = x := by
    constructor
    · intro h
      obtain ⟨xB,hx⟩ := (read x).mp h
      obtain ⟨p,pB,rfl⟩ := (jf B x).mp xB
      exact ⟨p,(cert p pB).mpr hx,rfl⟩
    · rintro ⟨p,gp,rfl⟩
      have pB := (gen.proper p gp).1
      exact (read (j p)).mpr ⟨(image_member_l j ji jf).mpr pB,(cert p pB).mp gp⟩
  have hits p : G p ↔ E.mem (j p) X :=
    ⟨fun hp => (imageG _).mpr ⟨p,hp,rfl⟩,fun hp => by
      obtain ⟨q,gq,eq⟩ := (imageG _).mp hp
      exact ji eq ▸ gq⟩
  have sub : E.MemberSubset X (j B) := fun p hp => ((read p).mp hp).1
  let e : (LR).Domain → M.Domain := Subtype.val
  have wfN : WellFounded (LR).mem := Subrelation.wf (fun h => h) (InvImage.wf e wf)
  refine ⟨ZE,j,P,S,μ,f,X,ji,jf,gv,ωE,hκE,reals,pow,seed,hμ.1,finj,imageG,fun x => ?_⟩
  obtain ⟨τ,⟨D,τD,supp⟩,tx⟩ := value_name_l x
  let U := la_model_l S (ZF.models_kpi_l ZE)
  let ZU := la_model_zf_l S ZE seed.1
  let i : U.Domain → E.Domain := Subtype.val
  have ii : Function.Injective i := fun _ _ eq => Subtype.ext eq
  have ifull := cl_la_member_full_l ZE seed.1
  obtain ⟨R₀,V,F,edges,ev⟩ := nv_eval_exists_l ZU ⟨X,xL⟩ ⟨j D,ground D⟩
  obtain ⟨eEdges,eEv⟩ := nv_eval_image_l ZU ZE i ii ifull edges ev
  have fullId (a y : E.Domain) : E.mem y a ↔ ∃ b, E.mem b a ∧ id b = y :=
    ⟨fun h => ⟨y,h,rfl⟩,fun ⟨b,h,eq⟩ => eq ▸ h⟩
  have value := nv_eval_generic_l W ZE ord.order gen j ji jf id fullId supp τD hits sub eEdges eEv (wfN.apply τ) tx
  exact la_transitive_l S (ZF.models_kpi_l ZE) seed.1 V.property (eEv.function.bound_l value).2

end YesMetaZFC.SetTheory.Pmax

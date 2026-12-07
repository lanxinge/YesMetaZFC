import YesMetaZFC.SetTheory.Pmax.Closure.GenericHistoryRecovery
import YesMetaZFC.SetTheory.Pmax.Closure.PowersetInner
import YesMetaZFC.SetTheory.Pmax.Parameter.HCLR
import YesMetaZFC.SetTheory.Pmax.Closure.CriticalPairedAxiom
import YesMetaZFC.Model.Forcing.Names.ActualValuation

section _merged_0_GenericFilterDefinable
/-! # 泛型滤子的有界档案定义在相对构造模型中绝对 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Ideal
universe u
variable {M : Structure.{u}}

private noncomputable def cl_recovery_slot_m {d} (i : Fin 18) : Term (d+18) :=
  .bound ⟨i.val,by omega⟩

private noncomputable def cl_recovery_m {d} (H ω z Ω A NS p : Term d) : Formula 1 d :=
  let v : Fin 18 → Term (d+1+18) := cl_recovery_slot_m
  let lift := fun (t : Term d) => rt_lift_m 18 t.weaken
  .existsMem H <| rt_bexists_m 18 H.weaken <|
    .conj (rt_tuple0_m v (rt_lift_m 18 .newest))
      (cl_record0_m (lift ω) (lift z) (lift Ω) (lift A) (lift p) (Fin.lastCases (lift NS) v))

private theorem cl_recovery_delta_l {d} (H ω z Ω A NS p : Term d) : (cl_recovery_m H ω z Ω A NS p).IsDelta0 :=
  .existsMem _ (rt_bexists_delta_l _ (.conj (rt_tuple0_delta_l ..) (cl_record0_delta_l ..)))

private theorem cl_recovery_sat_l (Z : M.Models ZF) {d} (ρ : Env M d)
    (H ω z Ω A NS p : Term d) (tr : M.TransitiveSet (H.eval ρ)) {μ : M.Domain}
    (layer : H_d (kp_pair_l (ZF.modelsKP Z)) μ (H.eval ρ)) :
    Formula.satisfies ρ (cl_recovery_m H ω z Ω A NS p) ↔
      Cl_end_certificate_d Z (ω.eval ρ) (Ω.eval ρ) (z.eval ρ) (p.eval ρ) μ (A.eval ρ) (NS.eval ρ) := by
  simp only [cl_recovery_m,Formula.satisfies_existsMem_iff,rt_bexists_sat_l]
  have read r (v : Fin 18 → M.Domain) :
      Formula.satisfies (rt_push_d (ρ.push r) 18 v)
        (.conj (rt_tuple0_m cl_recovery_slot_m (rt_lift_m 18 .newest))
          (cl_record0_m (rt_lift_m 18 ω.weaken) (rt_lift_m 18 z.weaken) (rt_lift_m 18 Ω.weaken)
            (rt_lift_m 18 A.weaken) (rt_lift_m 18 p.weaken) (Fin.lastCases (rt_lift_m 18 NS.weaken) cl_recovery_slot_m))) ↔
        Rt_tuple_d v r ∧ Cl_record0_d (ω.eval ρ) (z.eval ρ) (Ω.eval ρ) (A.eval ρ) (p.eval ρ) (Fin.lastCases (NS.eval ρ) v) := by
    have val (i : Fin 18) : (cl_recovery_slot_m i).eval (rt_push_d (ρ.push r) 18 v) = v i := rt_push_new_l (ρ.push r) v i
    let t : Fin 19 → Term (d+1+18) := Fin.lastCases (rt_lift_m 18 NS.weaken) cl_recovery_slot_m
    have eq : (fun i : Fin 19 => (t i).eval (rt_push_d (ρ.push r) 18 v)) =
        Fin.lastCases (NS.eval ρ) v := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [t,Fin.lastCases_last,rt_lift_eval_l,Definitional.Term.eval_weaken]
      · simpa only [t,Fin.lastCases_castSucc] using val i
    simp only [Formula.satisfies_conj_iff,rt_tuple0_sat_l Z.1,cl_record0_sat_l (ZF.modelsKP Z),
      rt_lift_eval_l,Definitional.Term.eval_newest,Definitional.Term.eval_weaken,funext val]
    change (Rt_tuple_d v r ∧ Cl_record0_d (ω.eval ρ) (z.eval ρ) (Ω.eval ρ) (A.eval ρ) (p.eval ρ)
      (fun i => (t i).eval (rt_push_d (ρ.push r) 18 v))) ↔ _
    rw [eq]
  constructor
  · rintro ⟨r,rH,v,_,h⟩
    obtain_dep ⟨tag,record⟩ := (read r v).mp h
    exact ⟨r,(layer r).mp rH,v,tag,record⟩
  · rintro ⟨r,rμ,v,tag,record⟩
    have rH := (layer r).mpr rμ
    refine ⟨r,rH,v,?_,(read r v).mpr ⟨tag,record⟩⟩
    intro i
    simpa only [Definitional.Term.eval_weaken] using Rt_tuple_d.members_l tag tr rH i

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 在 L(P(Ω)) 内用有界档案作一次分离，取得同一个实际集合。 -/
theorem cl_lpowerset_filter_l {ω Ω z μ P S H NS B A : M.Domain}
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (hμ : M.IsHartogsNumber I μ Ω) (oz : M.IsOrdinal z)
    (pow : M.IsPowerSetOf P Ω) (seed : Tc_d P S) (layer : H_d I μ H) (ns : Ns_ideal_d Ω NS)
    (bL : La_d S B) (aΩ : M.MemberSubset A Ω) :
    ∃ G, La_d S G ∧ ∀ p, M.mem p G ↔ M.mem p B ∧ Cl_end_certificate_d Z ω Ω z p μ A NS := by
  obtain_dep ⟨hL,nL⟩ := cl_lpowerset_archive_l Z hw hΩ hμ pow seed layer ns
  let K₀ := ZF.models_kpi_l Z
  let N := la_model_l S K₀
  let W := la_model_zf_l S Z seed.1
  let k := ZF.modelsKP W
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full a x : M.mem x (e a) ↔ ∃ b, N.mem b a ∧ e b = x := by
    exact ⟨fun hx => ⟨⟨x,la_transitive_l S K₀ seed.1 a.property hx⟩,hx,rfl⟩,
      fun ⟨b,hb,eq⟩ => eq ▸ hb⟩
  have aL := la_transitive_l S K₀ seed.1 (la_seed_l S K₀) (seed.1 P seed.2.1 A ((pow A).mpr aΩ))
  let b : N.Domain := ⟨B,bL⟩
  let ρ : Env N 6 := ⟨fun i => [⟨H,hL⟩,⟨ω,la_ordinal_l S K₀ seed.1 (hw.isOrdinal K)⟩,
    ⟨z,la_ordinal_l S K₀ seed.1 oz⟩,⟨Ω,la_ordinal_l S K₀ seed.1 hΩ.1⟩,⟨A,aL⟩,⟨NS,nL⟩].get i,fun _ => b⟩
  let p : Formula 1 7 := cl_recovery_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest
  have closed : p.FreeClosed := by
    refine ⟨⟨rfl,rfl⟩,rt_bexists_closed_l _ _ rfl ?_⟩
    refine ⟨rt_tuple0_closed_l _ _ (fun _ => rfl) rfl,
      cl_record0_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl ?_⟩
    refine Fin.lastCases rfl (fun i => ?_)
    simp only [Fin.lastCases_castSucc]
    rfl
  have h₀ : p.IsDelta0 := cl_recovery_delta_l ..
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ[closed] p
    delta0 := deltaₛ h₀ }
  obtain_dep ⟨G,read⟩ := KP.separation_exists_d k φ ρ b
  have cut r : φ.toUnarySchema.denote ρ r ↔ Cl_end_certificate_d Z ω Ω z (e r) μ A NS := by
    apply (UnarySchema.read_open p closed ρ r).trans
    apply (delta0_image_l e ei full h₀ (ρ.push r)).trans
    exact cl_recovery_sat_l Z (image_env_l e (ρ.push r)) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      .newest (ZF.h_transitive_l I Z layer) layer
  refine ⟨e G,G.property,fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨r,rg,rfl⟩ := (full G x).mp hx
    obtain_dep ⟨rb,cert⟩ := (read r).mp rg
    exact ⟨(full b _).mpr ⟨r,rb,rfl⟩,(cut r).mp cert⟩
  · rintro ⟨xb,cert⟩
    obtain ⟨r,rb,rfl⟩ := (full b x).mp xb
    exact (full G _).mpr ⟨r,(read r).mpr ⟨rb,(cut r).mpr cert⟩,rfl⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_GenericFilterDefinable

section _merged_1_PowersetGround
/-! # Pmax 泛型扩张中的地面 L(ℝ) 属于幂集生成的相对内模型 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "LR" => InnerModel.Relative.lr_model_l Z
local_alias "W" => InnerModel.Relative.lr_model_zf_l Z
local_alias "k" => ZF.modelsKP W
local_alias "K" => ZF.modelsKP ZE
local_alias "I" => kp_pair_l K

/-- 由 HC 保持识别地面实数种子的规范像。 -/
private theorem cl_lpowerset_ground_seed_l {ω B₀ U : M.Domain} {w Ω : (LR).Domain} {j : (LR).Domain → E.Domain}
    {μ P S H : E.Domain}
    (ji : Function.Injective j) (jf : ∀ a y, E.mem y (j a) ↔ ∃ b, (LR).mem b a ∧ j b = y)
    (ew : w.val = ω) (baire : Baire_d (kp_pair_l (ZF.modelsKP Z)) ω B₀) (tc : Tc_d B₀ U)
    (hw : E.IsOmega (j w)) (hΩ : E.IsHartogsNumber I (j Ω) (j w)) (hμ : E.IsHartogsNumber I μ (j Ω))
    (old : ∀ x, Hmem_d I (j Ω) x → ∃ a, j a = x)
    (seed : Tc_d P S) (layer : H_d I μ H) (hL : La_d S H) :
    ∃ b t : (LR).Domain, b.val = B₀ ∧ Baire_d I (j w) (j b) ∧ t.val = U ∧ La_d S (j t) := by
  let e : (LR).Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := lr_inclusion_full_l Z
  have K₀ := ZF.models_kpi_l Z
  have hseed : Lr_seed_d Z ω B₀ U := ⟨baire,tc⟩
  have seedU := la_seed_l U K₀
  let t : (LR).Domain := ⟨U,(lr_iff_l Z hseed U).mpr seedU⟩
  let b : (LR).Domain := ⟨B₀,(lr_iff_l Z hseed B₀).mpr (la_transitive_l U K₀ tc.1 seedU tc.2.1)⟩
  have real (a : (LR).Domain) : Fn0_d w w a ↔ Fn0_d ω ω (e a) := by
    let ρ : Env LR 2 := ⟨Fin.cases w (fun _ => a),fun _ => a⟩
    have transport : Fn0_d w w a ↔ Fn0_d (e w) (e w) (e a) :=
      (fn0_sat_l W.1 ρ (.bound 0) (.bound 0) (.bound 1)).symm.trans
        ((delta0_image_l e ei full (fn0_delta_l ..) ρ).trans (fn0_sat_l Z.1 (image_env_l e ρ) ..))
    rw [show e w = ω from ew] at transport
    exact transport
  have real' (a : (LR).Domain) : Fn0_d w w a ↔ Fn0_d (j w) (j w) (j a) := by
    let ρ : Env LR 2 := ⟨Fin.cases w (fun _ => a),fun _ => a⟩
    exact (fn0_sat_l W.1 ρ (.bound 0) (.bound 0) (.bound 1)).symm.trans
      ((delta0_image_l j ji jf (fn0_delta_l ..) ρ).trans (fn0_sat_l ZE.1 (image_env_l j ρ) ..))
  obtain_dep ⟨C,hc⟩ := ZF.h_exists_l I ZE (hΩ.isCardinal ZE I)
  obtain_dep ⟨i,idw⟩ := ZF.exists_identityBijection ZE I (j w)
  have wΩ := (hΩ.2 (j w) (hw.isOrdinal K)).mpr ⟨i,idw.1⟩
  have lim := co_hartogs_omega_limit_l K hw hΩ
  have wC := ZF.h_ordinal_l I ZE lim hc wΩ
  obtain_dep ⟨D,prod⟩ := ZF.exists_cartesianProduct ZE I (j w) (j w)
  have dC := ZF.h_product_limit_l ZE hw lim wΩ hc wC wC prod
  have eB : Baire_d I (j w) (j b) := ⟨hw,fun x => by
    constructor
    · intro hx
      obtain ⟨a,ab,rfl⟩ := (jf b x).mp hx
      have aB : M.mem (e a) B₀ := (full b (e a)).mpr ⟨a,ab,rfl⟩
      exact fn0_function_l K ((real' a).mp ((real a).mpr (fn0_of_function_l (ZF.modelsKP Z) ((baire.2 _).mp aB))))
    · intro hx
      have hf := fn0_of_function_l K hx
      obtain ⟨a,rfl⟩ := old x ((hc x).mp (ZF.h_subsets_l I ZE lim hc dC x (fun p hp => (prod p).mpr (hf.1 p hp))))
      have aB := (baire.2 (e a)).mpr (fn0_function_l (ZF.modelsKP Z) ((real a).mp ((real' a).mpr hf)))
      exact (jf b (j a)).mpr ⟨a,aB,rfl⟩⟩
  obtain ⟨f,idω⟩ := ZF.exists_identityBijection Z (kp_pair_l (ZF.modelsKP Z)) ω
  have shape := (rf_seed0_iff_l (ZF.modelsKP Z) (baire.1.transitive (ZF.modelsKP Z))
    (fun x hx => fn0_of_function_l (ZF.modelsKP Z) ((baire.2 x).mp hx)) ⟨f,(baire.2 f).mpr idω.1.1⟩).mpr tc
  let ρ : Env LR 3 := ⟨Fin.cases w (Fin.cases b (fun _ => t)),fun _ => w⟩
  have shapeV : Rf_seed0_d (e w) (e b) (e t) := (show e w = ω from ew).symm ▸ shape
  have inside := (delta0_image_l e ei full (rf_seed0_delta_l ..) ρ).mpr
    ((rf_seed0_sat_l Z.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)).mpr shapeV)
  have shapeE := (rf_seed0_sat_l ZE.1 (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2)).mp
    ((delta0_image_l j ji jf (rf_seed0_delta_l ..) ρ).mp inside)
  have tcE := (rf_seed0_iff_l K (hw.transitive K) (fun x hx => fn0_of_function_l K ((eB.2 x).mp hx))
    ⟨i,(eB.2 i).mpr idw.1.1⟩).mp shapeE
  exact_pack ⟨b,t,rfl,eB,rfl,cl_lpowerset_real_seed_l ZE hw hΩ hμ seed layer hL eB tcE⟩

/-- 逐层运输以地面实数种子生成的相对构造。 -/
theorem cl_lpowerset_ground_l {ω B₀ U : M.Domain} {w Ω : (LR).Domain} {j : (LR).Domain → E.Domain}
    {μ P S H : E.Domain}
    (ji : Function.Injective j) (jf : ∀ a y, E.mem y (j a) ↔ ∃ b, (LR).mem b a ∧ j b = y)
    (ew : w.val = ω) (baire : Baire_d (kp_pair_l (ZF.modelsKP Z)) ω B₀) (tc : Tc_d B₀ U)
    (hw : E.IsOmega (j w)) (hΩ : E.IsHartogsNumber I (j Ω) (j w)) (hμ : E.IsHartogsNumber I μ (j Ω))
    (old : ∀ x, Hmem_d I (j Ω) x → ∃ a, j a = x)
    (seed : Tc_d P S) (layer : H_d I μ H) (hL : La_d S H) :
    (∃ b : (LR).Domain, b.val = B₀ ∧ Baire_d I (j w) (j b)) ∧ (∀ a : (LR).Domain, La_d S (j a)) := by
  obtain_dep ⟨b,t,eb,reals,et,tE⟩ := cl_lpowerset_ground_seed_l Z ZE ji jf ew baire tc hw hΩ hμ old seed layer hL
  refine ⟨⟨b,eb,reals⟩,?_⟩
  let e : (LR).Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := lr_inclusion_full_l Z
  have K₀ := ZF.models_kpi_l Z
  have hseed : Lr_seed_d Z ω B₀ U := ⟨baire,tc⟩
  intro a
  obtain_dep ⟨α,Y,lev,ay⟩ := (lr_iff_l Z hseed a.val).mp a.property
  let α₀ : (LR).Domain := ⟨α,lr_ordinal_l Z lev.1⟩
  obtain ⟨Y₀,ly⟩ := ja_value_exists_l (M := LR) t (ZF.models_kpi_l W) α₀
  have val := ja_value_image_l (M := LR) (N := M) Subtype.val ei full (S := t) (α := α₀) (Y := Y₀) ly
  rw [et] at val
  have eq : Y₀.val = Y := ja_value_unique_l (M := M) U K₀ (a := α) (X := Y₀.val) (Y := Y) val lev.2
  have ay₀ : (LR).mem a Y₀ := by
    change M.mem a.val Y₀.val
    rw [eq]
    exact ay
  let σ : Env LR 1 := ⟨fun _ => α₀,fun _ => α₀⟩
  have ord' := (KP.ord0_sat_l k σ .newest).mp ((delta0_image_l e ei full (KP.ord0_delta_l _) σ).mpr
    ((KP.ord0_sat_l (ZF.modelsKP Z) (image_env_l e σ) .newest).mpr lev.1))
  have ordE := (KP.ord0_sat_l K (image_env_l j σ) .newest).mp
    ((delta0_image_l j ji jf (KP.ord0_delta_l _) σ).mp ((KP.ord0_sat_l k σ .newest).mpr ord'))
  have valE := ja_value_image_l (M := LR) (N := E) j ji jf (S := t) (α := α₀) (Y := Y₀) ly
  have aL : La_d (j t) (j a) := ⟨j α₀,j Y₀,⟨ordE,valE⟩,(image_member_l j ji jf).mpr ay₀⟩
  exact cl_la_nested_l ZE seed.1 tE aL

end YesMetaZFC.SetTheory.Pmax
end _merged_1_PowersetGround

section _merged_2_PowersetExtension
/-! # 实际 Pmax 名字商等于 L(P(ω₁)) -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Descriptive Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "LR" => InnerModel.Relative.lr_model_l Z
local_alias "W" => InnerModel.Relative.lr_model_zf_l Z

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
  obtain_dep ⟨w,k,z₀,B,R,ew,ek,ez,ord,canonical⟩ :=
    co_pmax_canonical_lr_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc
  obtain_dep ⟨w',k',z',B',R',ew',ek',ez',ord',_,hcExt⟩ :=
    co_pmax_extension_lr_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc
  have eqw : w' = w := Subtype.ext (ew'.trans ew.symm)
  have eqk : k' = k := Subtype.ext (ek'.trans ek.symm)
  have eqz : z' = z₀ := Subtype.ext (ez'.trans ez.symm)
  subst w' k' z'
  obtain_dep ⟨eB,eR⟩ := co_generic_poset_eq_l W ord ord'
  subst B' R'
  refine_pack ⟨w,k,z₀,B,R,ew,ek,ez,ord,fun G gen => ?_⟩
  dsimp only
  let E := extension_l LR W B R B G
  obtain_dep ⟨ZE,j,A,NS,ji,jf,gv,aΩ,ns,_,P,μ,f,H,_,pow,hμ,finj,layer,_,cert⟩ := canonical G gen
  obtain_dep ⟨_,j',_,_,_,⟨b,gb,check⟩,_,_,ωE,hκE,_,_,hc⟩ := hcExt G gen
  have eqj : j' = j := funext fun a => (gv a).unique_l ord.order W gen
    ((gval_check_map_l ord.order W gen gb j' check a (j' a)).mpr rfl) |>.symm
  subst j'
  obtain_dep ⟨S,seed⟩ := ZF.tc_exists_l (kp_pair_l (ZF.modelsKP ZE)) ZE P
  obtain_dep ⟨hL,_⟩ := cl_lpowerset_archive_l ZE ωE hκE hμ pow seed layer ns
  obtain_dep ⟨reals,ground⟩ := cl_lpowerset_ground_l Z ZE ji jf ew baire tc ωE hκE hμ
    (fun x hx => ((hc x).mp hx).imp fun _ h => h.1) seed layer hL
  have oz : E.IsOrdinal (j z₀) := Structure.IsOrdinal.of_no_members fun y hy => by
    obtain ⟨a,ha,rfl⟩ := (jf z₀ y).mp hy
    exact zero a.val (ez ▸ ha)
  obtain_dep ⟨X,xL,read⟩ := cl_lpowerset_filter_l ZE ωE hκE hμ oz pow seed layer ns (ground B) aΩ
  have imageG x : E.mem x X ↔ ∃ p, G p ∧ j p = x := by
    constructor
    · intro h
      obtain_dep ⟨xB,hx⟩ := (read x).mp h
      obtain ⟨p,pB,rfl⟩ := (jf B x).mp xB
      exact ⟨p,(cert p pB).mpr hx,rfl⟩
    · rintro ⟨p,gp,rfl⟩
      have pB := (gen.proper p gp).1
      exact (read (j p)).mpr ⟨(image_member_l j ji jf).mpr pB,(cert p pB).mp gp⟩
  have hits p : G p ↔ E.mem (j p) X :=
    ⟨fun hp => (imageG _).mpr ⟨p,hp,rfl⟩,fun hp => by
      obtain_dep ⟨q,gq,eq⟩ := (imageG _).mp hp
      exact ji eq ▸ gq⟩
  have sub : E.MemberSubset X (j B) := fun p hp => ((read p).mp hp).1
  let e : (LR).Domain → M.Domain := Subtype.val
  have wfN : WellFounded (LR).mem := Subrelation.wf (fun h => h) (InvImage.wf e wf)
  refine_pack ⟨ZE,j,P,S,μ,f,X,ji,jf,gv,ωE,hκE,reals,pow,seed,hμ.1,finj,imageG,fun x => ?_⟩
  obtain_dep ⟨τ,⟨D,τD,supp⟩,tx⟩ := value_name_l x
  let U := la_model_l S (ZF.models_kpi_l ZE)
  let ZU := la_model_zf_l S ZE seed.1
  let i : U.Domain → E.Domain := Subtype.val
  have ii : Function.Injective i := fun _ _ eq => Subtype.ext eq
  have ifull := cl_la_member_full_l ZE seed.1
  obtain_dep ⟨R₀,V,F,edges,ev⟩ := nv_eval_exists_l ZU ⟨X,xL⟩ ⟨j D,ground D⟩
  obtain_dep ⟨eEdges,eEv⟩ := nv_eval_image_l ZU ZE i ii ifull edges ev
  have fullId (a y : E.Domain) : E.mem y a ↔ ∃ b, E.mem b a ∧ id b = y :=
    ⟨fun h => ⟨y,h,rfl⟩,fun ⟨b,h,eq⟩ => eq ▸ h⟩
  have value := nv_eval_generic_l W ZE ord.order gen j ji jf id fullId supp τD hits sub eEdges eEv (wfN.apply τ) tx
  exact la_transitive_l S (ZF.models_kpi_l ZE) seed.1 V.property (eEv.function.bound_l value).2

end YesMetaZFC.SetTheory.Pmax
end _merged_2_PowersetExtension

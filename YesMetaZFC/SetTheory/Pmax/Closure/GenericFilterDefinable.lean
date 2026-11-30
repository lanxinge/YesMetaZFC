import YesMetaZFC.SetTheory.Pmax.Closure.GenericHistoryRecovery
import YesMetaZFC.SetTheory.Pmax.Closure.PowersetInner

/-! # 泛型滤子的有界档案定义在相对构造模型中绝对 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Ideal
universe u
variable {M : Structure.{u}}

private def cl_recovery_slot_m {d} (i : Fin 18) : Term (d+18) :=
  .bound ⟨i.val,by omega⟩

private def cl_recovery_m {d} (H ω z Ω A NS p : Term d) : Formula 1 d :=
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
    obtain ⟨tag,record⟩ := (read r v).mp h
    exact ⟨r,(layer r).mp rH,v,tag,record⟩
  · rintro ⟨r,rμ,v,tag,record⟩
    have rH := (layer r).mpr rμ
    refine ⟨r,rH,v,?_,(read r v).mpr ⟨tag,record⟩⟩
    intro i
    simpa only [Definitional.Term.eval_weaken] using Rt_tuple_d.members_l tag tr rH i

variable (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 在 L(P(Ω)) 内用有界档案作一次分离，取得同一个实际集合。 -/
theorem cl_lpowerset_filter_l {ω Ω z μ P S H NS B A : M.Domain}
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (hμ : M.IsHartogsNumber I μ Ω) (oz : M.IsOrdinal z)
    (pow : M.IsPowerSetOf P Ω) (seed : Tc_d P S) (layer : H_d I μ H) (ns : Ns_ideal_d Ω NS)
    (bL : La_d S B) (aΩ : M.MemberSubset A Ω) :
    ∃ G, La_d S G ∧ ∀ p, M.mem p G ↔ M.mem p B ∧ Cl_end_certificate_d Z ω Ω z p μ A NS := by
  obtain ⟨hL,nL⟩ := cl_lpowerset_archive_l Z hw hΩ hμ pow seed layer ns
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
    delta0 := by
      rw [Definitional.ClosedFormula.erase_of_open]
      exact h₀ }
  obtain ⟨G,read⟩ := KP.separation_exists_d k φ ρ b
  have cut r : φ.toUnarySchema.denote ρ r ↔ Cl_end_certificate_d Z ω Ω z (e r) μ A NS := by
    apply (UnarySchema.read_open p closed ρ r).trans
    apply (delta0_image_l e ei full h₀ (ρ.push r)).trans
    exact cl_recovery_sat_l Z (image_env_l e (ρ.push r)) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      .newest (ZF.h_transitive_l I Z layer) layer
  refine ⟨e G,G.property,fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨r,rg,rfl⟩ := (full G x).mp hx
    obtain ⟨rb,cert⟩ := (read r).mp rg
    exact ⟨(full b _).mpr ⟨r,rb,rfl⟩,(cut r).mp cert⟩
  · rintro ⟨xb,cert⟩
    obtain ⟨r,rb,rfl⟩ := (full b x).mp xb
    exact (full G _).mpr ⟨r,(read r).mpr ⟨rb,(cut r).mpr cert⟩,rfl⟩

end YesMetaZFC.SetTheory.Pmax

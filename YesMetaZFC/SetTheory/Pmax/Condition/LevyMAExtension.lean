import YesMetaZFC.SetTheory.Pmax.Condition.LevyMATail
import YesMetaZFC.Model.Forcing.TwoStep.FactorExtension
import YesMetaZFC.Model.Forcing.Ground.OrderCongruence
import YesMetaZFC.Model.Forcing.Truth.ClosedReading

/-! # 在原二步泛型扩张中验证 Martin 公理 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

section
variable (I₀ : kpair_convention_l.Interpretation M)

/-- 准备后的基数坐标、连续统与 Martin 公理在同一个扩张中陈述。 -/
set_predicate Co_levy_ma_result_d / co_levy_ma_result_m (ω κ η) in M using I₀, (Extensional M) :=
  ⟪Formula.satisfies_isOmega_iff(ω) ∧ Hartogs_d(κ,ω) ∧ Formula.satisfies_isCardinalSuccessor_iff(η,κ) ∧
    (∀ P, Formula.satisfies_isPowerSet_iff(P,ω) → Formula.satisfies_equinumerous_iff(P,η)) ∧ ma_sat_l(ω,η)⟫

/-- 反射时保留实际坍缩、检查名称和同一个 MA 尾项的原力迫证书。 -/
set_predicate Co_levy_ma_order_d / co_levy_ma_order_m (ω κ η Q S) in M using I₀, (Extensional M) :=
  ⟪∃ V B R b a T W w k t, co_levy_data_sat_l(rowₛ[ω,κ,η,V,B,R,b,w,k,a,t]) ∧
    two_step_sat_l(B,R,B,b,a,T,W,Q,S) ∧ name_sat_l(B,T) ∧
    force_closed_read_l[⟨co_ma_tail_s.code.erase,co_ma_tail_s.code.closed⟩] (rowₛ[T,w,k,a,t],B,R,B,b,t)⟫

end

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 任意实际二步滤子到达 §7.6 构造的尾项。
    在两次求值中均使用原地面的检查值，沿具体商同构把 MA 运回原二步扩张。 -/
theorem co_levy_ma_extension_l {ω κ η V B R b a T W C S w k t : M.Domain} (hw : M.IsOmega ω)
    (wη : M.mem ω η) (hκ : M.IsHartogsNumber I κ ω) (κη : M.mem κ η)
    (reg : M.IsRegularCardinal I η) (strong : M.IsStrongLimitCardinal I η)
    (rank : V_d I η V) (coll : Lcoll_d I ω κ η B R)
    (cw : Check_d M b ω w) (ck : Check_d M b κ k) (ca : Check_d M b η a) (ct : Check_d M b b t)
    (step : Two_step_d M B R B b a T W C S) (L : Cond_order_d M C S C) (nT : Name_d M B T)
    (force : Forces_d M B R B co_ma_tail_s.code.erase ((co_ma_tail_env_l w k a t).push T) b)
    {U : M.Domain → Prop} (g : Generic_d M C S C U) :
    let E := extension_l M Z C S C U
    let K := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (preserves_zfc_l L CM g)))
    ∃ ω' κ' η' : E.Domain, Gval_d M C S C U ω ω' ∧ Gval_d M C S C U κ κ' ∧ Gval_d M C S C U η η' ∧
      Co_levy_ma_result_d K ω' κ' η' := by
  let O := (lcoll_on_order_l Z coll).1
  obtain ⟨pre,_,_⟩ := co_ma_tail_structure_l Z.1 force
  obtain ⟨g₀,gb,Q,D,J,va,vt,edges,OJ,g₁,j,checks,full,inj,iso⟩ := two_step_factors_over_l O Z step L nT pre g
  let G := First_generic_d M B R U
  let E := extension_l M Z B R B G
  have qeq : Q = j η := qval_unique_l va (checks _ _ ca)
  subst Q
  obtain ⟨CE,wE,kE,_,aE,_,_⟩ := lcoll_cardinals_l CM hw wη hκ κη reg strong rank coll O
    (lcoll_on_closed_l CM hw coll).1 g₀ gb j inj full checks
  let zE := ZFC.models_zf_l CE
  let IE := kp_pair_l (ZF.modelsKP zE)
  let ρ := (co_ma_tail_env_l w k a t).push T
  let ξ := (co_ma_tail_env_l (M := E) (j ω) (j κ) (j η) (j b)).push D
  have vals : ∀ i, Qval_d M B R B G (ρ.bound i) (ξ.bound i) := Fin.cases vt
    (Fin.cases (checks _ _ cw) (Fin.cases (checks _ _ ck) (Fin.cases (checks _ _ ca) (fun _ => checks _ _ ct))))
  have spec := (forcing_closed_truth_l Z O g₀ co_ma_tail_s.code.erase co_ma_tail_s.code.closed ρ ξ vals).mp ⟨b,gb,force⟩
  simp only [co_ma_tail_s, schema_read] at spec
  obtain ⟨sat,_⟩ := (Formula.satisfies_conj_iff ..).mp spec
  have tail : Ma_prep_rel_d IE (j ω) (j κ) (j η) D := (ma_prep_rel_sat_l IE CE.1 ξ _ _ _ _).mp sat
  obtain ⟨_,_,_,top,work⟩ := ma_prep_rel_forcing_l CE wE kE aE tail
  let H := Second_generic_d M Z B R B G U (j η) D
  have eq p q (hp : E.mem p (j η)) (hq : E.mem q (j η)) : Entry_d E p q J ↔ Entry_d E p q D :=
    (edges p q).trans ⟨fun h => h.2.2,fun h => ⟨hp,hq,h⟩⟩
  have gD : Generic_d E (j η) D (j η) H := (generic_order_l eq H).mp g₁
  have compare := iso.trans_l ((extension_order_congr_l zE (G := H) eq).comp_l j)
  obtain ⟨f,mem,_,fo,over⟩ := compare.symm_l
  obtain ⟨e,_,_,ev,CD,wD,kD,aD,power,ma⟩ := work gD
  have ground x : Gval_d E (j η) D (j η) H (j x) (e (j x)) := by
    obtain ⟨d,hd⟩ := gD.inhabited
    obtain ⟨p,ep,pQ,dp⟩ := top d (gD.proper d hd).1
    have hp := gD.upward d p hd pQ dp
    obtain ⟨s,cs,_,_⟩ := zf_check_l E zE pQ (j x)
    exact ⟨p,s,hp,cs,ev _ _ ⟨p,ep,cs⟩⟩
  let ρ := ((⟨fun _ => e (j η),fun _ => e (j η)⟩ : Env _ 1).push (e (j κ))).push (e (j ω))
  let φ : Formula 1 3 := co_levy_ma_result_m (.bound 0) (.bound 1) (.bound 2)
  let C₁ := preserves_zfc_l L CM g
  have sat : Formula.satisfies ρ φ := (co_levy_ma_result_sat_l
    (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CD))) CD.1 ρ _ _ _).mpr ⟨wD,kD,aD,power,ma⟩
  have res := (co_levy_ma_result_sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C₁))) C₁.1
    (image_env_l f ρ) (.bound 0) (.bound 1) (.bound 2)).mp ((formula_image_l f fo mem φ ρ).mp sat)
  exact ⟨f (e (j ω)),f (e (j κ)),f (e (j η)),(over ω _).mp (ground ω),(over κ _).mp (ground κ),
    (over η _).mp (ground η),res⟩

/-- 紧凑的地面证书恢复相同的二步扩张及其三个检查坐标。 -/
theorem co_levy_ma_order_extension_l {ω κ η C S : M.Domain} (data : Co_levy_ma_order_d I ω κ η C S)
    (O : Cond_order_d M C S C) {U} (g : Generic_d M C S C U) :
    let E := extension_l M Z C S C U
    let J := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (preserves_zfc_l O CM g)))
    ∃ w k a : E.Domain, Gval_d M C S C U ω w ∧ Gval_d M C S C U κ k ∧ Gval_d M C S C U η a ∧
      Co_levy_ma_result_d J w k a := by
  obtain ⟨V,B,R,b,a,T,W,w,k,t,⟨hw,hκ,wη,κη,reg,strong,rank,coll,_,cw,ck,ca,ct⟩,step,nT,force⟩ := data
  have f : Forces_d M B R B co_ma_tail_s.code.erase ((co_ma_tail_env_l w k a t).push T) b :=
    (forces_env_l Z.1 _ co_ma_tail_s.code.closed _ _ (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))))) b).mp force
  exact co_levy_ma_extension_l CM hw wη hκ κη reg strong rank coll cw ck ca ct step O nT f g

end YesMetaZFC.SetTheory.Pmax

import YesMetaZFC.SetTheory.Pmax.Prep.LevyCardinals
import YesMetaZFC.SetTheory.Pmax.Prep.MAPrepRel
import YesMetaZFC.Model.Forcing.Reflection.Criterion
import YesMetaZFC.Model.Forcing.TwoStep.Top
import YesMetaZFC.Model.Forcing.TwoStep.FactorExtension
import YesMetaZFC.Model.Forcing.Ground.OrderCongruence
import YesMetaZFC.Model.Forcing.Truth.ClosedReading

section _merged_0_LevyMATail
/-! # 从原 Levy 地面选择具体 MA 尾项的名称 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

section
variable (I₀ : kpair_convention_l.Interpretation M)

set_predicate Co_levy_data_d / co_levy_data_m (v:11) in M using I₀, (Extensional M) :=
  ⟪Formula.satisfies_isOmega_iff(v[0]) ∧ Hartogs_d(v[1],v[0]) ∧ v[0] ∈ v[2] ∧ v[1] ∈ v[2] ∧
    Formula.satisfies_isRegularCardinal_iff(v[2]) ∧ Formula.satisfies_isStrongLimitCardinal_iff(v[2]) ∧
    V_d(v[2],v[3]) ∧ lcoll_on_sat_l(v[0],v[1],v[2],v[4],v[5]) ∧ (∀ y, ¬ y ∈ v[6]) ∧
    Check_d(v[6],v[0],v[7]) ∧ Check_d(v[6],v[1],v[8]) ∧ Check_d(v[6],v[2],v[9]) ∧ Check_d(v[6],v[6],v[10])⟫

end

private noncomputable def ma_tail_ord_slots_l : Fin 2 → Term 5 := Fin.cases (.bound 3) (fun _ => .bound 0)
private noncomputable def ma_tail_top_slots_l : Fin 3 → Term 5 :=
  Fin.cases (.bound 4) (Fin.cases (.bound 3) (fun _ => .bound 0))

/-- 最大值原理在同一个名称上装配 MA 呈示、预序、c.c.c. 与检查空集顶条件。 -/
noncomputable def co_ma_tail_s : UnarySchema 4 where
  code := closedₛ[by
    have ord : ∀ i, (ma_tail_ord_slots_l i).freeSupport = [] := Fin.cases rfl (fun _ => rfl)
    have top : ∀ i, (ma_tail_top_slots_l i).freeSupport = [] := Fin.cases rfl (Fin.cases rfl (fun _ => rfl))
    exact ⟨ma_prep_rel_closed_l _ _ _ _ rfl rfl rfl rfl,
      (Definitional.Formula.freeClosed_bind_iff_of_closed _ ord _).mpr (preord_m_freeClosed _ _ rfl rfl),
      (Definitional.Formula.freeClosed_bind_iff_of_closed _ ord _).mpr (ccc_exists_m_freeClosed _ _ rfl rfl),
      (Definitional.Formula.freeClosed_bind_iff_of_closed _ top _).mpr (top_m_freeClosed _ _ _ rfl rfl rfl)⟩] .conj (ma_prep_rel_m (.bound 1) (.bound 2) (.bound 3) .newest)
    (.conj ((preord_m .newest (.bound 1)).bind ma_tail_ord_slots_l)
      (.conj ((ccc_exists_m .newest (.bound 1)).bind ma_tail_ord_slots_l)
        ((top_m (.bound 1) (.bound 2) .newest).bind ma_tail_top_slots_l)))

/-- 检查名环境依次记录 ω、ω₁、η 与地面空集。 -/
noncomputable def co_ma_tail_env_l (w k a t : M.Domain) : Env M 4 :=
  ⟨Fin.cases w (Fin.cases k (Fin.cases a (fun _ => t))),fun _ => t⟩

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Coll(ω₁,<η) 在原地面有一个实际名称，表示 §7.6 的整个尾项。
    同一顶条件强迫该名称实现四项性质。 -/
theorem co_levy_ma_tail_name_l {ω κ η V B R b : M.Domain} (hw : M.IsOmega ω)
    (wη : M.mem ω η) (hκ : M.IsHartogsNumber I κ ω) (κη : M.mem κ η)
    (reg : M.IsRegularCardinal I η) (strong : M.IsStrongLimitCardinal I η)
    (rank : V_d I η V) (coll : Lcoll_d I ω κ η B R)
    (O : Cond_order_d M B R B) (bB : M.mem b B) (empty : ∀ x, ¬ M.mem x b) :
    ∃ w k a t T, Check_d M b ω w ∧ Check_d M b κ k ∧ Check_d M b η a ∧ Check_d M b b t ∧
      Name_d M B a ∧ Name_d M B t ∧ Name_d M B T ∧
      Forces_d M B R B co_ma_tail_s.code.erase ((co_ma_tail_env_l w k a t).push T) b := by
  obtain_dep ⟨w,cw,nw,_⟩ := zf_check_l M Z bB ω
  obtain_dep ⟨k,ck,nk,_⟩ := zf_check_l M Z bB κ
  obtain_dep ⟨a,ca,na,_⟩ := zf_check_l M Z bB η
  obtain_dep ⟨t,ct,nt,_⟩ := zf_check_l M Z bB b
  let ρ : Env M 11 := ⟨fun i => [ω,κ,η,V,B,R,b,w,k,a,t].get i,fun _ => t⟩
  let u : Fin 11 → Term 11 := .bound
  let α := co_levy_data_m u
  let φ : Formula 1 4 := .existsE co_ma_tail_s.code.erase
  let names : Fin 4 → Term 11 := Fin.cases (.bound 7) (Fin.cases (.bound 8)
    (Fin.cases (.bound 9) (fun _ => .bound 10)))
  have free : ∀ i, (names i).freeSupport = [] := Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
  have input : Formula.satisfies ρ α := (co_levy_data_sat_l I Z.1 ρ u).mpr
    ⟨hw,hκ,wη,κη,reg,strong,rank,coll,empty,cw,ck,ca,ct⟩
  have valid (N : Structure.{u}) (CN : N.Models ZFC) (ZN : N.Models ZF) (σ : Env N 11)
      (O : Cond_order_d N (σ.bound 4) (σ.bound 5) (σ.bound 4)) (data : Formula.satisfies σ α)
      {G : N.Domain → Prop} (g : Generic_d N (σ.bound 4) (σ.bound 5) (σ.bound 4) G) (bg : G (σ.bound 6))
      (ξ : Env (extension_l N ZN (σ.bound 4) (σ.bound 5) (σ.bound 4) G) 4)
      (vx : ∀ i, Qval_d N (σ.bound 4) (σ.bound 5) (σ.bound 4) G ((names i).eval σ) (ξ.bound i)) :
      Formula.satisfies ξ φ := by
    let In := kp_pair_l (ZF.modelsKP ZN)
    obtain_dep ⟨hw,hκ,wη,κη,reg,strong,rank,coll,empty,cw,ck,ca,ct⟩ := (co_levy_data_sat_l In CN.1 σ u).mp data
    let E := extension_l N ZN (σ.bound 4) (σ.bound 5) (σ.bound 4) G
    obtain_dep ⟨e,ev,ef,ei⟩ := check_map_l O ZN g bg
    have close := (lcoll_on_closed_l CN hw coll).1
    obtain_dep ⟨CE,wE,kE,_,aE,power,_⟩ := lcoll_cardinals_l CN hw wη hκ κη reg strong rank coll O close g bg e ei ef ev
    let zE := ZFC.models_zf_l CE
    let IE := kp_pair_l (ZF.modelsKP zE)
    obtain_dep ⟨P,hP⟩ := ZF.exists_powerSet zE (e (σ.bound 1))
    obtain_dep ⟨T,hT⟩ := ma_prep_rel_exists_l CE wE kE aE hP (power P hP)
    obtain_dep ⟨O₁,_,ccc,top,_⟩ := ma_prep_rel_forcing_l CE wE kE aE hT
    have xw : ξ.bound 0 = e (σ.bound 0) := qval_unique_l (vx 0) (ev _ _ cw)
    have xk : ξ.bound 1 = e (σ.bound 1) := qval_unique_l (vx 1) (ev _ _ ck)
    have xa : ξ.bound 2 = e (σ.bound 2) := qval_unique_l (vx 2) (ev _ _ ca)
    have xt : ξ.bound 3 = e (σ.bound 6) := qval_unique_l (vx 3) (ev _ _ ct)
    have eb (x : E.Domain) : ¬ E.mem x (e (σ.bound 6)) := fun h =>
      ((ef _ _).mp h).elim (fun y hy => empty y hy.1)
    have top₀ : Top_d (e (σ.bound 2)) T (e (σ.bound 6)) := by
      have kη : E.mem (e (σ.bound 1)) (e (σ.bound 2)) := (ef _ _).mpr ⟨σ.bound 1,κη,rfl⟩
      obtain_dep ⟨r,re,ra,_⟩ := top _ kη
      have eq := CE.1.eq_of_same_members r (e (σ.bound 6)) (fun x => iff_of_false (re x) (eb x))
      exact ⟨eq ▸ ra,fun p hp => by
        obtain_dep ⟨q,qe,_,pq⟩ := top p hp
        exact (CE.1.eq_of_same_members q (e (σ.bound 6)) (fun x => iff_of_false (qe x) (eb x))) ▸ pq⟩
    refine (Formula.satisfies_exists_iff ξ _).mpr ⟨T,?_⟩
    simp only [co_ma_tail_s, schema_read]
    apply (Formula.satisfies_conj_iff ..).mpr
    refine ⟨?_,(Formula.satisfies_conj_iff ..).mpr ⟨?_,(Formula.satisfies_conj_iff ..).mpr ⟨?_,?_⟩⟩⟩
    · apply (ma_prep_rel_sat_l IE CE.1 (ξ.push T) _ _ _ _).mpr
      change Ma_prep_rel_d IE (ξ.bound 0) (ξ.bound 1) (ξ.bound 2) T
      rw [xw,xk,xa]
      exact hT
    · apply (Formula.satisfies_bind _ _ _).mpr
      apply (preord_sat_l CE.1 _ _ _).mpr
      change Preord_d E (ξ.bound 2) T
      rw [xa]
      exact ⟨O₁.refl,O₁.trans⟩
    · apply (Formula.satisfies_bind _ _ _).mpr
      apply (ccc_exists_sat_l IE CE.1 _ _ _).mpr
      change ∃ ν, E.IsOmega ν ∧ Ccc_d E IE ν (ξ.bound 2) T (ξ.bound 2)
      rw [xa]
      exact ⟨e (σ.bound 0),wE,ccc⟩
    · apply (Formula.satisfies_bind _ _ _).mpr
      apply (top_sat_l CE.1 _ _ _ _).mpr
      change Top_d (ξ.bound 2) T (ξ.bound 3)
      rw [xa,xt]
      exact top₀
  let ζ := co_ma_tail_env_l w k a t
  have nn : ∀ i, Name_d M B (ζ.bound i) := Fin.cases nw (Fin.cases nk (Fin.cases na (fun _ => nt)))
  have bz : b ≠ B := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) B (eq ▸ bB)
  have env_eq : (⟨fun i => (names i).eval ρ,ρ.free⟩ : Env M 4) = ζ := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))),rfl⟩
  have ns (i) : Name_d M B ((names i).eval ρ) :=
    congrArg (fun (η : Env M 4) => Name_d M B (η.bound i)) env_eq ▸ nn i
  have ex := forces_of_countable_generics_l (Γ := ZFC) φ co_ma_tail_s.code.closed α
    (co_levy_data_m_freeClosed u (fun _ => rfl)) names (.bound 4) (.bound 5) (.bound 4) (.bound 6)
    free rfl rfl rfl rfl (fun N ZN CN _ σ O _ _ _ data G g bg ξ vx => valid N CN ZN σ O data g bg ξ vx)
    Z CM ρ O ns bB bz input
  have ex' : Forces_d M B R B (.existsE co_ma_tail_s.code.erase) ζ b := env_eq ▸ ex
  obtain_dep ⟨T,nT,_,spec⟩ := maximum_l O CM co_ma_tail_s ζ nn
  exact_pack ⟨w,k,a,t,T,cw,ck,ca,ct,na,nt,nT,(spec b bB bz).mp ex'⟩

/-- 同一个尾项的预序、链条件及顶条件，取二步构造直接使用的参数顺序。 -/
theorem co_ma_tail_structure_l {B R b w k a t T : M.Domain} (hE : Extensional M)
    (h : Forces_d M B R B co_ma_tail_s.code.erase ((co_ma_tail_env_l w k a t).push T) b) :
    Forces_d M B R B (preord_m .newest (.bound 1)) (ord_env_l M a T) b ∧
    Forces_d M B R B (ccc_exists_m .newest (.bound 1)) (ord_env_l M a T) b ∧
    Forces_d M B R B (top_m (.bound 1) (.bound 2) .newest) (top_env_l a T t) b := by
  simp only [co_ma_tail_s, schema_read] at h
  have hs := (forces_conj_l _ _ _ b).mp h
  have hp := (forces_conj_l _ _ _ b).mp hs.2
  have ht := (forces_conj_l _ _ _ b).mp hp.2
  exact ⟨(forces_env_l hE _ (preord_m_freeClosed _ _ rfl rfl) _ _ (Fin.cases rfl (fun _ => rfl)) b).mp
      ((forces_bind_l hE _ _ _ b).mp hp.1),
    (forces_env_l hE _ (ccc_exists_m_freeClosed _ _ rfl rfl) _ _ (Fin.cases rfl (fun _ => rfl)) b).mp
      ((forces_bind_l hE _ _ _ b).mp ht.1),
    (forces_env_l hE _ (top_m_freeClosed _ _ _ rfl rfl rfl) _ _ (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) b).mp
      ((forces_bind_l hE _ _ _ b).mp ht.2)⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_LevyMATail

section _merged_1_LevyMAExtension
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
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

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
  obtain_dep ⟨pre,_,_⟩ := co_ma_tail_structure_l Z.1 force
  obtain_dep ⟨g₀,gb,Q,D,J,va,vt,edges,OJ,g₁,j,checks,full,inj,iso⟩ := two_step_factors_over_l O Z step L nT pre g
  let G := First_generic_d M B R U
  let E := extension_l M Z B R B G
  have qeq : Q = j η := qval_unique_l va (checks _ _ ca)
  subst Q
  obtain_dep ⟨CE,wE,kE,_,aE,_,_⟩ := lcoll_cardinals_l CM hw wη hκ κη reg strong rank coll O
    (lcoll_on_closed_l CM hw coll).1 g₀ gb j inj full checks
  let zE := ZFC.models_zf_l CE
  let IE := kp_pair_l (ZF.modelsKP zE)
  let ρ := (co_ma_tail_env_l w k a t).push T
  let ξ := (co_ma_tail_env_l (M := E) (j ω) (j κ) (j η) (j b)).push D
  have vals : ∀ i, Qval_d M B R B G (ρ.bound i) (ξ.bound i) := Fin.cases vt
    (Fin.cases (checks _ _ cw) (Fin.cases (checks _ _ ck) (Fin.cases (checks _ _ ca) (fun _ => checks _ _ ct))))
  have spec := (forcing_closed_truth_l Z O g₀ co_ma_tail_s.code.erase co_ma_tail_s.code.closed ρ ξ vals).mp ⟨b,gb,force⟩
  simp only [co_ma_tail_s, schema_read] at spec
  obtain_dep ⟨sat,_⟩ := (Formula.satisfies_conj_iff ..).mp spec
  have tail : Ma_prep_rel_d IE (j ω) (j κ) (j η) D := (ma_prep_rel_sat_l IE CE.1 ξ _ _ _ _).mp sat
  obtain_dep ⟨_,_,_,top,work⟩ := ma_prep_rel_forcing_l CE wE kE aE tail
  let H := Second_generic_d M Z B R B G U (j η) D
  have eq p q (hp : E.mem p (j η)) (hq : E.mem q (j η)) : Entry_d E p q J ↔ Entry_d E p q D :=
    (edges p q).trans ⟨fun h => h.2.2,fun h => ⟨hp,hq,h⟩⟩
  have gD : Generic_d E (j η) D (j η) H := (generic_order_l eq H).mp g₁
  have compare := iso.trans_l ((extension_order_congr_l zE (G := H) eq).comp_l j)
  obtain_dep ⟨f,mem,_,fo,over⟩ := compare.symm_l
  obtain_dep ⟨e,_,_,ev,CD,wD,kD,aD,power,ma⟩ := work gD
  have ground x : Gval_d E (j η) D (j η) H (j x) (e (j x)) := by
    obtain_dep ⟨d,hd⟩ := gD.inhabited
    obtain_dep ⟨p,ep,pQ,dp⟩ := top d (gD.proper d hd).1
    have hp := gD.upward d p hd pQ dp
    obtain_dep ⟨s,cs,_,_⟩ := zf_check_l E zE pQ (j x)
    exact ⟨p,s,hp,cs,ev _ _ ⟨p,ep,cs⟩⟩
  let ρ := ((⟨fun _ => e (j η),fun _ => e (j η)⟩ : Env _ 1).push (e (j κ))).push (e (j ω))
  let φ : Formula 1 3 := co_levy_ma_result_m (.bound 0) (.bound 1) (.bound 2)
  let C₁ := preserves_zfc_l L CM g
  have sat : Formula.satisfies ρ φ := (co_levy_ma_result_sat_l
    (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CD))) CD.1 ρ _ _ _).mpr ⟨wD,kD,aD,power,ma⟩
  have res := (co_levy_ma_result_sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C₁))) C₁.1
    (image_env_l f ρ) (.bound 0) (.bound 1) (.bound 2)).mp ((formula_image_l f fo mem φ ρ).mp sat)
  exact_pack ⟨f (e (j ω)),f (e (j κ)),f (e (j η)),(over ω _).mp (ground ω),(over κ _).mp (ground κ),
    (over η _).mp (ground η),res⟩

/-- 紧凑的地面证书恢复相同的二步扩张及其三个检查坐标。 -/
theorem co_levy_ma_order_extension_l {ω κ η C S : M.Domain} (data : Co_levy_ma_order_d I ω κ η C S)
    (O : Cond_order_d M C S C) {U} (g : Generic_d M C S C U) :
    let E := extension_l M Z C S C U
    let J := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (preserves_zfc_l O CM g)))
    ∃ w k a : E.Domain, Gval_d M C S C U ω w ∧ Gval_d M C S C U κ k ∧ Gval_d M C S C U η a ∧
      Co_levy_ma_result_d J w k a := by
  obtain_dep ⟨V,B,R,b,a,T,W,w,k,t,⟨hw,hκ,wη,κη,reg,strong,rank,coll,_,cw,ck,ca,ct⟩,step,nT,force⟩ := data
  have f : Forces_d M B R B co_ma_tail_s.code.erase ((co_ma_tail_env_l w k a t).push T) b :=
    (forces_env_l Z.1 _ co_ma_tail_s.code.closed _ _ (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))))) b).mp force
  exact co_levy_ma_extension_l CM hw wη hκ κη reg strong rank coll cw ck ca ct step O nT f g

end YesMetaZFC.SetTheory.Pmax
end _merged_1_LevyMAExtension

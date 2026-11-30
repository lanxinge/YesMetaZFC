import YesMetaZFC.SetTheory.Pmax.Closure.ChainArchive
import YesMetaZFC.SetTheory.HereditaryPairBound

/-! # 遗传可数条件码上的实际加强关系图 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

private set_predicate Co_strength_history0_d / co_strength_history0_m (ω z c κ J a D B b) in M using Z, K, I, Z.1 :=
  ⟪∃ α T N G H i d Y S j J',
    KP.succ0_sat_l(α,i) ∧ it_diagram_sat_l(ω,α,T,N,G) ∧
    (∀ l ∈ α, ∀ k ∈ l, rd_entry0_sat_l(k,l,T)) ∧ rd_entry0_sat_l(z,c,N) ∧
    Il_input_successors_d(ω,α,N,G,z,κ,J,H) ∧ Il_input_limits_d(α,N,G) ∧
    rd_entry0_sat_l(i,d,N) ∧ Formula.satisfies_isTransitive_iff(Y) ∧ Smem_d(d,Y,S) ∧
    It_map_d(G,z,i,j) ∧ j ∈ D ∧ Y ∈ D ∧ rd_entry0_sat_l(a,b,j) ∧ rd_entry0_sat_l(J,J',j) ∧ Co_ns_trace0_d(J',Y,B)⟫

private theorem co_strength_history0_iff_l {ω z c κ J a D B b : M.Domain} :
    Co_strength_history0_d Z ω z c κ J a D B b ↔ Co_strength_history_d Z ω z c κ J a D B b := by
  constructor
  · rintro ⟨α,T,N,G,H,i,d,Y,S,j,U,s,diag,lin,rest⟩
    exact ⟨α,T,N,G,H,i,d,Y,S,j,U,s,diag,fun k l hl hk => lin l hl k hk,rest⟩
  · rintro ⟨α,T,N,G,H,i,d,Y,S,j,U,s,diag,lin,rest⟩
    exact ⟨α,T,N,G,H,i,d,Y,S,j,U,s,diag,fun l hl k hk => lin k l hl hk,rest⟩

/-- 原三元组判据只读取根模型、根高度和加强历史，按强条件在前的方向建图。 -/
private set_predicate Co_strength_pair_d / co_strength_pair_m (ω z q p) in M using Z, K, Z.1 :=
  ⟪∃ D J a E B b c R κ,
    rt_tuple_sat_l(consₛ(D,consₛ(J,constₛ(1,a))),p) ∧ rt_tuple_sat_l(consₛ(E,consₛ(B,constₛ(1,b))),q) ∧
    Co_member0_d(c,D,R) ∧ Cl_upper_height_d(D,ω,κ) ∧
    (∃ T ∈ E, ∃ h ∈ E, Kc_cover_d(ω,T,h,p)) ∧ Co_strength_history0_d(ω,z,c,κ,J,a,E,B,b)⟫

private theorem co_strength_pair_iff_l {ω Ω z p q : M.Domain}
    (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q) :
    Co_strength_pair_d Z ω z q p ↔ Co_pmax_lt_d Z P Q := by
  constructor
  · rintro ⟨D,J,a,E,B,b,c,R,κ,hp,hq,root,height,count,hist⟩
    have ep := rt_tuple_inj_l hp P.code
    have eq := rt_tuple_inj_l hq Q.code
    have d : D = P.D := congrFun ep 0
    have j : J = P.J.val := congrFun ep 1
    have ap : a = P.a.val := congrFun ep 2
    have e : E = Q.D := congrFun eq 0
    have u : B = Q.J.val := congrFun eq 1
    have bq : b = Q.a.val := congrFun eq 2
    subst D J a E B b
    have ec := (smem_unique_l I Z.1 ((co_member0_iff_l K).mp root).2 P.src).1
    have ek := cl_upper_height_unique_l Z height (cl_condition_height_l Z P)
    subst c κ
    exact ⟨count,(co_strength_history0_iff_l Z).mp hist⟩
  · rintro ⟨count,hist⟩
    exact ⟨P.D,P.J.val,P.a.val,Q.D,Q.J.val,Q.a.val,P.c,P.R,P.k.val,P.code,Q.code,
      (co_member0_iff_l K).mpr ⟨P.transitive,P.src⟩,cl_condition_height_l Z P,count,(co_strength_history0_iff_l Z).mpr hist⟩

/-- 每个实际条件的原三元组属于同一个背景遗传可数层。 -/
theorem co_condition_hc_l {ω Ω z p H : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal Ω) (wΩ : M.mem ω Ω) (hc : H_d I Ω H)
    (P : Co_pmax_condition_d Z ω Ω z p) : M.mem p H := by
  have dH := (hc P.D).mpr (ZF.hmem_of_subset_l I Z lim P.transitive (fun _ h => h) wΩ P.count)
  have jH := ZF.h_transitive_l I Z hc P.D dH P.J.val P.J.property
  have aH := ZF.h_transitive_l I Z hc P.D dH P.a.val P.a.property
  obtain ⟨t,dp,u,jp,eq⟩ := P.code
  change u = P.a.val at eq
  subst u
  exact ZF.h_kpair_limit_l Z hw lim wΩ hc dH (ZF.h_kpair_limit_l Z hw lim wΩ hc jH aH jp) dp

/-- 用分离构造原加强关系在 HC 上的实际图。限制到实际条件时，精确读回原严格加强。 -/
theorem co_strength_set_l {ω Ω z H : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal Ω) (wΩ : M.mem ω Ω) (hc : H_d I Ω H) :
    ∃ L, M.IsSetRelationOn I L H ∧ ∀ p q
      (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q),
      Rd_entry_d q p L ↔ Co_pmax_lt_d Z P Q := by
  let ρ : Env M 2 := ⟨Fin.cases ω (fun _ => z),fun _ => z⟩
  let φ : BinarySchema 2 := {code := closedₛ co_strength_pair_m (.bound 2) (.bound 3) (.bound 1) .newest}
  obtain ⟨L,rel,rows⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ H
  refine ⟨L,rel,fun p q P Q => (rows q p).trans ?_⟩
  have sat : φ.denote ρ q p ↔ Co_strength_pair_d Z ω z q p :=
    readₛ co_strength_pair_sat_l Z ((ρ.push q).push p) ..
  exact ⟨fun h => (co_strength_pair_iff_l Z P Q).mp (sat.mp h.2.2),
    fun h => ⟨co_condition_hc_l Z hw lim wΩ hc Q,co_condition_hc_l Z hw lim wΩ hc P,
      sat.mpr ((co_strength_pair_iff_l Z P Q).mpr h)⟩⟩

end YesMetaZFC.SetTheory.Pmax

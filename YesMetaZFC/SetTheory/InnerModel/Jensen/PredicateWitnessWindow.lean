import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSmallChoice
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGraphChain

/-! # 有序初段上的全部见证记录

以 ⟨q,v⟩ 为 q 的一次成功见证。每个时刻 s 记录截至 s 已经成功的所有 q。
在包含指定时刻的有序微层上，一次分离得到所有 (q,s)，再同时取纤维。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}
variable {B P p q r s j u v w z ξ η : M.Domain}
variable {H R G t T : M.Domain}

set_predicate Ra_prior_d / ra_prior_m (L s t) in M :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(s,t) ∨ rd_entry0_sat_l(s,t,L)⟫

set_predicate Ra_report_d / ra_report_m (U H L s p) in M :=
  ⟪∀ q, q ∈ p ↔ ∃ w ∈ U, w ∈ H ∧ Ra_prior_d(L,w,s) ∧ ∃ v, kpair_sat_l(w,q,v)⟫

set_predicate Ra_reports_d / ra_reports_m (U H L B) in M :=
  ⟪∀ p, p ∈ B ↔ ∃ s ∈ U, Ra_report_d(U,H,L,s,p)⟫

private set_predicate Ra_window_d / ra_window_m (V T R d) in M :=
  ⟪∃ q ∈ V, ∃ s ∈ V, kpair0_sat_l(d,q,s) ∧
    ∃ w ∈ T, Ra_prior_d(R,w,s) ∧ ∃ v ∈ V, kpair0_sat_l(w,q,v)⟫

theoremₛ ra_prior_delta_l {d} (L s t : Term d) : (ra_prior_m L s t).IsDelta0 :=
  .disj (.atom ..) (rd_entry0_delta_l ..)

theoremₛ Ra_prior_d.local_l (end' : Rw_end_d V R U L) (tv : M.mem t V) :
    Ra_prior_d L s t ↔ M.mem s V ∧ Ra_prior_d R s t := by
  constructor
  · rintro (eq | st)
    · exact ⟨eq.symm ▸ tv,.inl eq⟩
    · exact ((end'.2 s t tv).mp st).imp_right Or.inr
  · rintro ⟨sv,eq | st⟩
    · exact .inl eq
    · exact .inr ((end'.2 s t tv).mpr ⟨sv,st⟩)

theoremₛ Ra_report_d.mono_l (wo : M.IsSetCodedWellOrder I L U)
    (su : M.mem s U) (tu : M.mem t U) (st : Ra_prior_d L s t)
    (p' : Ra_report_d U H L s p) (q' : Ra_report_d U H L t q) : M.MemberSubset p q := by
  intro x xp
  obtain_dep ⟨w,wu,wh,ws,v,wx⟩ := (p' x).mp xp
  refine (q' x).mpr ⟨w,wu,wh,?_,v,wx⟩
  rcases st with eq | st
  · exact eq ▸ ws
  exact .inr (ws.elim (fun e => e.symm ▸ st) (fun h => wo.linear.2.1.2 w wu s su t tu h st))

variable (oc : M.IsOrdinal c) (lu : Ja_value_d A c U)
    (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ U L) (cl : Ra_closed_d H U)
include Z oc lu og ord cl

theoremₛ ja_witness_window_l (tu : M.mem t U) :
    ∃ D, M.mem D U ∧
      (∀ p, M.mem p D ↔ ∃ s, M.mem s U ∧ Ra_prior_d L s t ∧ Ra_report_d U H L s p) ∧
      ∃ p, M.mem p D ∧ Ra_report_d U H L t p := by
  obtain_dep ⟨V,R,vu,ru,tv,tr,_,end'⟩ := ja_order_window_l Z oc lu og ord tu
  obtain_dep ⟨T,cut⟩ := ra_cut_exists_l k H V
  have th := ra_cut_iff_l.mp cut
  have tu' := cl.2 V vu T cut
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ ra_prior_m (.bound 1) .newest (.bound 2)
    delta0 := deltaₛ ra_prior_delta_l .. }
  let e : Env M 2 := ⟨Fin.cases R (fun _ => t),fun _ => V⟩
  have sat s : φ.denote e s ↔ Ra_prior_d R s t := readₛ ra_prior_sat_l Z.1 ..
  obtain_dep ⟨J,ju,seg⟩ := ja_separation_l Z oc lu vu φ e (Fin.cases ru (fun _ => tu))
  have upto s : M.mem s J ↔ Ra_prior_d L s t :=
    (seg s).trans ((and_congr_right fun _ => sat s).trans (Ra_prior_d.local_l end' tv).symm)
  obtain_dep ⟨P,pu,sq⟩ := cl.1.exists_l k .prod vu vu vu
  let ψ : Delta0UnarySchema 3 := {
    code := closedₛ ra_window_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.existsMem _ (.conj (ra_prior_delta_l ..) (.existsMem _ (kpair0_delta_l ..)))))) }
  let σ : Env M 3 := ⟨fun j => [V,T,R].get j,fun _ => V⟩
  have read d : ψ.denote σ d ↔ Ra_window_d V T R d := readₛ ra_window_sat_l Z.1 ..
  obtain_dep ⟨G,gu,table⟩ := ja_separation_l Z oc lu pu ψ σ
    (Fin.cases vu (Fin.cases tu' (Fin.cases ru (fun j => j.elim0))))
  have fiber s (sv : M.mem s V) p : Rd_fiber_d G s p ↔ Ra_report_d U H L s p := by
    apply forall_congr'
    intro q
    apply iff_congr Iff.rfl
    constructor
    · rintro ⟨d,tag,dg⟩
      obtain_dep ⟨_,_,_,_,ds,w,wt,ws,v,_,wv⟩ := (read d).mp ((table d).mp dg).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag ds
      obtain ⟨wv',wh⟩ := (th w).mp wt
      exact ⟨w,end'.1 _ wv',wh,(Ra_prior_d.local_l end' sv).mpr ⟨wv',ws⟩,v,wv⟩
    · rintro ⟨w,_,wh,ws,v,tag⟩
      obtain ⟨wv,loc⟩ := (Ra_prior_d.local_l end' sv).mp ws
      obtain ⟨qv,vv⟩ := po_pair_bound_l tr wv tag
      obtain_dep ⟨d,ds⟩ := I.total q s
      exact ⟨d,ds,(table d).mpr ⟨(sq d).mpr ⟨q,s,qv,sv,ds⟩,
        (read d).mpr ⟨q,qv,s,sv,ds,w,(th w).mpr ⟨wv,wh⟩,loc,v,vv,tag⟩⟩⟩
  obtain_dep ⟨D,du,all'⟩ := cl.1.exists_l k .fibers gu ju gu
  obtain_dep ⟨p,_,last⟩ := cl.1.exists_l k .fiber gu tu gu
  refine ⟨D,du,fun q => (all' q).trans ⟨?_,?_⟩,
    p,(all' p).mpr ⟨t,(upto t).mpr (.inl rfl),last⟩,(fiber t tv p).mp last⟩
  · rintro ⟨s,sj,hs⟩
    have sv := ((seg s).mp sj).1
    exact ⟨s,end'.1 _ sv,(upto s).mp sj,(fiber s sv q).mp hs⟩
  · rintro ⟨s,_,st,hs⟩
    exact ⟨s,(upto s).mpr st,(fiber s ((Ra_prior_d.local_l end' tv).mp st).1 q).mpr hs⟩

end YesMetaZFC.SetTheory.InnerModel

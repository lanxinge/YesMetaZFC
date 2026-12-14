import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageRelay

/-! # 任意宽极限处真实历史的测度迹可数完备

原极限无需在背景中为基数。对给定可数列，在背景中对每个成员选取开始
决定它的尾界；统一尾界处的临界点就是同时落入整列的一个实际元素。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω D X U α L Q G H V i κ T W c R : M.Domain}

variable (e : Extensional M) in
private set_predicate Dj_last_start_d / dj_last_start_m (i H F n j) in M using e :=
  ⟪∃ A, rd_entry0_sat_l(n,A,F) ∧ ∀ t ∈ i, j ∈ t →
    ∀ a, rd_entry0_sat_l(t,a,H) → a ∈ A⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_history_d.wide_limit_cc_l
    (h : Dj_history_d k D X U α L Q G H V)
    (lim : M.IsLimitOrdinal i) (si : Dj_at_d Q H V i κ T W c R)
    (wk : Lr_wide_d ω i) : Dj_cc_d ω κ W := by
  have ia := (h.index_domain i).mpr ⟨κ,si.1⟩
  obtain_dep ⟨_,_,_,_,_,_,_,_,model,_⟩ := h.limit_access_l Z ia lim si
  have st := (h.stages i κ T W c R si).1
  intro F fn
  let ρ : Env M 3 := ⟨fun n => [i,H,F].get n,fun _ => F⟩
  let φ : BinarySchema 3 := ⟨closedₛ dj_last_start_m (.bound 2) (.bound 3)
    (.bound 4) (.bound 1) .newest⟩
  have read n j : φ.denote ρ n j ↔ Dj_last_start_d i H F n j := readₛ dj_last_start_sat_l Z.1 ..
  obtain_dep ⟨P,fp,pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := ω) (Y := i) (by
    intro n nw
    obtain_dep ⟨A,aw,na⟩ := fn.2.1 n nw
    obtain_dep ⟨j,ji,tail⟩ := h.limit_measure_tail_l Z lim si (model.2.1 A aw) (st.ultra.base.bounds A aw)
    exact ⟨j,ji,(read n j).mpr ⟨A,na,fun t ti jt a ta => (tail t a ti (.inr jt) ta).mp aw⟩⟩)
  obtain_dep ⟨t,ti,bound⟩ := wk P (fn0_of_function_l k fp)
  obtain_dep ⟨a,ta⟩ := (h.index_domain t).mp (h.diagram.order.ordinal.transitive _ ia _ ti)
  refine ⟨a,h.index_lt_l Z ti ta si.1,?_⟩
  intro n A na
  obtain_dep ⟨j,_,nj⟩ := fp.2.2 n (fn.bound_l na).1
  obtain_dep ⟨A',na',hit⟩ := (read n j).mp (pick n j nj)
  exact (fn0_function_l k fn).1.2 n A' A na' na ▸ hit t ti (bound n j nj) a ta

section
variable {μ δ Y B j r f e : M.Domain} {Φ : List Lr_formula}

/-- 同一原壳上的每个可数测试族，都有一张实际的 κ→δ 过渡箭头。
结论只断言所需各像在同一张箭头的值域中。 -/
theoremₛ Dj_hull_map_d.orbit_l (hw : M.IsOmega ω)
    (g : Dj_hull_map_d k ω μ δ κ B j Φ)
    (read : ∀ p, p ∈ dj_relay_tests → p ∈ Φ)
    (wk : Lr_wide_d ω κ)
    (xy : Rd_entry_d X Y j) (fe : Rd_entry_d f e j)
    (num : M.IsSetInjectionFromTo I e Y δ) (relays : Dj_relays_d k δ Y e)
    (res : M.IsRestrictionOf I r j X) :
    ∀ T, Fn0_d ω X T →
    ∃ D Z₀ U α L Q G H V i A W c R j₁ B W' d P p,
      Dj_history_d k D Z₀ U α L Q G H V ∧
      Dj_at_d Q H V i κ A W c R ∧ Dj_at_d Q H V j₁ δ B W' d P ∧
      It_map_d G i j₁ p ∧ Dj_cc_d ω κ W ∧
      ∀ n E, Rd_entry_d n E T → ∀ S, Rd_entry_d E S r → ∃ x, Rd_entry_d x S p := by
  intro T fn
  let m := g.toLr_map_d
  have lnum := (lr_injection_l Z hw m xy g.move fe).mpr num
  obtainₛ F,ff,val := ⟪f ∘ T⟫ via (fn0_function_l k fn), lnum.1
  obtain_dep ⟨γ,gk,bound⟩ := wk F (fn0_of_function_l k ff)
  obtain_dep ⟨D,Z₀,U,α,L,Q,G,H,V,h,dd,kk,early⟩ := g.relay_l Z hw read xy fe relays gk
  obtain_dep ⟨A,W,c,R,si⟩ := h.at_index_l kk
  obtain_dep ⟨B',W',d,P,sj⟩ := h.at_index_l dd
  have ka := (h.index_domain κ).mpr ⟨κ,kk⟩
  have da := (h.index_domain δ).mpr ⟨δ,dd⟩
  obtain_dep ⟨p,leg⟩ := h.map_l ka da (.inr g.upper)
  refine ⟨D,Z₀,U,α,L,Q,G,H,V,κ,A,W,c,R,δ,B',W',d,P,p,h,si,sj,leg,
    h.wide_limit_cc_l C g.limit si wk,?_⟩
  intro n E ne S es
  obtain_dep ⟨t,_,et⟩ := lnum.1.2.2 E (fn.bound_l ne).2
  have tg := bound n t ((val n t).mpr ⟨(fn.bound_l ne).1,E,ne,et⟩)
  obtain_dep ⟨i,ik,q,x,iq,xs⟩ :=
    early E (fn.bound_l ne).2 t tg et S ((res.2 E S).mp es).2
  obtain_dep ⟨a,hw'⟩ := h.map_l (h.diagram.order.ordinal.transitive _ ka _ ik) ka (.inr ik)
  exact ((h.diagram.comp_graph_l hw' leg iq).2 x S).mp xs |>.imp fun _ v => v.2

end
end YesMetaZFC.SetTheory.InnerModel

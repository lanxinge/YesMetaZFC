import YesMetaZFC.Model.SetTheory.Multiverse.ObserverValuation
import YesMetaZFC.Model.SetTheory.Multiverse.ObserverUltrapower
import YesMetaZFC.Model.SetTheory.Multiverse.Iterated
import YesMetaZFC.Model.SetTheory.Multiverse.UltrafilterExtension

/-! # Gitman–Hamkins 复宇宙的观察证书

族由一集合世界的全部同构副本组成。证书还记录 Gitman–Hamkins 构造中
较强的见证形状：每个世界观察自己的副本，反向嵌入和超幂可从原世界出发。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {H : Structure.{u}} (I : kpair_convention_l.Interpretation H) (E : Extensional H)

set_predicate Mv_real_closure_d / mv_real_closure_m (ω p c X) in H using I, E :=
  ⟪∀ d Y T, zc_model_sat_l(ω, d, Y, T) → Mv_def_formula_d(ω, c, X, Y) →
    Mv_defrel_formula_d(ω, c, X, T) → Mv_family_formula_d(p, d)⟫

set_predicate Mv_rev_closure_d / mv_rev_closure_m (ω c X R) in H using I, E :=
  ⟪∀ d Y T q a j, smdl_sat_l(d, Y, T) → Mv_emb_formula_d(ω, c, X, R, d, Y, T, q, a, j) →
    ∃ i y, Mv_iso_formula_d(Y, T, X, R, i) ∧ mv_pairmem(a, y, j) ∧ mv_pairmem(y, a, i)⟫

set_predicate Mv_class_closure_d / mv_class_closure_m (ω p c X R) in H using I, E :=
  ⟪∀ P S, Mv_poset_formula_d(ω, c, X, P, S) → Mv_pres_formula_d(ω, c, X, R, P, S) →
    ∃ G d Y T, smdl_sat_l(d, Y, T) ∧ Mv_family_formula_d(p, d) ∧
      Mv_generic_formula_d(ω, c, X, P, S, G) ∧ Mv_ext_formula_d(X, R, P, G, Y, T)⟫

set_predicate Mv_set_closure_d / mv_set_closure_m (p X R) in H using I, E :=
  ⟪∀ D ∈ X, ∀ S ∈ X, ∀ z ∈ X, Mv_set_order_d(X,R,D,S,z) →
    ∃ G d Y T, smdl_sat_l(d,Y,T) ∧ Mv_family_formula_d(p,d) ∧ Mv_set_ext_d(X,R,D,S,z,G,Y,T)⟫

set_predicate Mv_nu_closure_d / mv_nu_closure_m (X R) in H using I, E :=
  ⟪∀ D ∈ X, ∀ U ∈ X, Mv_ultrafilter_at_d(X,R,D,U) →
    ∃ q, Mv_ultrapower_formula_d(X,R,D,U,X,R,q) ∧ Mv_constant_formula_d(X,R,D,U,U,q)⟫

/-- 一阶证书同时断言每个成员是可数、非良基的完整内部 ZFC 模型。 -/
set_predicate Mv_observer_formula_d / mv_observer_m (ω p) in H using I, E :=
  ⟪(∃ c, Mv_family_formula_d(p, c)) ∧
    (∀ c, Mv_family_formula_d(p, c) → ∃ X R, zc_model_sat_l(ω, c, X, R) ∧
      Formula.satisfies_cardinalLessOrEqual_iff(X, ω) ∧ Mv_ill_formula_d(ω, X, R) ∧
      Mv_real_closure_d(ω, p, c, X) ∧ Mv_rev_closure_d(ω, c, X, R) ∧
      Mv_class_closure_d(ω, p, c, X, R) ∧ Mv_set_closure_d(p,X,R) ∧ Mv_nu_closure_d(X,R) ∧
      Mv_obs_formula_d[false] (X, R, X, R) ∧
      Mv_obs_formula_d[true] (X, R, X, R))⟫

theorem mv_observer_read_l (B : Mv_bg_m.{u}) (p : B.model.Domain)
    (h : Mv_observer_formula_d B.pair_l B.omega p) :
    Mv_axioms_d B (Mv_family_formula_d B.pair_l p) ∧
      ∀ M : B.world_m, Mv_family_formula_d B.pair_l p M.code →
        M.countable_d B.omega ∧ M.ill_founded_d B.omega := by
  let C := Mv_family_formula_d B.pair_l p
  have facts (M : B.world_m) (hM : C M.code) :
      M.zfc_d B.omega ∧ M.countable_d B.omega ∧ M.ill_founded_d B.omega ∧
      Mv_real_closure_d B.pair_l B.omega p M.code M.carrier ∧
      Mv_rev_closure_d B.pair_l B.omega M.code M.carrier M.rel ∧
      Mv_class_closure_d B.pair_l B.omega p M.code M.carrier M.rel ∧
      Mv_set_closure_d B.pair_l p M.carrier M.rel ∧
      Mv_nu_closure_d B.pair_l M.carrier M.rel ∧
      Mv_obs_formula_d B.pair_l false M.carrier M.rel M.carrier M.rel ∧
      Mv_obs_formula_d B.pair_l true M.carrier M.rel M.carrier M.rel := by
    obtain ⟨X,R,z,k,i,a,b,f,s,n,c,m⟩ := h.2 M.code hM
    obtain ⟨rfl,rfl⟩ := smdl_unique_l B.pair_l M.spec z.model
    exact ⟨z,k,i,a,b,f,s,n,c,m⟩
  have nu (M : B.world_m) (z : M.zfc_d B.omega) (hM : C M.code) (D U : M.native_l.Domain)
      (hU : FilterZF.Maximal_d (ℳ := M.native_l) D U) :
      ∃ q, B.ultrapower_d M M z D U q ∧ B.constant_image_d z D U q U := by
    obtain ⟨_,_,_,_,_,_,_,n,_,_⟩ := facts M hM
    obtain ⟨q,a,b⟩ := n D.val D.property U.val U.property
      ((mv_ultrafilter_at_read_l _ M D U).mpr hU)
    exact ⟨q,(mv_ultrapower_read_l B M M z D U q).mp a,(mv_constant_read_l B M M z D U U q).mp b⟩
  refine ⟨{
    inhabited := h.1
    worlds := fun c hc => ?_
    realizability := fun M _ hM N hN => ?_
    countability := fun M hM => ?_
    reverse_embedding := fun M hM N q a j hj => ?_
    forcing := fun M hM D R z hO hP => ?_
    class_forcing := fun M hM P hp => ?_
    mirage := fun M hM => ?_
    reverse_ultrapower := fun M hM => ?_
    strong_reverse_ultrapower := fun M hM D U hU => ?_
  }, fun M hM => ⟨(facts M hM).2.1,(facts M hM).2.2.1⟩⟩
  · obtain ⟨X,R,z,_⟩ := h.2 c hc
    exact ⟨⟨c,X,R,z.model⟩,rfl,z⟩
  · obtain ⟨_,_,_,k,_,_,_,_,_,_⟩ := facts M hM
    have hC := k N.code N.carrier N.rel hN.2.2.1
      ((mv_def_read_l _ M).mpr hN.1) ((mv_defrel_read_l _ M).mpr hN.2.1)
    exact ⟨N,hC,B.iso_refl_l N⟩
  · obtain ⟨z,_,_,_,_,_,_,_,k,_⟩ := facts M hM
    exact ⟨M,z,hM,(mv_obs_read_l B M M z false).mp k⟩
  · obtain ⟨_,_,_,_,h',_,_,_,_,_⟩ := facts M hM
    obtain ⟨i,y,k,ha,hy⟩ := h' N.code N.carrier N.rel q a j N.spec ((mv_emb_read_l B M N q a j).mpr hj)
    exact ⟨M,N,a,j,i,y,hM,hj,k,ha,hy⟩
  · obtain ⟨Z,_,_,_,_,_,h',_,_,_⟩ := facts M hM
    have e := (B.models_l Z).1
    obtain ⟨G,c,Y,T,k,hC,h⟩ := h' D.val D.property R.val R.property z.val z.property
      ((mv_set_order_read_l _ M e D R z).mpr ⟨hO,hP⟩)
    exact ⟨G,⟨c,Y,T,k⟩,hC,(mv_set_ext_read_l _ M ⟨c,Y,T,k⟩ e D R z G).mp h⟩
  · have z := (B.models_l (facts M hM).1).1
    obtain ⟨_,_,_,_,_,h',_,_,_,_⟩ := facts M hM
    obtain ⟨G,d,Y,T,k,hC,g,f⟩ := h' P.carrier P.order ((mv_poset_read_l _ M).mpr ⟨P,rfl,rfl⟩)
      ((mv_pres_read_l P z).mpr hp)
    exact ⟨G,⟨d,Y,T,k⟩,hC,(mv_generic_read_l B.pair_l P).mp g,(mv_ext_read_l P z ⟨d,Y,T,k⟩).mp f⟩
  · obtain ⟨z,_,_,_,_,_,_,_,_,k⟩ := facts M hM
    exact ⟨M,z,hM,(mv_obs_read_l B M M z true).mp k⟩
  · have z := (facts M hM).1
    have Z := B.models_l z
    obtain ⟨w,hw⟩ := ZF.exists_omega (ZFC.models_zf_l Z)
    obtain ⟨U,hU,_⟩ := FilterZF.uf_omega_l Z hw
    obtain ⟨q,h,_⟩ := nu M z hM w U hU
    exact ⟨M,z,w,U,q,hM,hw,h⟩
  · have z := (facts M hM).1
    obtain ⟨q,h,i⟩ := nu M z hM D U hU
    exact ⟨M,z,D,U,q,hM,h,i⟩

end YesMetaZFC.SetTheory.Multiverse

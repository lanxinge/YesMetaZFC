import YesMetaZFC.SetTheory.Stationary.SingleTowerQuotient
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.ScaleTrees
open scoped YesMetaZFC.Tactic.Slim

/-! # 测度投影与低塔的商对应交换

第一张商表上的代表沿前缀映射复合，得到第二张商表上的代表。
两侧复合仍然匹配，从而标签的严格下降检验在坍塌后保持。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))
variable {ω δ V P R : M.Domain} {G : M.Domain → Prop} (hw : M.IsOmega ω)
  (woodin : Woodin_d I δ) (rank : V_d I δ V)
  (carrier : Ct_carrier_d I ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d a b)
  (generic : Generic_d M P R P G)
local_alias "N" => ft_structure_l (ZFC.models_zf_l zC) order generic
local_alias "E" => extension_l M (ZFC.models_zf_l zC) P R P G
variable (e : M.Domain → (E).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (E).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M P R P G a (e a))
    (π : (N).Domain → (E).Domain) (pi : Function.Injective π)
    (pf : ∀ a y, (E).mem y (π a) ↔ ∃ b, (N).mem b a ∧ π b = y)
    (copies : ∀ p, Ct_copy_d zC order generic e p (π p))
variable {j : M.Domain → (N).Domain} (image : ∀ x, Ft_image_d Z order generic x (j x))
local_alias "ZE" => preserves_zf_l (ct_order_l Z carrier order) Z generic
local_alias "ZN" => ZFC.models_zf_l (ft_models_zfc_l zC hw rank (Ct_carrier_d.refines_l I carrier) order generic)
variable {β D U L i θ C J Y F : M.Domain}
  (ms : Ms_scheme_d Z ω β D U L i θ C J Y F)
  (low : M.mem δ β) (fix : π (j θ) = e θ)

include ms in
theoremₛ ct_chart_exact_l {u c X A α q}
    (uc : Rd_entry_d u c J) (code : Rd_quad_d c X A α q)
    (ultra : FilterZF.Maximal_d (ℳ := M) X u) (h : Rq_ordinal_quotient_d Z X θ u A α q) :
    α = θ ∧ Ed_complete_d β X u := by
  obtain ⟨_,X',_,_,u',comp⟩ := ms.pool _ (ms.charts.function.bound_l uc).1
  have eq := Z.1.eq_of_same_members X' X fun a =>
    ⟨ultra.1.1 X' u'.1.2.1 a,u'.1.1 X ultra.1.2.1 a⟩
  subst X'
  refine ⟨?_,comp⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) h.ordinal ms.strong.1.1 with eq | lt | gt
  · exact eq
  · exact (ZF.cardinal_not_le_member_l I Z ms.strong.1 lt (h.lower_l Z ultra)).elim
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) θ (ms.budget.labels u θ ⟨c,X,A,α,q,uc,code,gt⟩)).elim

/-- 在一对固定商行上，先计算代表复合的值，再比较标签。 -/
private set_predicate Ct_step_d / ct_step_m (θ J u v X A t q r) in M :=
  ⟪∀ f g a z b, Rd_entry_d(f,a,q) → Rd_entry_d(g,z,r) → Cp0_d(A,X,θ,t,f,g) →
    (Rq_label_step_d(θ,J,u,v,a,b) ↔ b ∈ z)⟫

private theoremₛ ct_step_l {u v X A B H c d t q r}
    (table : Fn0_d U C J) (uc : Rd_entry_d u c J) (vd : Rd_entry_d v d J)
    (cc : Rd_quad_d c X B θ q) (dd : Rd_quad_d d A H θ r)
    (h : Rq_ordinal_quotient_d Z X θ u B θ q) (k : Rq_ordinal_quotient_d Z A θ v H θ r)
    (uu : FilterZF.IsFilter_d (ℳ := M) X u) (vv : FilterZF.IsFilter_d (ℳ := M) A v)
    (push : Ed_push_d A X v t u) (ft : Fn0_d A X t)
    (law : ∀ y x, Rd_entry_d y x t ↔ M.mem y A ∧ M.mem x X ∧ M.MemberSubset x y) :
    Ct_step_d θ J u v X A t q r := by
  obtain ⟨l,inj,read,_⟩ := h.project_l Z k uu vv push ft
  intro f g a z b fa gz cp
  have lift : Rq_lift_value_d A X θ t q r a z := ⟨f,g,fa,gz,cp⟩
  refine (rq_label_step_at_l Z table uc vd cc dd ft law).trans ⟨?_,fun bz => ⟨z,lift,bz⟩⟩
  rintro ⟨w,aw,bw⟩
  exact inj.1.1.2 a w z ((read a w).mpr aw) ((read a z).mpr lift) ▸ bw

include hw rank carrier image in
private theoremₛ ct_match_comp_l {u v X A t f f' g g'}
    (push : Ed_push_d A X v t u) (ft : Fn0_d A X t) (jt : Fn0_d (j A) (j X) (j t))
    (ff : Fn0_d X θ f) (gf : Fn0_d (j X) (j θ) g)
    (cp : Cp0_d A X θ t f f') (cp' : Cp0_d (j A) (j X) (j θ) (j t) g g')
    (match₀ : Ct_match_d j π e u f g) : Ct_match_d j π e v f' g' := by
  have elem : Pe_d j := ct_embedding_l zC hw rank carrier order generic image
  obtain ⟨B,bu,agree⟩ := match₀
  obtain ⟨_,L,lv,law⟩ := (push B).mp bu
  refine ⟨L,lv,fun x y xl xy => ?_⟩
  obtain ⟨_,a,ab,xa⟩ := (law x).mp xl
  obtain ⟨w,aw,eq⟩ := agree a y ab ((cp.value_l ft ff xa).mp xy)
  have jxa : Rd_entry_d (j x) (j a) (j t) := by
    transferₛ from xa via elem using [Z.1,ZN.1] reading rd_entry0_sat_l
  exact ⟨w,(cp'.value_l jt gf jxa).mpr aw,eq⟩

include hw woodin rank carrier ei ef ground pi pf copies image ms low fix in
theoremₛ ct_label_step_l {Q T s t k n m u v a b a' b'}
    (cand : Rq_candidate_d ω D Q T s t) (ft : Fn0_d k U t)
    (nu : Rd_entry_d n u t) (mv : Rd_entry_d m v t) (nm : M.MemberSubset n m)
    (at₀ : M.mem a θ) (ea : e a = π a') (eb : e b = π b') :
    Rq_label_step_d θ J u v a b ↔ Rq_label_step_d (j θ) (j J) (j u) (j v) a' b' := by
  let kp := ZF.modelsKP Z
  let kn := ZF.modelsKP ZN
  have elem : Pe_d j := ct_embedding_l zC hw rank carrier order generic image
  have above := ms.strong.1.1.transitive _ ms.budget.above _ low
  have fun₀ := (fn0_function_l kp ft).1.2
  obtain ⟨c,X,A,α,q,uc,cc,xx,uu,h⟩ := ms.charts.at_l Z (ft.bound_l nu).2 cand nu fun₀
  obtain ⟨d,Y',B,γ,r,vd,dd,yy,vv,k'⟩ := ms.charts.at_l Z (ft.bound_l mv).2 cand mv fun₀
  obtain ⟨eh,cu⟩ := ct_chart_exact_l zC ms uc cc uu h
  obtain ⟨ek,cv⟩ := ct_chart_exact_l zC ms vd dd vv k'
  subst α γ
  obtain ⟨p,fp,law⟩ := rq_prefix_map_l Z nm ((rq_words_l Z).mp xx) ((rq_words_l Z).mp yy)
  have push := (rq_project_iff_push_l Z ((rq_words_l Z).mp xx) ((rq_words_l Z).mp yy) uu.1 law).mp
    (cand.2 n m u v nu mv nm)
  have test := ct_step_l zC ms.charts.function uc vd cc dd h k' uu.1 vv.1 push fp law
  have test' : Ct_step_d (j θ) (j J) (j u) (j v) (j X) (j Y') (j p) (j q) (j r) := by
    transferₛ from test via elem using [Z.1,ZN.1] reading ct_step_sat_l
  have jp : Fn0_d (j Y') (j X) (j p) := by
    transferₛ from fp via elem using [Z.1,ZN.1] reading fn0_sat_l
  obtain ⟨_,jh⟩ := ct_quotient_image_l zC hw rank carrier order generic image uu h
  obtain ⟨_,jk⟩ := ct_quotient_image_l zC hw rank carrier order generic image vv k'
  obtain ⟨f,hf,fa⟩ := h.onto a at₀
  have ff := fn0_of_function_l kp ((h.space f).mp hf)
  obtain ⟨g,gf,ag⟩ := ct_match_tower_l zC hw woodin rank carrier order generic e ei ef ground π pi pf copies image
    uu cu low above ms.regular fix ff
  obtain ⟨w,_,gw⟩ := jh.function.2.2 g ((jh.space g).mpr (fn0_function_l kn gf))
  have eq := ct_match_label_l zC hw woodin rank carrier order generic e ei ef ground π pi pf copies image
    uu cu low above ms.regular fix h fa gw ag
  obtain rfl := pi (eq.symm.trans ea)
  obtain ⟨f',cp⟩ := cp0_exists_l kp fp ff
  obtain ⟨g',cp'⟩ := cp0_exists_l kn jp gf
  obtain ⟨z,_,fz⟩ := k'.function.2.2 _ ((k'.space _).mpr (fn0_function_l kp cp.1))
  obtain ⟨z',_,gz⟩ := jk.function.2.2 _ ((jk.space _).mpr (fn0_function_l kn cp'.1))
  have ag' := ct_match_comp_l zC hw rank carrier order generic e π image push fp jp ff gf cp cp' ag
  have ez := ct_match_label_l zC hw woodin rank carrier order generic e ei ef ground π pi pf copies image
    vv cv low above ms.regular fix k' fz gz ag'
  rw [test _ _ _ _ _ fa fz cp,test' _ _ _ _ _ gw gz cp',← image_member_l e ei ef,ez,eb,
    image_member_l π pi pf]

end YesMetaZFC.SetTheory.Stationary

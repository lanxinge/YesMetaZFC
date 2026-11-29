import YesMetaZFC.SetTheory.Stationary.CountableRealDecisions
import YesMetaZFC.Model.Forcing.Functions.CheckCompare
import YesMetaZFC.Model.Forcing.Functions.ValueIsomorphism

/-! # 将坍塌实数送回其实际来源低塔扩张 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}}

/-- 把逐坐标决定条件实际收成一个检查子集名字。 -/
theorem ct_real_name_l (z : M.Models ZF) {Q D : M.Domain} {G : M.Domain → Prop}
    (r : Ft_rep_m (kp_pair_l (ZF.modelsKP z)) G) (br : M.mem r.condition Q)
    {ω : M.Domain} (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP z)) D ω ω) :
    ∃ τ, Ck_bound_d Q r.condition D τ ∧ ∀ v, M.mem v τ ↔ ∃ i j d t c,
      M.mem i ω ∧ M.mem j ω ∧ KPair_d M d i j ∧ Check_d M r.condition d t ∧
      M.mem c Q ∧ KPair_d M v t c ∧ Ct_real_dec_d (kp_pair_l (ZF.modelsKP z)) r i j c := by
  let I := kp_pair_l (ZF.modelsKP z)
  obtain ⟨a,ca,_,_⟩ := zf_check_l M z br D
  obtain ⟨S,hS⟩ := entry_domain_l M z a
  obtain ⟨U,hU⟩ := ZF.exists_cartesianProduct z I S Q
  let σ : Env M 5 := ⟨fun i => [r.condition,r.support,r.graph,ω,Q].get i,fun _ => r.condition⟩
  let a₀ : Term 6 := .bound 1
  let X₀ : Term 6 := .bound 2
  let f₀ : Term 6 := .bound 3
  let w : Term 6 := .bound 4
  let B : Term 6 := .bound 5
  let v : Term 6 := .newest
  let φ : UnarySchema 5 := {
    body := set[6] ⟪∃ i j d t c,
      i ∈ ⌜w⌝ₛ ∧ j ∈ ⌜w⌝ₛ ∧ ⌜kpair0_m⌝ₚ(d,i,j) ∧ ⌜check_m⌝ₚ(⌜a₀⌝ₛ,d,t) ∧
      c ∈ ⌜B⌝ₛ ∧ ⌜kpair0_m⌝ₚ(⌜v⌝ₛ,t,c) ∧ ⌜ct_real_dec_m⌝ₚ(⌜a₀⌝ₛ,⌜X₀⌝ₛ,⌜f₀⌝ₛ,i,j,c)⟫
    freeClosed := by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,w,B,v,a₀,X₀,f₀] }
  have sat v : φ.denote σ v ↔ ∃ i j d t c,
      M.mem i ω ∧ M.mem j ω ∧ KPair_d M d i j ∧ Check_d M r.condition d t ∧
        M.mem c Q ∧ KPair_d M v t c ∧ Ct_real_dec_d I r i j c := by
    simp only [φ,UnarySchema.denote,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff,kpair0_sat_l z.1,check_sat_l M z.1,Definitional.Term.eval_weaken]
    refine exists_congr fun i => exists_congr fun j => exists_congr fun d => exists_congr fun t => exists_congr fun c => ?_
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    exact ct_real_dec_sat_l z (σ.push v |>.push i |>.push j |>.push d |>.push t |>.push c)
      (.bound 6) (.bound 7) (.bound 8) (.bound 4) (.bound 3) .newest r rfl rfl rfl
  obtain ⟨τ,sep⟩ := ZF.separation_exists_d z φ σ U
  have read v := (sep v).trans (and_congr_right fun _ => sat v)
  have reads v : M.mem v τ ↔ ∃ i j d t c,
      M.mem i ω ∧ M.mem j ω ∧ KPair_d M d i j ∧ Check_d M r.condition d t ∧
      M.mem c Q ∧ KPair_d M v t c ∧ Ct_real_dec_d I r i j c := by
    refine (read v).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨i,j,d,t,c,hi,hj,dt,ct,hc,pair,_⟩ := h
    have hd := (product d).mpr ⟨i,hi,j,hj,dt⟩
    obtain ⟨p,hp⟩ := I.total t r.condition
    have pa := (check_mem_l M z.1 (check_ind_l M z) ca p).mpr ⟨d,t,hd,ct,hp⟩
    exact (hU v).mpr ⟨t,(hS t).mpr ⟨r.condition,p,hp,pa⟩,c,hc,pair⟩
  refine ⟨τ,fun v hv => ?_,reads⟩
  obtain ⟨i,j,d,t,c,hi,hj,dt,ct,hc,pair,_⟩ := (reads v).mp hv
  exact ⟨t,c,d,pair,hc,(product d).mpr ⟨i,hi,j,hj,dt⟩,ct⟩

variable (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local notation "N" => cr_structure_l hZFC h

/-- 每个坍塌实数是某个真实低塔强迫扩张的实数，且完整函数图逐坐标一致。 -/
theorem cr_rank_real_forward_l (hE : E.Models ZF)
    (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (lim : M.IsLimitOrdinal m) (above : M.mem ω m)
    {A q C S j D F : E.Domain} (quot : Fe_quotient_d Z (G := G) e W A q C S)
    {b p : (N).Domain} (ib : Cr_image_d hZFC h W b) (tb : (N).TransitiveSet b)
    (td : E.TransitiveSet D) (rel : Cr_rank_iso_d hZFC h e q j F D b)
    {x : E.Domain} (px : Cr_rank_copy_d hZFC h e q j F p x) (fn : Fn0_d (e ω) (e ω) x) :
    ∃ s : Cr_stage_m Z ω η, ∃ τ, Fn_value_d Z e s.conditions s.relation s.conditions ω τ
      (fun a => M.mem a s.conditions ∧ G a) x := by
  obtain ⟨s,u,eq⟩ := cr_stage_cover_l hZFC h p
  subst p
  refine ⟨s,?_⟩
  induction u using Quotient.inductionOn with
  | h r =>
    let g := h.low_generic_l hZFC s
    let O := ct_order_l Z s.carrier s.order
    let V := extension_l M Z s.conditions s.relation s.conditions (fun a => M.mem a s.conditions ∧ G a)
    let hV := preserves_zf_l O Z g
    obtain ⟨B,prod⟩ := ZF.exists_cartesianProduct Z I ω ω
    obtain ⟨τ,bound,read⟩ := ct_real_name_l Z r r.generic.1 prod
    obtain ⟨k,hk,fullk,ik⟩ := check_map_l O Z g r.generic
    obtain ⟨y,vy⟩ := name_value_l (R := s.relation) (z := s.conditions)
      (U := fun a => M.mem a s.conditions ∧ G a) (bound.name_l Z r.generic.1)
    have vals := bound.value_l Z O g k hk vy
    have fromStage i j (edge : Rd_entry_d (k i) (k j) y) : M.mem i ω ∧ M.mem j ω ∧ Rd_entry_d (e i) (e j) x := by
      obtain ⟨v,hv,hy⟩ := edge
      obtain ⟨d,t,c,_,ct,tc,gc,rfl⟩ := (vals v).mp hy
      obtain ⟨v,pair,vt⟩ := tc
      obtain ⟨u,w,d',t',c',hu,hw,du,dt',_,pair',dec⟩ := (read v).mp vt
      obtain ⟨et,ec⟩ := kpair_injective_l M pair pair'
      subst t' c'
      obtain ⟨i',j',dij,ei,ej⟩ := image_kpair_pull_l (ZF.modelsKP Z) hV.1 k ik fullk hv
      cases ik ei
      cases ik ej
      have ed' : d' = d := by
        have pcheck : Qval_d M s.conditions s.relation s.conditions
            (fun a => M.mem a s.conditions ∧ G a) t (k d') := hk d' t dt'
        exact ik (qval_unique_l pcheck (hk d t ct))
      subst d'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M du dij
      exact ⟨hu,hw,(cr_rank_coordinate_l hZFC h hE e inj full lim above quot ib tb td rel s r px _ _ hu hw).mpr ⟨c,gc,dec⟩⟩
    have toStage i j (hi : M.mem i ω) (hj : M.mem j ω) (edge : Rd_entry_d (e i) (e j) x) :
        Rd_entry_d (k i) (k j) y := by
      obtain ⟨c,gc,dec⟩ := (cr_rank_coordinate_l hZFC h hE e inj full lim above quot ib tb td rel s r px i j hi hj).mp edge
      obtain ⟨d,dp⟩ := (I).total i j
      have hd := (prod d).mpr ⟨i,hi,j,hj,dp⟩
      obtain ⟨t,ct,_,_⟩ := zf_check_l M Z r.generic.1 d
      obtain ⟨v,vt⟩ := (I).total t c
      have mem := (read v).mpr ⟨i,j,d,t,c,hi,hj,dp,ct,gc.1,vt,dec⟩
      exact ⟨k d,image_kpair_l k fullk dp,(vals _).mpr ⟨d,t,c,hd,ct,⟨v,vt,mem⟩,gc,rfl⟩⟩
    have fy : Fn0_d (k ω) (k ω) y := by
      refine ⟨?_,?_,?_⟩
      · intro v hv
        obtain ⟨d,_,_,hd,_,_,_,rfl⟩ := (vals v).mp hv
        obtain ⟨i,hi,j,hj,dp⟩ := (prod d).mp hd
        exact ⟨k i,(image_member_l k ik fullk).mpr hi,k j,(image_member_l k ik fullk).mpr hj,image_kpair_l k fullk dp⟩
      · intro i hi
        obtain ⟨a,ha,rfl⟩ := (fullk ω i).mp hi
        obtain ⟨v,hv,av⟩ := fn.2.1 (e a) ((image_member_l e inj full).mpr ha)
        obtain ⟨b,hb,rfl⟩ := (full ω v).mp hv
        exact ⟨k b,(image_member_l k ik fullk).mpr hb,toStage a b ha hb av⟩
      · intro i hi j hj k' hk' ij ik'
        obtain ⟨a,ha,rfl⟩ := (fullk ω i).mp hi
        obtain ⟨b,hb,rfl⟩ := (fullk ω j).mp hj
        obtain ⟨c,hc,rfl⟩ := (fullk ω k').mp hk'
        exact congrArg k (inj (fn.2.2 _ ((image_member_l e inj full).mpr ha) _ ((image_member_l e inj full).mpr hb)
          _ ((image_member_l e inj full).mpr hc) (fromStage a b ij).2.2 (fromStage a c ik').2.2))
    refine ⟨τ,k,y,vy,fun a => (gval_check_map_l O Z g r.generic k hk a (k a)).mpr rfl,fy,fun i j => ⟨?_,?_⟩⟩
    · intro ij
      obtain ⟨a,ha,rfl⟩ := (full ω i).mp (fn.bound_l ij).1
      obtain ⟨b,hb,rfl⟩ := (full ω j).mp (fn.bound_l ij).2
      exact ⟨a,b,rfl,rfl,toStage a b ha hb ij⟩
    · rintro ⟨a,b,rfl,rfl,ab⟩
      exact (fromStage a b ab).2.2

end YesMetaZFC.SetTheory.Stationary

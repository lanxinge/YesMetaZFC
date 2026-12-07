import YesMetaZFC.SetTheory.Stationary.CountableRankOmega
import YesMetaZFC.SetTheory.Stationary.FullTowerValue
import YesMetaZFC.Model.Forcing.Functions.CheckCompare
import YesMetaZFC.Model.Forcing.Functions.ValueIsomorphism

section _merged_0_CountableRealDecisions
/-! # 低塔代表的实数逐坐标决定 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}}

noncomputable def Ct_real_dec_d {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) {G : M.Domain → Prop}
    (r : Ft_rep_m I G) (i j c : M.Domain) : Prop :=
  Ft_le_d (M := M) c r.condition ∧ ∀ z, M.mem z c → ∃ x, Ft_eval_d I r z x ∧ Rd_entry_d i j x

section
variable (z : M.Models ZF)

set_predicate ct_real_dec_native_d / ct_real_dec_m (a U f i j c) in M using z, z.1, (ZF.modelsKP z), (kp_pair_l (ZF.modelsKP z)) satisfies ct_real_dec_native_sat_l :=
  ⟪Ft_le_d(c, a) ∧ (∀ z ∈ c, ∃ x,
    ft_eval_sat_l(U, f, z, x) ∧ rd_entry0_sat_l(i, j, x))⟫

end

theorem ct_real_dec_sat_l (z : M.Models ZF) {G : M.Domain → Prop} {d} (σ : Env M d)
    (a U f i j c : Term d) (r : Ft_rep_m (kp_pair_l (ZF.modelsKP z)) G)
    (ha : a.eval σ = r.condition) (hU : U.eval σ = r.support) (hf : f.eval σ = r.graph) :
    Formula.satisfies σ (ct_real_dec_m a U f i j c) ↔ Ct_real_dec_d (kp_pair_l (ZF.modelsKP z)) r (i.eval σ) (j.eval σ) (c.eval σ) := by
  simp only [ct_real_dec_m,Ct_real_dec_d,Ft_eval_d,Formula.satisfies_conj_iff,ft_le_sat_l,
    Formula.satisfies_forallMem_iff,Formula.satisfies_exists_iff,ft_eval_sat_l (kp_pair_l (ZF.modelsKP z)),
    rd_entry0_sat_l z.1,Definitional.Term.eval_weaken,ha,hU,hf]
  rfl

variable (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local_alias "N" => cr_structure_l hZFC h
local_alias "N₁" => ft_structure_l (ZFC.models_zf_l hZFC) h.order h.generic
local_alias "k" => cr_to_high_l (ZFC.models_zf_l hZFC) h.order h.generic ω η
local_alias "NZ" => ZFC.models_zf_l (cr_models_zfc_l hZFC h)

/-- 坍塌中一条实数边成立，当且仅当某个低塔泛型加强逐点见证该边。 -/
theorem cr_rank_coordinate_l (hE : E.Models ZF)
    (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ x y, E.mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y)
    (lim : M.IsLimitOrdinal m) (above : M.mem ω m)
    {A q C S j D F : E.Domain} (quot : Fe_quotient_d Z (G := G) e W A q C S)
    {b : (N).Domain} (ib : Cr_image_d hZFC h W b) (tb : (N).TransitiveSet b)
    (td : E.TransitiveSet D) (rel : Cr_rank_iso_d hZFC h e q j F D b)
    (s : Cr_stage_m Z ω η) (r : Ft_rep_m I (fun a => M.mem a s.conditions ∧ G a))
    {x : E.Domain} (rx : Cr_rank_copy_d hZFC h e q j F
      (cr_stage_map_l hZFC h s (ft_class_l Z s.order (h.low_generic_l hZFC s) r)) x) :
    ∀ i j, M.mem i ω → M.mem j ω → (Rd_entry_d (e i) (e j) x ↔
      ∃ a, (M.mem a s.conditions ∧ G a) ∧ Ct_real_dec_d I r i j a) := by
  let g := h.low_generic_l hZFC s
  let p := cr_stage_map_l hZFC h s (ft_class_l Z s.order g r)
  have fix := cr_rank_omega_point_l hZFC h hE e inj full lim above quot ib tb td rel
  let nb : Nonempty {p // (N).mem p b} := ⟨⟨p,(rel.left _).mpr ⟨_,rx⟩⟩⟩
  let nd : Nonempty {x // E.mem x D} := ⟨⟨x,(rel.right _).mpr ⟨_,rx⟩⟩⟩
  intro i j hi hj
  obtain_dep ⟨r₀,h₀,c₀⟩ := ft_const_on_rep_l Z (G := fun a => M.mem a s.conditions ∧ G a) r.generic r.union i
  obtain_dep ⟨r₁,h₁,c₁⟩ := ft_const_on_rep_l Z (G := fun a => M.mem a s.conditions ∧ G a) r.generic r.union j
  let p₀ := cr_stage_map_l hZFC h s (ft_class_l Z s.order g r₀)
  let p₁ := cr_stage_map_l hZFC h s (ft_class_l Z s.order g r₁)
  have image (i : M.Domain) (t : Ft_rep_m I (fun a => M.mem a s.conditions ∧ G a)) (c : Ft_const_d I i t) :
      Cr_image_d hZFC h i (cr_stage_map_l hZFC h s (ft_class_l Z s.order g t)) := by
    change Ft_image_d Z h.order h.generic i ((k) _)
    rw [cr_stage_high_l]
    exact ct_factor_image_l Z s.order g h.order h.generic ⟨t,c,rfl⟩
  let φ : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
  have cl : φ.FreeClosed := rd_entry0_m_freeClosed _ _ _ rfl rfl rfl
  let σ : Env (N) 3 := ⟨Fin.cases p₀ (Fin.cases p₁ (fun _ => p)),fun _ => p⟩
  let τ : Env E 3 := ⟨Fin.cases (e i) (Fin.cases (e j) (fun _ => x)),fun _ => x⟩
  let ν : Env (N₁) 3 := ⟨fun i => (k) (σ.bound i),fun _ => (k) p⟩
  let v : Fin 3 → Ft_rep_m I (fun a => M.mem a s.conditions ∧ G a) := Fin.cases r₀ (Fin.cases r₁ (fun _ => r))
  let u : Formula 0 3 := source_core_l φ
  have hcl : u.FreeClosed := source_core_closed_l φ cl
  have values i : ν.bound i = ft_class_l Z h.order h.generic (ct_factor_rep_l Z (v i)) := by
    refine Fin.cases ?_ (Fin.cases ?_ (fun _ => ?_)) i
    · exact cr_stage_high_l hZFC h s (ft_class_l Z s.order g r₀)
    · exact cr_stage_high_l hZFC h s (ft_class_l Z s.order g r₁)
    · exact cr_stage_high_l hZFC h s (ft_class_l Z s.order g r)
  have move := (rel.delta_l hZFC h tb td nb nd φ cl (rd_entry0_delta_l ..) σ τ
    (Fin.cases (fix i p₀ hi (image i r₀ c₀)) (Fin.cases (fix j p₁ hj (image j r₁ c₁)) (fun _ => rx)))).symm
  have holds := (ft_los_l hZFC h.omega h.rank (Ft_carrier_d.refines_l _ h.carrier) h.order h.generic u hcl
      (fun i => ct_factor_rep_l Z (v i)) ν values ω).trans
    (ct_factor_holds_l Z s.order g h.order h.generic h.omega s.rank s.carrier h.carrier u hcl v ω).symm
  refine ((rd_entry0_sat_l hE.1 τ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    (move.trans ((cr_project_elementary_l hZFC h φ cl σ ν (fun _ => rfl)).symm.trans
      ((source_core_sat_l φ ν).symm.trans holds)))).trans ?_
  constructor
  · rintro ⟨a,ga,hc,truth⟩
    refine ⟨a,ga,hc 2,fun z hz => ?_⟩
    obtain_dep ⟨y,hy,read⟩ := truth z hz
    have e₀ := r₀.eval_unique_l I Z.1 (hy 0) (c₀.eval_l Z (hc 0) hz)
    have e₁ := r₁.eval_unique_l I Z.1 (hy 1) (c₁.eval_l Z (hc 1) hz)
    let ξ : Env M 3 := ⟨y,fun _ => ω⟩
    have edge := (rd_entry0_sat_l Z.1 ξ (.bound 0) (.bound 1) (.bound 2)).mp ((source_core_sat_l φ ξ).mp read)
    exact ⟨y 2,hy 2,e₀ ▸ e₁ ▸ edge⟩
  · rintro ⟨a,ga,ha,truth⟩
    have ha₀ : Ft_le_d (M := M) a r₀.condition := h₀.symm ▸ ha
    have ha₁ : Ft_le_d (M := M) a r₁.condition := h₁.symm ▸ ha
    refine ⟨a,ga,Fin.cases ha₀ (Fin.cases ha₁ (fun _ => ha)),fun z hz => ?_⟩
    obtain_dep ⟨y,hy,edge⟩ := truth z hz
    let w : Fin 3 → M.Domain := Fin.cases i (Fin.cases j (fun _ => y))
    let ξ : Env M 3 := ⟨w,fun _ => ω⟩
    exact ⟨w,Fin.cases (c₀.eval_l Z ha₀ hz) (Fin.cases (c₁.eval_l Z ha₁ hz) (fun _ => hy)),
      (source_core_sat_l φ ξ).mpr ((rd_entry0_sat_l Z.1 ξ (.bound 0) (.bound 1) (.bound 2)).mpr edge)⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_0_CountableRealDecisions

section _merged_1_CountableRealNames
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
  obtain_dep ⟨a,ca,_,_⟩ := zf_check_l M z br D
  obtain_dep ⟨S,hS⟩ := entry_domain_l M z a
  obtain_dep ⟨U,hU⟩ := ZF.exists_cartesianProduct z I S Q
  let σ : Env M 5 := ⟨fun i => [r.condition,r.support,r.graph,ω,Q].get i,fun _ => r.condition⟩
  let a₀ : Term 6 := .bound 1
  let X₀ : Term 6 := .bound 2
  let f₀ : Term 6 := .bound 3
  let w : Term 6 := .bound 4
  let B : Term 6 := .bound 5
  let v : Term 6 := .newest
  let φ : UnarySchema 5 := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,w,B,v,a₀,X₀,f₀]] set[6] ⟪∃ i j d t c,
      i ∈ ⌜w⌝ₛ ∧ j ∈ ⌜w⌝ₛ ∧ ⌜kpair0_m⌝ₚ(d,i,j) ∧ ⌜check_m⌝ₚ(⌜a₀⌝ₛ,d,t) ∧
      c ∈ ⌜B⌝ₛ ∧ ⌜kpair0_m⌝ₚ(⌜v⌝ₛ,t,c) ∧ ⌜ct_real_dec_m⌝ₚ(⌜a₀⌝ₛ,⌜X₀⌝ₛ,⌜f₀⌝ₛ,i,j,c)⟫ }
  have sat v : φ.denote σ v ↔ ∃ i j d t c,
      M.mem i ω ∧ M.mem j ω ∧ KPair_d M d i j ∧ Check_d M r.condition d t ∧
        M.mem c Q ∧ KPair_d M v t c ∧ Ct_real_dec_d I r i j c := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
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
    obtain_dep ⟨i,j,d,t,c,hi,hj,dt,ct,hc,pair,_⟩ := h
    have hd := (product d).mpr ⟨i,hi,j,hj,dt⟩
    obtain_dep ⟨p,hp⟩ := I.total t r.condition
    have pa := (check_mem_l M z.1 (check_ind_l M z) ca p).mpr ⟨d,t,hd,ct,hp⟩
    exact (hU v).mpr ⟨t,(hS t).mpr ⟨r.condition,p,hp,pa⟩,c,hc,pair⟩
  refine ⟨τ,fun v hv => ?_,reads⟩
  obtain_dep ⟨i,j,d,t,c,hi,hj,dt,ct,hc,pair,_⟩ := (reads v).mp hv
  exact_pack ⟨t,c,d,pair,hc,(product d).mpr ⟨i,hi,j,hj,dt⟩,ct⟩

variable (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local_alias "N" => cr_structure_l hZFC h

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
  obtain_dep ⟨s,u,eq⟩ := cr_stage_cover_l hZFC h p
  subst p
  refine ⟨s,?_⟩
  induction u using Quotient.inductionOn with
  | h r =>
    let g := h.low_generic_l hZFC s
    let O := ct_order_l Z s.carrier s.order
    let V := extension_l M Z s.conditions s.relation s.conditions (fun a => M.mem a s.conditions ∧ G a)
    let hV := preserves_zf_l O Z g
    obtain_dep ⟨B,prod⟩ := ZF.exists_cartesianProduct Z I ω ω
    obtain_dep ⟨τ,bound,read⟩ := ct_real_name_l Z r r.generic.1 prod
    obtain_dep ⟨k,hk,fullk,ik⟩ := check_map_l O Z g r.generic
    obtain_dep ⟨y,vy⟩ := name_value_l (R := s.relation) (z := s.conditions)
      (U := fun a => M.mem a s.conditions ∧ G a) (bound.name_l Z r.generic.1)
    have vals := bound.value_l Z O g k hk vy
    have fromStage i j (edge : Rd_entry_d (k i) (k j) y) : M.mem i ω ∧ M.mem j ω ∧ Rd_entry_d (e i) (e j) x := by
      obtain_dep ⟨v,hv,hy⟩ := edge
      obtain_dep ⟨d,t,c,_,ct,tc,gc,rfl⟩ := (vals v).mp hy
      obtain_dep ⟨v,pair,vt⟩ := tc
      obtain_dep ⟨u,w,d',t',c',hu,hw,du,dt',_,pair',dec⟩ := (read v).mp vt
      obtain_dep ⟨et,ec⟩ := kpair_injective_l M pair pair'
      subst t' c'
      obtain_dep ⟨i',j',dij,ei,ej⟩ := image_kpair_pull_l (ZF.modelsKP Z) hV.1 k ik fullk hv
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
      obtain_dep ⟨c,gc,dec⟩ := (cr_rank_coordinate_l hZFC h hE e inj full lim above quot ib tb td rel s r px i j hi hj).mp edge
      obtain_dep ⟨d,dp⟩ := (I).total i j
      have hd := (prod d).mpr ⟨i,hi,j,hj,dp⟩
      obtain_dep ⟨t,ct,_,_⟩ := zf_check_l M Z r.generic.1 d
      obtain_dep ⟨v,vt⟩ := (I).total t c
      have mem := (read v).mpr ⟨i,j,d,t,c,hi,hj,dp,ct,gc.1,vt,dec⟩
      exact ⟨k d,image_kpair_l k fullk dp,(vals _).mpr ⟨d,t,c,hd,ct,⟨v,vt,mem⟩,gc,rfl⟩⟩
    have fy : Fn0_d (k ω) (k ω) y := by
      refine ⟨?_,?_,?_⟩
      · intro v hv
        obtain_dep ⟨d,_,_,hd,_,_,_,rfl⟩ := (vals v).mp hv
        obtain_dep ⟨i,hi,j,hj,dp⟩ := (prod d).mp hd
        exact ⟨k i,(image_member_l k ik fullk).mpr hi,k j,(image_member_l k ik fullk).mpr hj,image_kpair_l k fullk dp⟩
      · intro i hi
        obtain ⟨a,ha,rfl⟩ := (fullk ω i).mp hi
        obtain_dep ⟨v,hv,av⟩ := fn.2.1 (e a) ((image_member_l e inj full).mpr ha)
        obtain ⟨b,hb,rfl⟩ := (full ω v).mp hv
        exact ⟨k b,(image_member_l k ik fullk).mpr hb,toStage a b ha hb av⟩
      · intro i hi j hj k' hk' ij ik'
        obtain ⟨a,ha,rfl⟩ := (fullk ω i).mp hi
        obtain ⟨b,hb,rfl⟩ := (fullk ω j).mp hj
        obtain ⟨c,hc,rfl⟩ := (fullk ω k').mp hk'
        exact congrArg k (inj (fn.2.2 _ ((image_member_l e inj full).mpr ha) _ ((image_member_l e inj full).mpr hb)
          _ ((image_member_l e inj full).mpr hc) (fromStage a b ij).2.2 (fromStage a c ik').2.2))
    refine_pack ⟨τ,k,y,vy,fun a => (gval_check_map_l O Z g r.generic k hk a (k a)).mpr rfl,fy,fun i j => ⟨?_,?_⟩⟩
    · intro ij
      obtain ⟨a,ha,rfl⟩ := (full ω i).mp (fn.bound_l ij).1
      obtain ⟨b,hb,rfl⟩ := (full ω j).mp (fn.bound_l ij).2
      exact ⟨a,b,rfl,rfl,toStage a b ha hb ij⟩
    · rintro ⟨a,b,rfl,rfl,ab⟩
      exact (fromStage a b ab).2.2

end YesMetaZFC.SetTheory.Stationary
end _merged_1_CountableRealNames

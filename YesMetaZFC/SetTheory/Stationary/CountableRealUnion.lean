import YesMetaZFC.SetTheory.Stationary.CountableStageSubsets
import YesMetaZFC.SetTheory.Stationary.CountableGroundIdentity
import YesMetaZFC.SetTheory.Stationary.CountableRealNames
import YesMetaZFC.SetTheory.Stationary.CountableLimitReals
import YesMetaZFC.Model.SetTheory.Source.Theory

/-! # 直极限的实数恰为真实低塔扩张的实数并 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}}

variable (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local notation "N" => cr_structure_l hZFC h
local notation "I₁" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (cr_models_zfc_l hZFC h)))

/-- 在后继低塔覆盖的窗口中，原强迫扩张的每条实数图由同一个坍塌直接求值。 -/
theorem cr_rank_stage_real_l (hE : E.Models ZF)
    (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (lim : M.IsLimitOrdinal m)
    (inc : ∀ i j δ ε, M.SuccessorOf j i → Rd_entry_d i δ η → Rd_entry_d j ε η → M.mem δ ε)
    {A q C S j D F : E.Domain} (quot : Fe_quotient_d Z (G := G) e W A q C S)
    {b μ : (N).Domain} (ib : Cr_image_d hZFC h W b) (rank : V_d I₁ μ b)
    (nb : Nonempty {p // (N).mem p b}) (model : (rt_model_l b nb).Models ZFC)
    (td : E.TransitiveSet D) (rel : Cr_rank_iso_d hZFC h e q j F D b)
    (nd : Nonempty {x // E.mem x D}) (modelD : (rt_model_l D nd).Models ZFC)
    (s : Cr_stage_m Z ω η)
    (j₀ : M.Domain → (extension_l M Z s.conditions s.relation s.conditions (fun a => M.mem a s.conditions ∧ G a)).Domain)
    (ground : ∀ a, Gval_d M s.conditions s.relation s.conditions (fun a => M.mem a s.conditions ∧ G a) a (j₀ a))
    {y : (extension_l M Z s.conditions s.relation s.conditions (fun a => M.mem a s.conditions ∧ G a)).Domain}
    (fy : Fn0_d (j₀ ω) (j₀ ω) y) :
    ∃ x, E.mem x D ∧ Fn0_d (e ω) (e ω) x ∧ Fn_read_d e j₀ y x := by
  let k := ZF.modelsKP Z
  let g := h.low_generic_l hZFC s
  let O := ct_order_l Z s.carrier s.order
  let V := extension_l M Z s.conditions s.relation s.conditions (fun a => M.mem a s.conditions ∧ G a)
  let zV := preserves_zf_l O Z g
  obtain ⟨c,hc⟩ := g.inhabited
  obtain ⟨l,lc,lf,li⟩ := check_map_l O Z g hc
  have eq : l = j₀ := funext fun a =>
    (gval_check_map_l O Z g hc l lc a (j₀ a)).mp (ground a)
  subst j₀
  have hi := h.heights.input_mem_of_pairMember s.edge
  obtain ⟨i,si,hi⟩ := h.omega.1.2 s.index hi
  obtain ⟨t,et⟩ := h.stage_l hZFC i hi
  have ht := inc s.index t.index s.height t.height (et.symm ▸ si) s.edge t.edge
  obtain ⟨w,_,hw,hwδ,regular,_,_,_⟩ := h.woodin _ _ t.edge
  have ew := Z.1.eq_of_same_members _ _ (fun n => ⟨hw.2 ω h.omega.1 n,h.omega.2 w hw.1 n⟩)
  have wV := ZF.v_ordinal_mem_l I Z t.rank (ew ▸ hwδ)
  have sV := ZF.v_mem_l I Z s.rank t.rank ht
  have QV := v_subset_mem_l I t.rank sV (fun a ha => ((s.carrier a).mp ha).1.1)
  obtain ⟨B,prod⟩ := ZF.exists_cartesianProduct Z I ω ω
  have BV := ZF.v_product_mem_l I Z t.rank regular.isLimitOrdinal wV wV prod
  obtain ⟨P₀,pp⟩ := ZF.exists_cartesianProduct Z I B s.conditions
  have P₀V := ZF.v_product_mem_l I Z t.rank regular.isLimitOrdinal BV QV pp
  obtain ⟨T₀,pool⟩ := ck_pool_exists_l Z hc.1 B
  obtain ⟨β,cb,_,_⟩ := zf_check_l M Z hc.1 B
  have pr := image_product_l (hEN := zV.1) (hPN := KP.exists_pair (ZF.modelsKP zV)) l li lf prod
  have sub : V.MemberSubset y (l B) := fun v hv => by
    obtain ⟨a,ha,b,hb,pair⟩ := fy.1 v hv
    exact (pr v).mpr ⟨a,ha,b,hb,pair⟩
  obtain ⟨τ',hτ,vy⟩ := pool.represent_l Z O hc.1 cb g (lc B β cb) sub
  obtain ⟨F₀,subF,readF⟩ := ct_name_accept_l Z (b := c) (τ := τ') pp
  have FV := v_subset_mem_l I t.rank P₀V subF
  have readY d (hd : M.mem d B) : V.mem (l d) y ↔
      ∃ p, M.mem p s.conditions ∧ G p ∧ Rd_entry_d d p F₀ := by
    refine (((pool τ').mp hτ).value_l Z O g l lc vy (l d)).trans ⟨?_,?_⟩
    · rintro ⟨v,t,p,_,ct,tp,hp,eq⟩
      cases li eq
      exact ⟨p,hp.1,hp.2,(readF d p).mpr ⟨hd,hp.1,t,ct,tp⟩⟩
    · rintro ⟨p,hp,gp,edge⟩
      obtain ⟨_,_,t,ct,tp⟩ := (readF d p).mp edge
      exact ⟨d,t,p,hd,ct,tp,⟨hp,gp⟩,rfl⟩
  -- 在稍高低塔内为实数坐标、接受表和原塔条件找同一个传递窗口。
  let alg := sc_v_algebra_l hZFC regular.isLimitOrdinal t.rank
  obtain ⟨Y,hY,pY⟩ := alg.pair B F₀ BV FV
  obtain ⟨Z₀,hZ₀,pZ₀⟩ := alg.insert_l hY QV
  obtain ⟨T,tc⟩ := ZF.tc_exists_l I Z Z₀
  obtain ⟨γ,V₀,hγ,r₀,zV₀⟩ := (ZF.v_unfold_l I Z t.rank Z₀).mp hZ₀
  obtain ⟨ε,hε,hγε⟩ := regular.isLimitOrdinal.2.2 γ hγ
  obtain ⟨V₁,r₁⟩ := ZF.v_exists_l I Z (regular.isLimitOrdinal.1.mem hε)
  have zv := (ZF.v_unfold_l I Z r₁ Z₀).mpr ⟨γ,V₀,hγε,r₀,zV₀⟩
  have hT := v_subset_mem_l I t.rank (ZF.v_mem_l I Z r₁ t.rank hε) (tc.2.2 V₁ (v_transitive_l I r₁) zv)
  have inT {v} (hv : M.mem v Z₀) := tc.1 Z₀ tc.2.1 v hv
  have BT := inT ((pZ₀ B).mpr (Or.inl ((pY B).mpr (Or.inl rfl))))
  have FT := inT ((pZ₀ F₀).mpr (Or.inl ((pY F₀).mpr (Or.inr rfl))))
  have QT := inT ((pZ₀ s.conditions).mpr (Or.inr rfl))
  have δm := lim.1.transitive ρ h.below s.height (h.bound _ _ s.edge)
  have incl : M.MemberSubset s.conditions P := by
    intro a ha
    obtain ⟨⟨aV,data⟩,_⟩ := (s.carrier a).mp ha
    exact (h.carrier a).mpr ⟨ZF.v_mono_l I Z s.rank h.rank (lim.1.transitive s.height δm) a aV,data⟩
  obtain ⟨cover,H,hH,readH⟩ := cr_rank_ground_generic_l hZFC h hE e inj full lim quot ib rank nb model td rel
    t hT tc.1 QT incl
  let B₀ : (rt_model_l D nd).Domain := ⟨e B,cover _ ((image_member_l e inj full).mpr BT)⟩
  let F₁ : (rt_model_l D nd).Domain := ⟨e F₀,cover _ ((image_member_l e inj full).mpr FT)⟩
  let H₁ : (rt_model_l D nd).Domain := ⟨H,hH⟩
  let σ : Env (rt_model_l D nd) 2 := ⟨Fin.cases H₁ (fun _ => F₁),fun _ => H₁⟩
  let χ : UnarySchema 2 := { code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3)) }
  obtain ⟨v,hv⟩ := ZF.separation_exists_d (ZFC.models_zf_l modelD) χ σ B₀
  have value x : E.mem x v.val ↔ E.mem x (e B) ∧ ∃ c, E.mem c H ∧ Rd_entry_d x c (e F₀) := by
    have xa (hx : E.mem x D) := (hv ⟨x,hx⟩).trans (and_congr_right fun _ => by
      apply (UnarySchema.read_open _ _ σ ⟨x,hx⟩).trans
      apply (rt_model_delta_l td nd (.existsMem _ (rd_entry0_delta_l ..)) (σ.push ⟨x,hx⟩)).trans
      simp only [Formula.satisfies_existsMem_iff,rd_entry0_sat_l hE.1]
      rfl)
    exact ⟨fun hx => (xa (td v.val v.property x hx)).mp hx,
      fun hx => (xa (td (e B) B₀.property x hx.1)).mpr hx⟩
  have accepts d (hd : M.mem d B) : E.mem (e d) v.val ↔ V.mem (l d) y := by
    apply (value (e d)).trans
    constructor
    · rintro ⟨_,c,hc,dc⟩
      obtain ⟨p,hp,gp,rfl⟩ := (readH c).mp hc
      exact (readY d hd).mpr ⟨p,hp,gp,(image_entry_iff_l e inj full (KP.exists_pair k) hE.1 ..).mpr dc⟩
    · intro hy
      obtain ⟨p,hp,gp,dp⟩ := (readY d hd).mp hy
      exact ⟨(image_member_l e inj full).mpr hd,e p,(readH _).mpr ⟨p,hp,gp,rfl⟩,
        (image_entry_iff_l e inj full (KP.exists_pair k) hE.1 ..).mp dp⟩
  have edge i j (hi : M.mem i ω) (hj : M.mem j ω) : Rd_entry_d (e i) (e j) v.val ↔ Rd_entry_d (l i) (l j) y := by
    constructor
    · rintro ⟨z,pair,zv⟩
      obtain ⟨d,hd,rfl⟩ := (full B z).mp ((value z).mp zv).1
      have dp := (image_kpair_iff_l k hE.1 e inj full).mpr pair
      exact ⟨l d,image_kpair_l l lf dp,(accepts d hd).mp zv⟩
    · rintro ⟨p,pair,py⟩
      obtain ⟨d,dp⟩ := (I).total i j
      have hd := (prod d).mpr ⟨i,hi,j,hj,dp⟩
      have yy : V.mem (l d) y := kpair_unique_l V zV.1 pair (image_kpair_l l lf dp) ▸ py
      exact ⟨e d,image_kpair_l e full dp,(accepts d hd).mpr yy⟩
  have fn : Fn0_d (e ω) (e ω) v.val := by
    refine ⟨?_,?_,?_⟩
    · intro z hz
      obtain ⟨d,hd,rfl⟩ := (full B z).mp ((value z).mp hz).1
      obtain ⟨i,hi,j,hj,pair⟩ := (prod d).mp hd
      exact ⟨e i,(image_member_l e inj full).mpr hi,e j,(image_member_l e inj full).mpr hj,image_kpair_l e full pair⟩
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := (full ω a).mp ha
      obtain ⟨b,hb,ib⟩ := fy.2.1 (l i) ((image_member_l l li lf).mpr hi)
      obtain ⟨j,hj,rfl⟩ := (lf ω b).mp hb
      exact ⟨e j,(image_member_l e inj full).mpr hj,(edge i j hi hj).mpr ib⟩
    · intro a ha b hb c hc ab ac
      obtain ⟨i,hi,rfl⟩ := (full ω a).mp ha
      obtain ⟨j,hj,rfl⟩ := (full ω b).mp hb
      obtain ⟨p,hp,rfl⟩ := (full ω c).mp hc
      have mem t (ht : M.mem t ω) := (image_member_l l li lf).mpr ht
      exact congrArg e (li (fy.2.2 _ (mem i hi) _ (mem j hj) _ (mem p hp)
        ((edge i j hi hj).mp ab) ((edge i p hi hp).mp ac)))
  refine ⟨v.val,v.property,fn,fun a b => ⟨?_,?_⟩⟩
  · intro ab
    obtain ⟨i,hi,rfl⟩ := (full ω a).mp (fn.bound_l ab).1
    obtain ⟨j,hj,rfl⟩ := (full ω b).mp (fn.bound_l ab).2
    exact ⟨i,j,rfl,rfl,(edge i j hi hj).mp ab⟩
  · rintro ⟨i,j,rfl,rfl,ij⟩
    exact (edge i j ((image_member_l l li lf).mp (fy.bound_l ij).1)
      ((image_member_l l li lf).mp (fy.bound_l ij).2)).mpr ij

/-- 左边为真实坍塌实数集，右边使用原低塔强迫扩张内的实际实数和完整图方程。 -/
theorem cr_rank_real_union_l (hE : E.Models ZF)
    (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (inc : ∀ i j δ ε, M.SuccessorOf j i → Rd_entry_d i δ η → Rd_entry_d j ε η → M.mem δ ε)
    (above : M.mem ω m) (regular : M.IsRegularCardinal I m) (strong : M.IsStrongLimitCardinal I m)
    {A q C S j D F : E.Domain} (quot : Fe_quotient_d Z (G := G) e W A q C S)
    {b : (N).Domain} (ib : Cr_image_d hZFC h W b) (td : E.TransitiveSet D)
    (rel : Cr_rank_iso_d hZFC h e q j F D b)
    (nd : Nonempty {x // E.mem x D}) (modelD : (rt_model_l D nd).Models ZFC) :
    ∃ A, (∀ x, E.mem x A ↔ E.mem x D ∧ Fn0_d (e ω) (e ω) x) ∧
      ∀ x, E.mem x A ↔ Fn0_d (e ω) (e ω) x ∧ ∃ s : Cr_stage_m Z ω η, ∃ τ,
        Fn_value_d Z e s.conditions s.relation s.conditions ω τ (fun a => M.mem a s.conditions ∧ G a) x := by
  obtain ⟨A,w,r,iw,_,_,_,reals,read⟩ := cr_rank_reals_l hZFC h hE e inj full above regular strong ib td rel nd modelD
  obtain ⟨μ,it⟩ := cr_image_total_l hZFC h m
  obtain ⟨rank,tb,nb,model⟩ := cr_rank_model_l hZFC h iw it ib above regular strong
  refine ⟨A,reals,fun x => ⟨?_,?_⟩⟩
  · intro hx
    have fn := ((reals x).mp hx).2
    obtain ⟨p,_,px⟩ := (read x).mp hx
    exact ⟨fn,cr_rank_real_forward_l hZFC h hE e inj full regular.isLimitOrdinal above quot ib tb td rel px fn⟩
  · rintro ⟨fn,s,τ,named⟩
    obtain ⟨l,y,_,ground,fy,get⟩ := named
    obtain ⟨v,hv,vfn,vget⟩ := cr_rank_stage_real_l hZFC h hE e inj full regular.isLimitOrdinal inc quot ib rank nb model
      td rel nd modelD s l ground fy
    let k := ZF.modelsKP hE
    have eq := vget.unique_l k get (fn0_function_l k vfn).1.1 (fn0_function_l k fn).1.1
    exact (reals x).mpr ⟨eq ▸ hv,fn⟩

end YesMetaZFC.SetTheory.Stationary

import YesMetaZFC.SetTheory.Stationary.CountableRankTrace
import YesMetaZFC.SetTheory.InnerModel.Relative.TransitiveRecognition

section _merged_0_CountableLimitIndiscernibles
/-! # 低塔坍塌中的实际长不可分辨元枚举 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local_alias "N" => cr_structure_l hZFC h
local_alias "NZ" => ZFC.models_zf_l (cr_models_zfc_l hZFC h)
local_alias "I₁" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (cr_models_zfc_l hZFC h)))

private theorem cr_image_subset_l {A B : M.Domain} {p q : (N).Domain}
    (ip : Cr_image_d hZFC h A p) (iq : Cr_image_d hZFC h B q) (sub : M.MemberSubset A B) : (N).MemberSubset p q := by
  let σ : Env M 2 := ⟨Fin.cases A (fun _ => B),fun _ => B⟩
  let τ : Env (N) 2 := ⟨Fin.cases p (fun _ => q),fun _ => q⟩
  exact (Formula.satisfies_subset_iff τ (.bound 0) (.bound 1)).mp
    ((cr_ground_elementary_l hZFC h (Formula.subset (.bound 0) (.bound 1)) (by decide)
      σ τ (Fin.cases ip (fun _ => iq))).mp ((Formula.satisfies_subset_iff σ (.bound 0) (.bound 1)).mpr sub))

/-- 收集序数集和枚举图的全部成员，得到同序型 e(m) 的实际递增枚举。 -/
theorem cr_rank_enumeration_l (hE : E.Models ZF) (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ b y, E.mem y (e b) ↔ ∃ x, M.mem x b ∧ e x = y)
    (meas : Measurable_d I m) {A q C S V f C₀ S₀ j D F : E.Domain}
    (quot : Fe_quotient_d Z (G := G) e W A q C S) (iso : Wc_iso_d C S V f)
    (lo : Wc_iso_d C₀ S₀ D F) (map : E.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hE)) j C₀ C)
    {b t H g : (N).Domain} {B F₀ : M.Domain}
    (ib : Cr_image_d hZFC h W b) (it : Cr_image_d hZFC h m t)
    (rel : Cr_rank_iso_d hZFC h e q j F D b)
    (iH : Cr_image_d hZFC h B H) (ig : Cr_image_d hZFC h F₀ g)
    (sub : M.MemberSubset B m) (fn : M.IsSetFunctionFromTo I F₀ m B)
    (bij : (N).IsSetBijectionFromTo I₁ g t H) (inc : (N).IsIncreasingOrdinalSequence I₁ g t) :
    ∃ H' g', E.MemberSubset H' (e m) ∧ E.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP hE)) g' (e m) H' ∧
      (∀ x y z w, E.mem x y → Rd_entry_d x z g' → Rd_entry_d y w g' → E.mem z w) ∧
      (∀ x, E.mem x H' ↔ ∃ p, (N).mem p H ∧ Cr_rank_copy_d hZFC h e q j F p x) ∧
      ∀ x y, Rd_entry_d x y g' ↔ ∃ p r, Cr_rank_copy_d hZFC h e q j F p x ∧
        Cr_rank_copy_d hZFC h e q j F r y ∧ Rd_entry_d p r g := by
  have fj := measurable_fully_jonsson_l hZFC h.omega meas
  have ht := meas.1.1
  have lim := fj.2.2.1.isLimitOrdinal
  obtain_dep ⟨w,iw⟩ := cr_image_total_l hZFC h ω
  obtain_dep ⟨rank,tb,nb,_⟩ := cr_rank_model_l hZFC h iw it ib fj.2.1 fj.2.2.1 fj.2.2.2.1
  have height := cr_rank_height_l hZFC h hE e inj full meas quot iso lo map ib rel
  have bsub := fun x hx => ZF.v_ordinal_mem_l I Z h.rank (sub x hx)
  have fsub : M.MemberSubset F₀ W := by
    intro z hz
    obtain_dep ⟨i,k,pair⟩ := fn.1.1 z hz
    have ik : M.PairMember I i k F₀ := ⟨z,pair,hz⟩
    have hi := fn.input_mem_of_pairMember ik
    have hk := sub k (fn.output_mem_of_pairMember ik)
    have upper : ∃ β, M.mem β m ∧ M.mem i β ∧ M.mem k β := by
      rcases ht.wellOrder.linear.compare i hi k hk with eq | lt | gt
      · obtain_dep ⟨β,hβ,jβ⟩ := lim.2.2 k hk
        exact ⟨β,hβ,(Z.1.eq_of_same_members _ _ eq).symm ▸ jβ,jβ⟩
      · obtain_dep ⟨β,hβ,kβ⟩ := lim.2.2 k hk
        exact ⟨β,hβ,(ht.mem hβ).transitive k kβ i lt,kβ⟩
      · obtain_dep ⟨β,hβ,iβ⟩ := lim.2.2 i hi
        exact ⟨β,hβ,iβ,(ht.mem hβ).transitive i iβ k gt⟩
    obtain_dep ⟨β,hβ,iβ,kβ⟩ := upper
    obtain_dep ⟨Y,rY⟩ := ZF.v_exists_l I Z (ht.mem hβ)
    obtain_dep ⟨Q,prod⟩ := ZF.exists_cartesianProduct Z I Y Y
    have hQ := ZF.v_product_mem_l I Z h.rank lim (ZF.v_mem_l I Z rY h.rank hβ) (ZF.v_mem_l I Z rY h.rank hβ) prod
    exact (v_transitive_l I h.rank) Q hQ z ((prod z).mpr
      ⟨i,ZF.v_ordinal_mem_l I Z rY iβ,k,ZF.v_ordinal_mem_l I Z rY kβ,pair⟩)
  obtain_dep ⟨H',_,readH⟩ := cr_rank_trace_l hZFC h hE e inj full fj.2.1 fj.2.2.1 fj.2.2.2.1 quot lo map rel iH bsub
  obtain_dep ⟨g',_,readG⟩ := cr_rank_trace_l hZFC h hE e inj full fj.2.1 fj.2.2.1 fj.2.2.2.1 quot lo map rel ig fsub
  have subH := cr_image_subset_l hZFC h iH it sub
  have subg := cr_image_subset_l hZFC h ig ib fsub
  have rawOrd := v_ordinal_l I₁ rank
  have on {p x} (px : Cr_rank_copy_d hZFC h e q j F p x) : (N).mem p t ↔ E.mem x (e m) := by
    have o := rel.ordinal_l hZFC h (ZF.modelsKP hE) tb lo.transitive px
    exact ⟨fun ht => (height x).mp ⟨(rel.right _).mpr ⟨_,px⟩,o.mp (rawOrd.mem ht)⟩,
      fun hx => ZF.v_ordinal_height_l NZ rank (o.mpr ((height x).mpr hx).2) ((rel.left _).mpr ⟨_,px⟩)⟩
  have ⟨p₀⟩ := nb
  obtain ⟨x₀,ex⟩ := (rel.left p₀.val).mp p₀.property
  let nd : Nonempty {x // E.mem x D} := ⟨⟨x₀,(rel.right _).mpr ⟨_,ex⟩⟩⟩
  have pair {p r a x y z} (px : Cr_rank_copy_d hZFC h e q j F p x)
      (ry : Cr_rank_copy_d hZFC h e q j F r y) (az : Cr_rank_copy_d hZFC h e q j F a z) :
      KPair_d (N) a p r ↔ KPair_d E z x y := by
    let σ : Env (N) 3 := ⟨Fin.cases p (Fin.cases r (fun _ => a)),fun _ => a⟩
    let τ : Env E 3 := ⟨Fin.cases x (Fin.cases y (fun _ => z)),fun _ => z⟩
    exact (kpair0_sat_l NZ.1 σ (.bound 2) (.bound 0) (.bound 1)).symm.trans
      ((rel.delta_l hZFC h tb lo.transitive nb nd (kpair0_m (.bound 2) (.bound 0) (.bound 1))
        (by decide) (kpair0_delta_l ..) σ τ (Fin.cases px (Fin.cases ry (fun _ => az)))).trans
        (kpair0_sat_l hE.1 τ (.bound 2) (.bound 0) (.bound 1)))
  have reads x y : Rd_entry_d x y g' ↔ ∃ p r, Cr_rank_copy_d hZFC h e q j F p x ∧
      Cr_rank_copy_d hZFC h e q j F r y ∧ Rd_entry_d p r g := by
    constructor
    · rintro ⟨z,hz,zg⟩
      obtain_dep ⟨a,ag,az⟩ := (readG z).mp zg
      have hzD := (rel.right _).mpr ⟨_,az⟩
      have hxy := KPair_d.mem_l E hz lo.transitive hzD
      obtain_dep ⟨p,px⟩ := (rel.right _).mp hxy.1
      obtain_dep ⟨r,ry⟩ := (rel.right _).mp hxy.2
      exact_pack ⟨p,r,px,ry,a,(pair px ry az).mpr hz,ag⟩
    · rintro ⟨p,r,px,ry,a,ha,ag⟩
      obtain_dep ⟨z,az⟩ := (rel.left _).mp (subg _ ag)
      exact ⟨z,(pair px ry az).mp ha,(readG z).mpr ⟨a,ag,az⟩⟩
  let J := kp_pair_l (ZF.modelsKP hE)
  have fn' : Fn0_d (e m) H' g' := by
    refine ⟨?_,?_,?_⟩
    · intro z zg
      obtain_dep ⟨a,ag,az⟩ := (readG z).mp zg
      obtain_dep ⟨p,r,pr⟩ := bij.1.1.1.1 a ag
      have edge : Rd_entry_d p r g := ⟨a,pr,ag⟩
      have pt := bij.1.1.input_mem_of_pairMember edge
      have rH := bij.1.1.output_mem_of_pairMember edge
      obtain_dep ⟨x,px⟩ := (rel.left _).mp (ZF.v_ordinal_mem_l I₁ NZ rank pt)
      obtain_dep ⟨y,ry⟩ := (rel.left _).mp (ZF.v_ordinal_mem_l I₁ NZ rank (subH _ rH))
      exact ⟨x,on px |>.mp pt,y,(readH _).mpr ⟨_,rH,ry⟩,(pair px ry az).mp pr⟩
    · intro x hx
      obtain_dep ⟨p,px⟩ := (rel.right _).mp ((height x).mpr hx).1
      obtain_dep ⟨r,rH,pr⟩ := bij.1.1.2.2 p ((on px).mpr hx)
      obtain_dep ⟨y,ry⟩ := (rel.left _).mp (ZF.v_ordinal_mem_l I₁ NZ rank (subH _ rH))
      exact ⟨y,(readH _).mpr ⟨_,rH,ry⟩,(reads _ _).mpr ⟨p,r,px,ry,pr⟩⟩
    · intro x _ y _ z _ xy xz
      obtain_dep ⟨p,r,px,ry,pr⟩ := (reads _ _).mp xy
      obtain_dep ⟨s,t,sx,tz,st⟩ := (reads _ _).mp xz
      have eq := (rel.compare p s x x px sx).1.mpr rfl
      exact (rel.compare r t y z ry tz).1.mp (bij.1.1.1.2 p r t pr (eq.symm ▸ st))
  refine_pack ⟨H',g',fun x hx => ?_,⟨⟨fn0_function_l (ZF.modelsKP hE) fn',?_⟩,?_⟩,?_,readH,reads⟩
  · obtain_dep ⟨p,pH,px⟩ := (readH _).mp hx
    exact (on px).mp (subH _ pH)
  · intro x y z xz yz
    obtain_dep ⟨p,r,px,rz,pr⟩ := (reads _ _).mp xz
    obtain_dep ⟨s,t,sy,tz,st⟩ := (reads _ _).mp yz
    have eq := (rel.compare r t z z rz tz).1.mpr rfl
    exact (rel.compare p s x y px sy).1.mp (bij.1.2 p s r pr (eq.symm ▸ st))
  · intro y hy
    obtain_dep ⟨r,rH,ry⟩ := (readH _).mp hy
    obtain_dep ⟨p,pt,pr⟩ := bij.2 r rH
    obtain_dep ⟨x,px⟩ := (rel.left _).mp (ZF.v_ordinal_mem_l I₁ NZ rank pt)
    exact ⟨x,(on px).mp pt,(reads _ _).mpr ⟨p,r,px,ry,pr⟩⟩
  · intro x y z w xy xz yw
    obtain_dep ⟨p,r,px,rz,pr⟩ := (reads _ _).mp xz
    obtain_dep ⟨s,t,sy,tw,st⟩ := (reads _ _).mp yw
    exact (rel.compare r t z w rz tw).2.mp (inc.2 p (bij.1.1.input_mem_of_pairMember pr)
      s (bij.1.1.input_mem_of_pairMember st) ((rel.compare p s x y px sy).2.mpr xy) r t pr st)

end YesMetaZFC.SetTheory.Stationary
end _merged_0_CountableLimitIndiscernibles

section _merged_1_CountableLimitRelative
/-! # 原始低塔极限的相对 Jensen 层在真实扩张中的识别 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u v

variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local_alias "N" => cr_structure_l hZFC h
local_alias "NZ" => ZFC.models_zf_l (cr_models_zfc_l hZFC h)
local_alias "I₁" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (cr_models_zfc_l hZFC h)))

/-- 相对层级的每个严格低层都在有界模型中实际构造；整个顶层由两边同样的层方程识别。 -/
theorem cr_rank_relative_l (hE : E.Models ZF)
    {e : M.Domain → E.Domain} {q j f D : E.Domain} {b t s X : (N).Domain} {S α : E.Domain}
    (rel : Cr_rank_iso_d hZFC h e q j f D b) (rank : V_d I₁ t b) (td : E.TransitiveSet D)
    (nb : Nonempty {p // (N).mem p b}) (nd : Nonempty {x // E.mem x D})
    (zb : (rt_model_l b nb).Models ZF) (zd : (rt_model_l D nd).Models ZF)
    (ps : Cr_rank_copy_d hZFC h e q j f s S) (lev : Relative.Ja_value_d s t X)
    (height : ∀ x, E.mem x D ∧ E.IsOrdinal x ↔ E.mem x α) :
    ∃ Y, Relative.Ja_value_d S α Y ∧ (N).MemberSubset X b ∧
      ∀ x, E.mem x Y ↔ ∃ p, (N).mem p X ∧ Cr_rank_copy_d hZFC h e q j f p x := by
  have tb := v_transitive_l I₁ rank
  let s₀ : (rt_model_l b nb).Domain := ⟨s,(rel.left _).mpr ⟨_,ps⟩⟩
  let S₀ : (rt_model_l D nd).Domain := ⟨S,(rel.right _).mpr ⟨_,ps⟩⟩
  obtain_dep ⟨Y,y⟩ := Relative.ja_value_exists_l S (ZF.models_kpi_l hE) α
  have rN := Relative.ja_local_equation_l NZ tb nb zb s₀ (ZF.v_ordinal_subset_l I₁ NZ rank) lev
  have rE := Relative.ja_local_equation_l hE td nd zd S₀ (fun x hx => ((height x).mpr hx).1) y
  have on {p x} (px : Cr_rank_copy_d hZFC h e q j f p x) : (N).mem p t ↔ E.mem x α :=
    ⟨fun ht => (height x).mp ⟨(rel.right _).mpr ⟨_,px⟩,
      (rel.ordinal_l hZFC h (ZF.modelsKP hE) tb td px).mp ((v_ordinal_l I₁ rank).mem ht)⟩,
     fun hx => ZF.v_ordinal_height_l NZ rank
       ((rel.ordinal_l hZFC h (ZF.modelsKP hE) tb td px).mpr ((height x).mpr hx).2) ((rel.left _).mpr ⟨_,px⟩)⟩
  have level {a u : (rt_model_l b nb).Domain} {i v : (rt_model_l D nd).Domain}
      (ai : Cr_rank_copy_d hZFC h e q j f a.val i.val) (uv : Cr_rank_copy_d hZFC h e q j f u.val v.val) :
      Relative.Ja_value_d s₀ a u ↔ Relative.Ja_value_d S₀ i v := by
    let ξ : Env (rt_model_l b nb) 3 := ⟨Fin.cases s₀ (Fin.cases a (fun _ => u)),fun _ => s₀⟩
    let ν : Env (rt_model_l D nd) 3 := ⟨Fin.cases S₀ (Fin.cases i (fun _ => v)),fun _ => S₀⟩
    exact (Relative.ja_value_sat_l ξ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((rel.truth_l hZFC h nb nd _ (Relative.ja_value_m_freeClosed _ _ _ rfl rfl rfl)
        ξ ν (Fin.cases ps (Fin.cases ai (fun _ => uv)))).trans
        (Relative.ja_value_sat_l ν (.bound 0) (.bound 1) (.bound 2)))
  have step {a u : (rt_model_l b nb).Domain} {i v : (rt_model_l D nd).Domain}
      (ai : Cr_rank_copy_d hZFC h e q j f a.val i.val) (uv : Cr_rank_copy_d hZFC h e q j f u.val v.val) :
      Jh_step_d a u ↔ Jh_step_d i v := by
    let ξ : Env (rt_model_l b nb) 2 := ⟨Fin.cases a (fun _ => u),fun _ => a⟩
    let ν : Env (rt_model_l D nd) 2 := ⟨Fin.cases i (fun _ => v),fun _ => i⟩
    let φ : Formula 1 2 := binary_pred_m jh_step_s.schema Fin.elim0 (.bound 0) (.bound 1)
    have closed := binary_pred_closed_l jh_step_s.schema (Fin.elim0 : Fin 0 → Term 2) (.bound 0) (.bound 1)
      (fun i => Fin.elim0 i) rfl rfl
    have src := (binary_pred_sat_l jh_step_s.schema ξ Fin.elim0 (.bound 0) (.bound 1)).trans
      (jh_step_sat_l (ZF.modelsKP zb) _ a u)
    have dest := (binary_pred_sat_l jh_step_s.schema ν Fin.elim0 (.bound 0) (.bound 1)).trans
      (jh_step_sat_l (ZF.modelsKP zd) _ i v)
    exact src.symm.trans ((rel.truth_l hZFC h nb nd φ closed ξ ν (Fin.cases ai (fun _ => uv))).trans dest)
  have Xb : (N).MemberSubset X b := by
    intro p hp
    rcases (rN p).mp hp with hs | ⟨_,_,_,T,_,_,ht⟩
    · exact tb s s₀.property p hs
    · exact tb T.val T.property p ht
  refine ⟨Y,y,Xb,fun x => ⟨?_,?_⟩⟩
  · intro hx
    rcases (rE x).mp hx with hs | ⟨i,hi,V,T,lv,st,xt⟩
    · obtain_dep ⟨p,px⟩ := (rel.right _).mp (td S S₀.property x hs)
      exact ⟨p,(rN p).mpr (Or.inl ((rel.compare p s x S px ps).2.mpr hs)),px⟩
    · obtain_dep ⟨a,ai⟩ := (rel.right _).mp i.property
      obtain_dep ⟨U,uv⟩ := (rel.right _).mp V.property
      obtain_dep ⟨W,wt⟩ := (rel.right _).mp T.property
      obtain_dep ⟨p,px⟩ := (rel.right _).mp (td T.val T.property x xt)
      let a₀ : (rt_model_l b nb).Domain := ⟨a,(rel.left _).mpr ⟨_,ai⟩⟩
      let U₀ : (rt_model_l b nb).Domain := ⟨U,(rel.left _).mpr ⟨_,uv⟩⟩
      let W₀ : (rt_model_l b nb).Domain := ⟨W,(rel.left _).mpr ⟨_,wt⟩⟩
      exact ⟨p,(rN p).mpr (Or.inr ⟨a₀,(on ai).mpr hi,U₀,W₀,(level ai uv).mpr lv,(step uv wt).mpr st,
        (rel.compare p W x T.val px wt).2.mpr xt⟩),px⟩
  · rintro ⟨p,hp,px⟩
    rcases (rN p).mp hp with hs | ⟨a,ha,U,W,lv,st,pw⟩
    · exact (rE x).mpr (Or.inl ((rel.compare p s x S px ps).2.mp hs))
    · obtain_dep ⟨i,ai⟩ := (rel.left _).mp a.property
      obtain_dep ⟨V,uv⟩ := (rel.left _).mp U.property
      obtain_dep ⟨T,wt⟩ := (rel.left _).mp W.property
      let i₀ : (rt_model_l D nd).Domain := ⟨i,(rel.right _).mpr ⟨_,ai⟩⟩
      let V₀ : (rt_model_l D nd).Domain := ⟨V,(rel.right _).mpr ⟨_,uv⟩⟩
      let T₀ : (rt_model_l D nd).Domain := ⟨T,(rel.right _).mpr ⟨_,wt⟩⟩
      exact (rE x).mpr (Or.inr ⟨i₀,(on ai).mp ha,V₀,T₀,(level ai uv).mp lv,(step uv wt).mp st,
        (rel.compare p W.val x T px wt).2.mp pw⟩)

end YesMetaZFC.SetTheory.Stationary
end _merged_1_CountableLimitRelative

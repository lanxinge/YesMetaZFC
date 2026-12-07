import YesMetaZFC.SetTheory.Stationary.CountableCollapseAbsorption
import YesMetaZFC.SetTheory.Stationary.CountableCommonGeneric
import YesMetaZFC.SetTheory.Stationary.CountableRealUnion
import YesMetaZFC.Model.Forcing.Functions.ValueIsomorphism

/-! # 实际低塔实数的前缀捕获 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v w
variable {M : Structure.{u}} {E : Structure.{v}} (h : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l h
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
variable (ctx : Cr_context_d h ω m W P R a U K η L ρ G)

private theorem ct_pair_mem_l {F : Structure.{w}} (ext : Extensional F) {r a b X : F.Domain}
    (code : KPair_d F r a b) : F.mem r X ↔ Rd_entry_d a b X :=
  ⟨fun hr => ⟨r,code,hr⟩,fun ⟨_q,pq,hq⟩ => kpair_unique_l F ext pq code ▸ hq⟩

private theorem ct_read_graph_l (z : E.Models ZF) {F : Structure.{w}} (zF : F.Models ZF)
    {e : M.Domain → E.Domain} (ei : Function.Injective e)
    (ef : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    (j : M.Domain → F.Domain) (ui : Function.Injective j)
    (uf : ∀ a x, F.mem x (j a) ↔ ∃ b, M.mem b a ∧ j b = x)
    {ω D : M.Domain} (prod : M.IsCartesianProduct I D ω ω)
    {x : E.Domain} {y : F.Domain} (fx : Fn0_d (e ω) (e ω) x) (yD : F.MemberSubset y (j D))
    (trace : ∀ p, E.mem (e p) x ↔ F.mem (j p) y) :
    Fn0_d (j ω) (j ω) y ∧ Fn_read_d e j y x := by
  have prodF := image_product_l (hEN := zF.1) (hPN := KP.exists_pair (ZF.modelsKP zF)) j ui uf prod
  have edges a b : Rd_entry_d (e a) (e b) x ↔ Rd_entry_d (j a) (j b) y := by
    obtain_dep ⟨p,pair⟩ := (I).total a b
    have er : Rd_entry_d (e a) (e b) x ↔ E.mem (e p) x :=
      (ct_pair_mem_l z.1 (image_kpair_l e ef pair)).symm
    have tr : F.mem (j p) y ↔ Rd_entry_d (j a) (j b) y :=
      ct_pair_mem_l zF.1 (image_kpair_l j uf pair)
    exact er.trans ((trace p).trans tr)
  refine ⟨⟨fun p hp => (prodF p).mp (yD p hp),?_,?_⟩,?_⟩
  · intro a ha
    obtain ⟨a,ha₀,rfl⟩ := (uf ω a).mp ha
    obtain_dep ⟨b,hb,ab⟩ := fx.2.1 (e a) ((image_member_l e ei ef).mpr ha₀)
    obtain ⟨b,hb₀,rfl⟩ := (ef ω b).mp hb
    exact ⟨j b,(image_member_l j ui uf).mpr hb₀,(edges a b).mp ab⟩
  · intro i hi a ha b hb ia ib
    obtain ⟨i,hi₀,rfl⟩ := (uf ω i).mp hi
    obtain ⟨a,ha₀,rfl⟩ := (uf ω a).mp ha
    obtain ⟨b,hb₀,rfl⟩ := (uf ω b).mp hb
    have em {x : M.Domain} := (image_member_l e ei ef (a := x) (b := ω)).mpr
    exact congrArg j (ei (fx.2.2 (e i) (em hi₀) (e a) (em ha₀) (e b) (em hb₀) ((edges i a).mpr ia) ((edges i b).mpr ib)))
  · intro a b
    constructor
    · intro ab
      obtain ⟨i,_,rfl⟩ := (ef ω a).mp (fx.bound_l ab).1
      obtain ⟨k,_,rfl⟩ := (ef ω b).mp (fx.bound_l ab).2
      exact ⟨i,k,rfl,rfl,(edges i k).mp ab⟩
    · rintro ⟨a,b,rfl,rfl,ab⟩
      exact (edges a b).mpr ab

include ctx in
private theorem ct_real_copy_l (z : E.Models ZF) {e : M.Domain → E.Domain}
    (ei : Function.Injective e) (ef : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {s t : Cr_stage_m Z ω η} (st : M.mem s.height t.height)
    {x : E.Domain} {τ : M.Domain}
    (fx : Fn0_d (e ω) (e ω) x)
    (named : Fn_value_d Z e s.conditions s.relation s.conditions ω τ (fun p => M.mem p s.conditions ∧ G p) x)
    (j : M.Domain → (extension_l M Z t.conditions t.relation t.conditions (fun p => M.mem p t.conditions ∧ G p)).Domain)
    (jg : ∀ a, Gval_d M t.conditions t.relation t.conditions (fun p => M.mem p t.conditions ∧ G p) a (j a)) :
    ∃ y, Fn0_d (j ω) (j ω) y ∧ Fn_read_d e j y x := by
  let S := extension_l M Z s.conditions s.relation s.conditions (fun p => M.mem p s.conditions ∧ G p)
  let T := extension_l M Z t.conditions t.relation t.conditions (fun p => M.mem p t.conditions ∧ G p)
  let OS := ct_order_l Z s.carrier s.order
  let OT := ct_order_l Z t.carrier t.order
  let gS := ctx.low_generic_l h s
  let gT := ctx.low_generic_l h t
  have zS := preserves_zf_l OS Z gS
  have zT := preserves_zf_l OT Z gT
  obtain_dep ⟨D,prod⟩ := ZF.exists_cartesianProduct Z I ω ω
  have prodE := image_product_l (hEN := z.1) (hPN := KP.exists_pair (ZF.modelsKP z)) e ei ef prod
  have xD : E.MemberSubset x (e D) := fun p hp => by
    obtain_dep ⟨a,ha,b,hb,ab⟩ := fx.1 p hp
    exact (prodE p).mpr ⟨a,ha,b,hb,ab⟩
  obtain_dep ⟨l,v,_,base,fv,read⟩ := named
  obtain_dep ⟨p,hp⟩ := gS.inhabited
  obtain_dep ⟨k,kc,kf,ki⟩ := check_map_l OS Z gS hp
  have eq : k = l := funext fun a => (gval_check_map_l OS Z gS hp k kc a (l a)).mp (base a)
  subst k
  have prodS := image_product_l (hEN := zS.1) (hPN := KP.exists_pair (ZF.modelsKP zS)) l ki kf prod
  have vD : S.MemberSubset v (l D) := fun p hp => by
    obtain_dep ⟨a,ha,b,hb,ab⟩ := fv.1 p hp
    exact (prodS p).mpr ⟨a,ha,b,hb,ab⟩
  have match₀ p : E.mem (e p) x ↔ S.mem (l p) v := by
    classical
    by_cases hp : M.mem p D
    · obtain_dep ⟨a,_,b,_,ab⟩ := (prod p).mp hp
      have er : E.mem (e p) x ↔ Rd_entry_d (e a) (e b) x := ct_pair_mem_l z.1 (image_kpair_l e ef ab)
      have sr : S.mem (l p) v ↔ Rd_entry_d (l a) (l b) v := ct_pair_mem_l zS.1 (image_kpair_l l kf ab)
      exact er.trans ((read.entry_l ei a b).trans sr.symm)
    · exact iff_of_false (fun hx => hp ((image_member_l e ei ef).mp (xD _ hx)))
        (fun hx => hp ((image_member_l l ki kf).mp (vD _ hx)))
  have old : Ct_subset_at_d Z e G s D x := ⟨xD,l,v,base,vD,match₀⟩
  obtain_dep ⟨_,u,y,ug,yD,trace⟩ := old.raise_l h ctx st
  have equal : u = j := funext fun a => (ug a).unique_l OT Z gT (jg a)
  subst u
  obtain_dep ⟨q,hq⟩ := gT.inhabited
  obtain_dep ⟨u,uc,uf,ui⟩ := check_map_l OT Z gT hq
  have eq : u = j := funext fun a => (gval_check_map_l OT Z gT hq u uc a (j a)).mp (jg a)
  subst u
  exact ⟨y,ct_read_graph_l h z zT ei ef j ui uf prod fx yD trace⟩

include ctx in
private theorem cc_stage_after_l (n : M.Domain) (hn : M.mem n ω) (s t : Cr_stage_m Z ω η) :
    ∃ i, M.mem i ω ∧ M.MemberSubset n i ∧ M.MemberSubset s.index i ∧ M.MemberSubset t.index i := by
  let o := ctx.omega.isOrdinal (ZF.modelsKP Z)
  have max (a b : M.Domain) (ha : M.mem a ω) (hb : M.mem b ω) :
      ∃ c, M.mem c ω ∧ M.MemberSubset a c ∧ M.MemberSubset b c := by
    rcases o.wellOrder.linear.compare a ha b hb with eq | lt | gt
    · exact ⟨b,hb,fun x hx => (eq x).mp hx,fun _ h => h⟩
    · exact ⟨b,hb,(o.mem hb).transitive a lt,fun _ h => h⟩
    · exact ⟨a,ha,fun _ h => h,(o.mem ha).transitive b gt⟩
  obtain_dep ⟨i,hi,ni,si⟩ := max n s.index hn (ctx.heights.input_mem_of_pairMember s.edge)
  obtain_dep ⟨j,hj,ij,tj⟩ := max i t.index hi (ctx.heights.input_mem_of_pairMember t.edge)
  exact ⟨j,hj,fun x hx => ij x (ni x hx),fun x hx => ij x (si x hx),tj⟩

include ctx in
private theorem cc_capture_step_l (z : E.Models ZF) {e : M.Domain → E.Domain}
    (ei : Function.Injective e) (ef : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {Ht : E.Domain} (hits : ∀ x, E.mem x Ht ↔ ∃ p, G p ∧ e p = x)
    (inc : ∀ i j δ ε, M.SuccessorOf j i → Rd_entry_d i δ η → Rd_entry_d j ε η → M.mem δ ε)
    {B T : M.Domain} (product : Fp_product_d Z ω η B T)
    {S V : E.Domain} (poset : Cc_poset_d h e G ω η B T S V)
    {p x : E.Domain} (pS : E.mem p S) (fx : Fn0_d (e ω) (e ω) x)
    (real : ∃ s : Cr_stage_m Z ω η, ∃ τ,
      Fn_value_d Z e s.conditions s.relation s.conditions ω τ (fun p => M.mem p s.conditions ∧ G p) x) :
    ∃ q H l C R₀ b σ, Entry_d E q p V ∧ KPair_d E q (e l) H ∧
      Fp_stage_d Z ω η l C R₀ b ∧ Fn_value_d Z e C R₀ C ω σ (fun p => E.mem (e p) H) x := by
  classical
  obtain_dep ⟨n,C,R₀,b,D,H,hn,short,pow,pair,gH,t₀,low⟩ := (poset.conditions p).mp pS
  obtain_dep ⟨s₀,τ,sx⟩ := real
  obtain_dep ⟨v,hv,nv,sv,tv⟩ := cc_stage_after_l h ctx n hn s₀ t₀
  -- i 同时容纳旧前缀滤子与指定实数，k 是尾块的末坐标，l 是提供新泛型的更高塔。
  obtain_dep ⟨i,vi,hi⟩ := ctx.omega.1.2 v hv
  obtain_dep ⟨k,ik,hk⟩ := ctx.omega.1.2 i hi
  obtain_dep ⟨l,kl,hl⟩ := ctx.omega.1.2 k hk
  obtain_dep ⟨s,es⟩ := ctx.stage_l h i hi
  obtain_dep ⟨t,et⟩ := ctx.stage_l h l hl
  obtain_dep ⟨κ,_,letter⟩ := ctx.heights.2.2 k hk
  have step {a b : M.Domain} (ab : M.SuccessorOf b a) : M.mem a b := (ab a).mpr (Or.inr fun _ => Iff.rfl)
  let ow := ctx.omega.isOrdinal (ZF.modelsKP Z)
  have nl : M.MemberSubset n l := fun x hx =>
    (kl x).mpr (Or.inl ((ik x).mpr (Or.inl ((vi x).mpr (Or.inl (nv x hx))))))
  have kn : ¬ M.mem k n := fun hyp => KP.mem_irrefl_d (ZF.modelsKP Z) k
    ((ow.mem hk).transitive i (step ik) k ((vi k).mpr (Or.inl (nv k hyp))))
  have small_index {j : M.Domain} (hj : M.mem j ω) (sub : M.MemberSubset j v) : M.mem j i := by
    apply (vi j).mpr
    rcases ow.wellOrder.linear.compare j hj v hv with eq | lt | gt
    · exact Or.inr eq
    · exact Or.inl lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) v (sub v gt)).elim
  have mono := cc_heights_mono_l h ctx inc
  have s₀s := mono s₀.index s.index s₀.height s.height
    (es.symm ▸ small_index (ctx.heights.input_mem_of_pairMember s₀.edge) sv) s₀.edge s.edge
  have t₀s := mono t₀.index s.index t₀.height s.height
    (es.symm ▸ small_index (ctx.heights.input_mem_of_pairMember t₀.edge) tv) t₀.edge s.edge
  have sk := mono s.index k s.height κ (es.symm ▸ step ik) s.edge letter
  have kt := mono k t.index κ t.height (et.symm ▸ step kl) letter t.edge
  have uncountable (i δ : M.Domain) (edge : Rd_entry_d i δ η) :
      M.IsRegularCardinal I δ ∧ M.IsUncountableCardinal I ω δ := by
    obtain_dep ⟨w,_,hw,above,reg,_,_,_⟩ := ctx.woodin i δ edge
    have eq := Z.1.eq_of_same_members w ω (fun x => ⟨hw.2 ω ctx.omega.1 x,ctx.omega.2 w hw.1 x⟩)
    exact ⟨reg,reg.1,eq ▸ above⟩
  let Kκ := (uncountable k κ letter).2
  let Ks := uncountable s.index s.height s.edge
  have inf δ (c : M.IsUncountableCardinal I ω δ) : M.IsInfiniteCardinal I ω δ :=
    ⟨c.1,ZF.exists_inclusionInjection Z I (c.1.1.transitive.memberSubset c.2)⟩
  have sizes := short.stage.bound_l Z ctx.omega hn (inf _ Ks.2)
    (fun j α hj eα => Ks.1.1.1.transitive.memberSubset
      (mono j s.index α s.height (es.symm ▸ ((vi j).mpr (Or.inl (nv j hj)))) eα s.edge))
  obtain_dep ⟨P₁,T₁,b₁,long⟩ := product.stage_l Z ctx.omega hl ctx.heights
  have tailSize := long.stage.bound_l Z ctx.omega hl (inf _ Kκ) (fun j α hj eα => by
    rcases (kl j).mp hj with jκ | eq
    · exact Kκ.1.1.transitive.memberSubset (mono j k α κ jκ eα letter)
    · have je := Z.1.eq_of_same_members j k eq
      subst j
      exact (ctx.heights.1.2 k α κ eα letter).symm ▸ (fun x h => h : M.MemberSubset κ κ))
  obtain_dep ⟨B₁,U₁,space,OB₁,ord⟩ := fseq_collapse_order_l Z ctx.omega κ
  let gS := ctx.low_generic_l h s
  let OS := ct_order_l Z s.carrier s.order
  let gT := ctx.low_generic_l h t
  let OT := ct_order_l Z t.carrier t.order
  let W₁ := extension_l M Z s.conditions s.relation s.conditions (fun p => M.mem p s.conditions ∧ G p)
  let W₂ := extension_l M Z t.conditions t.relation t.conditions (fun p => M.mem p t.conditions ∧ G p)
  let z₁ := preserves_zf_l OS Z gS
  let z₂ := preserves_zf_l OT Z gT
  obtain_dep ⟨top,topQ,topR⟩ := ct_top_l h ctx.omega Ks.1.isLimitOrdinal s.rank s.carrier s.order
  obtain ⟨q₀,gq₀⟩ := gS.inhabited
  have gtop := gS.upward q₀ top gq₀ topQ (topR q₀ (gS.proper q₀ gq₀).1)
  obtain_dep ⟨j,jc,jf,ji⟩ := check_map_l OS Z gS gtop
  have jg a := (gval_check_map_l OS Z gS gtop j jc a (j a)).mpr rfl
  obtain ⟨q₁,gq₁⟩ := gT.inhabited
  obtain_dep ⟨u,uc,uf,ui⟩ := check_map_l OT Z gT gq₁
  have ug a := (gval_check_map_l OT Z gT gq₁ u uc a (u a)).mpr rfl
  obtain_dep ⟨o,oe,ho⟩ := ctx.omega.1.1
  have oB : M.mem o B₁ := (space o).mpr ⟨o,ho,ds_empty_fun_l I oe⟩
  have qSize := (ct_low_size_l h ctx s).elim fun f hf =>
    (ZF.exists_inclusionInjection Z I (Kκ.1.1.transitive.memberSubset sk)).elim fun q hq =>
      ZF.exists_compositionInjection Z I hf hq
  obtain_dep ⟨Hs,K₀,readHs,subK₀,_,gK₀⟩ := ct_higher_generic_l h ctx kt (Kκ.1.1.transitive.memberSubset sk)
    (inf _ Kκ) (ZF.fseq_bound_l I Z ctx.omega (inf _ Kκ)
      (ZF.exists_inclusionInjection Z I (fun (x : M.Domain) hx => hx)) space) OB₁ oB j ji jf jg u ui uf ug
  obtain_dep ⟨y,fy,readY⟩ := ct_real_copy_l h ctx z ei ef s₀s fx sx j jg
  obtain_dep ⟨_,j',Y,j'g,YB,old⟩ := low.raise_l h ctx t₀s
  have eq : j' = j := funext fun a => (j'g a).unique_l OS Z gS (jg a)
  subst j'
  have YC : W₁.MemberSubset Y (j C) := by
    intro x hx
    obtain ⟨d,_,rfl⟩ := (jf B x).mp (YB x hx)
    exact (image_member_l j ji jf).mpr ((image_member_l e ei ef).mp
      (gH.proper (e d) ((old d).mpr hx)).1)
  have front := gH.ground_global_l Z z.1 e ei ef (short.stage.order_l Z)
    (fun D hD => (pow D).mpr (fun x hx => (hD.1 x hx).1))
  -- 先沿旧前缀分解较低扩张与坍塌的两步扩张，再把坍塌滤子搬入实际尾块。
  have same : (fun p => E.mem (e p) H) = (fun p => W₁.mem (j p) Y) := funext fun p => propext (old p)
  obtain_dep ⟨G',g',gOld,w,wi,wf,wg,ww,wκ,J,K₁,subK₁,OJ,orderJ,gK₁,v,vi,vf,vg⟩ :=
    ct_absorb_prefix_l h z₂ ctx.omega Kκ OS OB₁ (short.stage.order_l Z) topR qSize sk sizes space ord
      gS gtop j ji jf jc u ui uf readHs subK₀ gK₀ YC (same ▸ front)
  have keep p : G' p ↔ E.mem (e p) H := (gOld p).trans (old p).symm
  obtain_dep ⟨H₂,H₂C,H₂read⟩ := ct_subsets_lift_l Z z₂ OS gS j jg u ui uf readHs YC
  have value₂ x : W₂.mem x H₂ ↔ ∃ p, G' p ∧ u p = x := by
    constructor
    · intro hx
      obtain ⟨p,_,rfl⟩ := (uf C x).mp (H₂C x hx)
      exact ⟨p,(gOld p).mpr ((H₂read p).mp hx),rfl⟩
    · rintro ⟨p,gp,rfl⟩
      exact (H₂read p).mpr ((gOld p).mp gp)
  obtain_dep ⟨H₁,subH₁,proj,gh,iso⟩ := ct_tail_absorb_l h z₂ ctx.omega hk hl kl letter ⟨ω,Kκ.2⟩
    ctx.heights nl kn short.stage long.stage tailSize g' w wi wf wg ww wκ space u ui uf value₂ subK₁ OJ orderJ gK₁
  -- 把长滤子的同一份规范接受表送回上方背景。
  obtain_dep ⟨Ht',inter⟩ := KP.intersection_exists_d (ZF.modelsKP z) Ht (e t.conditions)
  have tHit x : E.mem x Ht' ↔ ∃ p, (M.mem p t.conditions ∧ G p) ∧ e p = x := by
    constructor
    · intro hx
      obtain ⟨p,gp,rfl⟩ := (hits x).mp ((inter x).mp hx).1
      exact ⟨p,⟨(image_member_l e ei ef).mp ((inter _).mp hx).2,gp⟩,rfl⟩
    · rintro ⟨p,⟨pT,gp⟩,rfl⟩
      exact (inter _).mpr ⟨(hits _).mpr ⟨p,gp,rfl⟩,(image_member_l e ei ef).mpr pT⟩
  obtain_dep ⟨H',subH',readH'⟩ := ct_subsets_lift_l Z z OT gT u ug e ei ef tHit subH₁
  have same' : (fun p => E.mem (e p) H') = (fun p => W₂.mem (u p) H₁) := funext fun p => propext (readH' p)
  let F := fun p => E.mem (e p) H'
  have gF : Generic_d M P₁ T₁ P₁ F := by
    change Generic_d M P₁ T₁ P₁ (fun p => E.mem (e p) H')
    rw [same']
    exact gh
  have em {a b : M.Domain} := image_member_l e ei ef (a := a) (b := b)
  have ee := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) z.1
  have pB {p : M.Domain} (hp : M.mem p P₁) : M.mem p B :=
    (product.conditions p).mpr ⟨l,hl,(long.stage.conditions p).mp hp⟩
  have cB {p : M.Domain} (hp : M.mem p C) : M.mem p B :=
    (product.conditions p).mpr ⟨n,hn,(short.stage.conditions p).mp hp⟩
  have proj' : Fp_filter_project_d (e C) (e T) H' H := by
    intro x
    constructor
    · intro hx
      obtain ⟨p,pC,rfl⟩ := (ef C x).mp (gH.proper x hx).1
      obtain_dep ⟨q,hq,qp⟩ := (proj p pC).mp ((keep p).mpr hx)
      have gq := (readH' q).mpr hq
      exact ⟨em.mpr pC,e q,gq,(ee q p T).mp ((product.order q p).mpr ⟨pB (gF.proper q gq).1,cB pC,qp⟩)⟩
    · rintro ⟨xC,q,gq,qx⟩
      obtain ⟨p,pC,rfl⟩ := (ef C x).mp xC
      obtain ⟨q,_,rfl⟩ := (ef P₁ q).mp (subH' q gq)
      exact (keep p).mp ((proj p pC).mpr ⟨q,(readH' q).mp gq,((product.order q p).mp ((ee q p T).mpr qx)).2.2⟩)
  have hread x : E.mem x H' ↔ ∃ p, F p ∧ e p = x := by
    constructor
    · intro hx
      obtain ⟨p,_,rfl⟩ := (ef P₁ x).mp (subH' x hx)
      exact ⟨p,hx,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact hp
  have hsub : E.MemberSubset H' (e B) := fun p hp => (image_subset_iff_l e ei ef).mpr (fun _ => pB) p (subH' p hp)
  have sub₁ : W₂.MemberSubset H₁ (u B) := fun p hp => (image_subset_iff_l u ui uf).mpr (fun _ => pB) p (subH₁ p hp)
  obtain ⟨D₁,pow₁⟩ := ZF.exists_powerSet Z P₁
  obtain_dep ⟨q,pair'⟩ := (kp_pair_l (ZF.modelsKP z)).total (e l) H'
  have qS := (poset.conditions q).mpr ⟨l,P₁,T₁,b₁,D₁,H',hl,long,pow₁,pair',
    image_gset_l Z z.1 e ei ef gF hread,t,hsub,u,H₁,ug,sub₁,readH'⟩
  have edge := (poset.edges q p).mpr ⟨qS,pS,l,n,C,R₀,b,H',H,pair',pair,nl,short,proj'⟩
  -- 商吸收的同构保留地面检查值，因此也保留指定实数的每条自然数边。
  rw [← same'] at iso
  let V₀ := extension_l M Z C R₀ C G'
  let z₀ := preserves_zf_l (short.stage.order_l Z) Z g'
  let V₁ := extension_l V₀ z₀ (w B₁) J (w B₁) (Em_generic_d w (fun p => W₂.mem (u p) K₁))
  let zV₁ := preserves_zf_l OJ z₀ gK₁
  let V₂ := extension_l M Z P₁ T₁ P₁ F
  let zV₂ := preserves_zf_l (long.stage.order_l Z) Z gF
  obtain_dep ⟨f,mf,fi,fo,fg⟩ := iso
  have ff a x : V₂.mem x (f a) ↔ ∃ b, V₁.mem b a ∧ f b = x := by
    obtain ⟨q,rfl⟩ := fo x
    exact (mf q a).symm.trans ⟨fun h => ⟨q,h,rfl⟩,fun ⟨p,hp,eq⟩ => fi eq ▸ hp⟩
  have hfn := image_function_l (hEN := zV₁.1) (hPN := KP.exists_pair (ZF.modelsKP zV₁)) v vi vf
    (fn0_function_l (ZF.modelsKP z₁) fy)
  have out := fn0_of_function_l (ZF.modelsKP zV₂) (image_function_l f fi ff hfn)
  have r' := (readY.image_l (KP.exists_pair (ZF.modelsKP z₁)) zV₁.1 v vi vf).image_l
    (KP.exists_pair (ZF.modelsKP zV₁)) zV₂.1 f fi ff
  obtain_dep ⟨σ,_,σy⟩ := value_name_l (f (v y))
  exact_pack ⟨q,H',l,P₁,T₁,b₁,σ,edge,pair',long,f ∘ v ∘ j,f (v y),σy,
    fun a => (fg a (v (j a))).mp (vg a),out,r'⟩

private set_predicate Cc_real_hit_d / cc_real_hit_m (p x D A) in M :=
  ⟪∃ i H, kpair0_sat_l(p, i, H) ∧ (∃ t ∈ A, ∀ d ∈ D, d ∈ x ↔ (∃ q ∈ H, rd_entry0_sat_l(d, q, t)))⟫

-- 有界地面接受表刻画前缀实数。共同偏序可以用这一公式分离捕获稠密集。
private theorem cc_real_table_l (z : E.Models ZF) {e : M.Domain → E.Domain}
    (ei : Function.Injective e) (ef : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {B C R D J A : M.Domain} (sub : M.MemberSubset C B) (O : Cond_order_d M C R C)
    (prod : M.IsCartesianProduct I D ω ω) (tables : M.IsCartesianProduct I J D B)
    (pow : M.IsPowerSetOf A J) {H x : E.Domain} (HC : E.MemberSubset H (e C))
    (g : Generic_d M C R C (fun p => E.mem (e p) H)) (fx : Fn0_d (e ω) (e ω) x) :
    (∃ σ, Fn_value_d Z e C R C ω σ (fun p => E.mem (e p) H) x) ↔
    ∃ t, E.mem t (e A) ∧ ∀ d, E.mem d (e D) → (E.mem d x ↔ ∃ p, E.mem p H ∧ Rd_entry_d d p t) := by
  let V := extension_l M Z C R C (fun p => E.mem (e p) H)
  have zV := preserves_zf_l O Z g
  obtain_dep ⟨q,hq⟩ := g.inhabited
  obtain_dep ⟨k,kc,kf,ki⟩ := check_map_l O Z g hq
  have kg a := (gval_check_map_l O Z g hq k kc a (k a)).mpr rfl
  have xx : E.MemberSubset x (e D) := fun d hd =>
    (image_product_l (hEN := z.1) (hPN := KP.exists_pair (ZF.modelsKP z)) e ei ef prod d).mpr (fx.1 d hd)
  have inE {a b} : E.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  have ee := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) z.1
  have eq d t : (∃ p, E.mem p H ∧ Rd_entry_d (e d) p (e t)) ↔
      ∃ p, E.mem (e p) H ∧ Rd_entry_d d p t := by
    constructor
    · rintro ⟨p,hp,edge⟩
      obtain ⟨r,_,rfl⟩ := (ef C p).mp (HC p hp)
      exact ⟨r,hp,(ee d r t).mpr edge⟩
    · rintro ⟨p,hp,edge⟩
      exact ⟨e p,hp,(ee d p t).mp edge⟩
  constructor
  · rintro ⟨σ,j,y,_,jg,fy,read⟩
    have same : j = k := funext fun a => (jg a).unique_l O Z g (kg a)
    subst j
    have yD : V.MemberSubset y (k D) := fun d hd =>
      (image_product_l (hEN := zV.1) (hPN := KP.exists_pair (ZF.modelsKP zV)) k ki kf prod d).mpr (fy.1 d hd)
    obtain_dep ⟨t,ht,law⟩ := (ct_subset_tables_l Z tables sub O g k kg).1 y yD
    refine ⟨e t,inE.mpr ((pow t).mpr ht),?_⟩
    intro d hd
    obtain ⟨p,hp,rfl⟩ := (ef D d).mp hd
    obtain_dep ⟨a,_,b,_,ab⟩ := (prod p).mp hp
    exact (ct_pair_mem_l z.1 (image_kpair_l e ef ab)).trans ((read.entry_l ei a b).trans
      ((ct_pair_mem_l zV.1 (image_kpair_l k kf ab)).symm.trans
        ((law p).trans ((and_iff_right hp).trans (eq p t).symm))))
  · rintro ⟨t,ht,law⟩
    obtain ⟨T,_,rfl⟩ := (ef A t).mp ht
    obtain_dep ⟨y,yD,read⟩ := (ct_subset_tables_l Z tables sub O g k kg).2 T
    have trace p : E.mem (e p) x ↔ V.mem (k p) y := by
      refine ((read p).trans ⟨?_,?_⟩).symm
      · rintro ⟨hp,h⟩
        exact (law (e p) (inE.mpr hp)).mpr ((eq p T).mpr h)
      · intro hx
        have hp := xx _ hx
        exact ⟨inE.mp hp,(eq p T).mp ((law (e p) hp).mp hx)⟩
    obtain_dep ⟨fy,fread⟩ := ct_read_graph_l h z zV ei ef k ki kf prod fx yD trace
    obtain_dep ⟨σ,_,value⟩ := value_name_l y
    exact_pack ⟨σ,k,y,value,kg,fy,fread⟩

include ctx in
/-- 共同泛型必接受一个实际包含指定低塔实数的前缀。 -/
theorem cc_capture_generic_l (z : E.Models ZF) {e : M.Domain → E.Domain}
    (ei : Function.Injective e) (ef : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {Ht : E.Domain} (hits : ∀ x, E.mem x Ht ↔ ∃ p, G p ∧ e p = x)
    (inc : ∀ i j δ ε, M.SuccessorOf j i → Rd_entry_d i δ η → Rd_entry_d j ε η → M.mem δ ε)
    {B T : M.Domain} (product : Fp_product_d Z ω η B T)
    {S V : E.Domain} (poset : Cc_poset_d h e G ω η B T S V)
    {g : E.Domain → Prop} (gen : Generic_d E S V S g) {x : E.Domain} (fx : Fn0_d (e ω) (e ω) x)
    (real : ∃ s : Cr_stage_m Z ω η, ∃ τ,
      Fn_value_d Z e s.conditions s.relation s.conditions ω τ (fun p => M.mem p s.conditions ∧ G p) x) :
    ∃ q H n C R₀ b σ, g q ∧ KPair_d E q (e n) H ∧ M.mem n ω ∧
      Fp_stage_d Z ω η n C R₀ b ∧ Fn_value_d Z e C R₀ C ω σ (fun p => E.mem (e p) H) x := by
  obtain_dep ⟨D,prod⟩ := ZF.exists_cartesianProduct Z I ω ω
  obtain_dep ⟨J,tables⟩ := ZF.exists_cartesianProduct Z I D B
  obtain_dep ⟨A,pow⟩ := ZF.exists_powerSet Z J
  let φ : UnarySchema 3 := { code := closedₛ cc_real_hit_m .newest (.bound 1) (.bound 2) (.bound 3) }
  let ρ : Env E 3 := ⟨fun i => [x,e D,e A].get i,fun _ => x⟩
  have sat p : φ.denote ρ p ↔ ∃ i H, KPair_d E p i H ∧ ∃ t, E.mem t (e A) ∧
      ∀ d, E.mem d (e D) → (E.mem d x ↔ ∃ p, E.mem p H ∧ Rd_entry_d d p t) := by
    simp only [φ,cc_real_hit_m,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_existsMem_iff,Formula.satisfies_forallMem_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff,kpair0_sat_l z.1,rd_entry0_sat_l z.1,Definitional.Term.eval_weaken]
    rfl
  obtain ⟨D₀,sep⟩ := ZF.separation_exists_d z φ ρ S
  have table {q H : E.Domain} {n C R₀ b : M.Domain} (qS : E.mem q S) (pair : KPair_d E q (e n) H)
      (stage : Fp_stage_d Z ω η n C R₀ b) : M.mem n ω ∧
      ((∃ σ, Fn_value_d Z e C R₀ C ω σ (fun p => E.mem (e p) H) x) ↔
        ∃ t, E.mem t (e A) ∧ ∀ d, E.mem d (e D) → (E.mem d x ↔ ∃ p, E.mem p H ∧ Rd_entry_d d p t)) := by
    obtain_dep ⟨n',C',R',b',D',H',hn,stage',power,pair',gH,_⟩ := (poset.conditions q).mp qS
    obtain ⟨he,rfl⟩ := kpair_injective_l E pair' pair
    have equal : n' = n := ei he
    subst n'
    obtain ⟨rfl,rfl,rfl⟩ := stage'.unique_l Z stage
    have gC := gH.ground_global_l Z z.1 e ei ef (stage.stage.order_l Z)
      (fun D hD => (power D).mpr (fun p hp => (hD.1 p hp).1))
    exact ⟨hn,cc_real_table_l h z ei ef
      (fun p hp => (product.conditions p).mpr ⟨n,hn,(stage.stage.conditions p).mp hp⟩)
      (stage.stage.order_l Z) prod tables pow (fun p hp => (gH.proper p hp).1) gC fx⟩
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  obtain_dep ⟨q,gq,qD⟩ := gen.meets p gp D₀ (by
    intro r hr
    obtain_dep ⟨q,H,n,C,R₀,b,σ,qr,pair,stage,named⟩ := cc_capture_step_l h ctx z ei ef hits inc product poset hr.1 fx real
    have qS := ((poset.edges q r).mp qr).1
    exact ⟨q,⟨qS,fun eq => KP.mem_irrefl_d (ZF.modelsKP z) S (eq ▸ qS),qr⟩,
      (sep q).mpr ⟨qS,(sat q).mpr ⟨e n,H,pair,(table qS pair stage).2.mp ⟨σ,named⟩⟩⟩⟩)
  obtain_dep ⟨i,H,pair',found⟩ := (sat q).mp ((sep q).mp qD).2
  have qS := (gen.proper q gq).1
  obtain_dep ⟨n,C,R₀,b,_,H',_,stage,_,pair,_,_⟩ := (poset.conditions q).mp qS
  obtain ⟨_,rfl⟩ := kpair_injective_l E pair' pair
  obtain_dep ⟨hn,read⟩ := table qS pair stage
  obtain ⟨σ,named⟩ := read.mpr found
  exact_pack ⟨q,H,n,C,R₀,b,σ,gq,pair,hn,stage,named⟩

end YesMetaZFC.SetTheory.Stationary

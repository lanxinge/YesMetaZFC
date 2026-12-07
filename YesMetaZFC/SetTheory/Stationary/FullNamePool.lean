import YesMetaZFC.SetTheory.Stationary.FullBoundedGeneric
import YesMetaZFC.Model.Forcing.Ground.NameValueRank

/-! # 内部名称池的实际求值
接受条目组成内部良基关系。递归图在扩张中与名称商的逐坐标求值图比较。
-/

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u

/-- 任意实际条件迹上的接受条目，形成可在本模型内递归的名称依赖关系。 -/
private theorem np_rel_l {E : Structure.{u}} (hE : E.Models ZF) (S H : E.Domain) :
    ∃ R, Wf_rel_d S R ∧ ∀ a b, Rd_entry_d a b R ↔
      E.mem a S ∧ E.mem b S ∧ ∃ p, E.mem p H ∧ Entry_d E a p b := by
  let φ : BinarySchema 1 := { code := closedₛ Formula.existsMem (.bound 2) (rd_entry0_m (.bound 2) .newest (.bound 1)) }
  let ρ : Env E 1 := ⟨fun _ => H, fun _ => H⟩
  have sat a b : φ.denote ρ a b ↔ ∃ p, E.mem p H ∧ Entry_d E a p b := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l hE.1]
    rfl
  obtain_dep ⟨R,_,hR⟩ := ZF.exists_setRelationOn_of_denote hE (kp_pair_l (ZF.modelsKP hE)) φ ρ S
  have read a b := (hR a b).trans (and_congr_right fun _ => and_congr_right fun _ => sat a b)
  refine ⟨R, ?_, read⟩
  intro Y _ hn
  obtain_dep ⟨b,hb,min⟩ := entry_min_l hE hn
  exact ⟨b,hb,fun a ha ab => by
    obtain_dep ⟨_,_,p,_,ap⟩ := (read a b).mp ab
    exact min a p ap ha⟩

variable {M : Structure.{u}} {B R z : M.Domain} {G : M.Domain → Prop}
  (hZF : M.Models ZF) (O : Cond_order_d M B R z) (g : Generic_d M B R z G)
local_alias "E" => extension_l M hZF B R z G
include O g

/-- 以同一地面支撑为域，在传递模型中构造统一求值图，并在整个扩张中读出其条目。 -/
theorem np_value_l (e : M.Domain → (E).Domain) (inj : Function.Injective e)
    (full : ∀ a y, (E).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M B R z G a (e a))
    {U H : (E).Domain} (tr : (E).TransitiveSet U)
    (nU : Nonempty {x // (E).mem x U}) (native : (rt_model_l U nU).Models ZF)
    {S D : M.Domain} (supp : Supp_d M B S)
    (labels : ∀ s p t, M.mem t S → Entry_d M s p t → M.mem p D)
    (hS : (E).mem (e S) U) (hH : (E).mem H U)
    (trace : ∀ y, (E).mem y H ↔ ∃ p, M.mem p D ∧ G p ∧ e p = y) :
    ∃ K, (E).mem K U ∧ Fn0_d (e S) U K ∧ ∀ a y, Rd_entry_d a y K ↔
      ∃ t, M.mem t S ∧ e t = a ∧ Qval_d M B R z G t y := by
  have hE := preserves_zf_l O hZF g
  let N := rt_model_l U nU
  let S' : N.Domain := ⟨e S,hS⟩
  let H' : N.Domain := ⟨H,hH⟩
  have entry := YesMetaZFC.SetTheory.Internal.rt_entry_l tr nU hE.1
  have old := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP hZF)) hE.1
  obtain_dep ⟨L,wfL,readL⟩ := np_rel_l hE (e S) H
  obtain_dep ⟨L',wfL',readL'⟩ := np_rel_l native S' H'
  obtain_dep ⟨T,K,fn,graph,_,_⟩ := wc_collapse_l (ZF.modelsKP native) (ZF.separates_l native) wfL'
  have rel a b : Rd_entry_d a b L' ↔ Rd_entry_d a.val b.val L := by
    rw [readL',readL]
    constructor
    · rintro ⟨ha,hb,p,hp,ap⟩
      exact ⟨ha,hb,p.val,hp,(entry _ _ _).mp ap⟩
    · rintro ⟨ha,hb,p,hp,ap⟩
      exact ⟨ha,hb,⟨p,tr H hH p hp⟩,hp,(entry _ _ _).mpr ap⟩
  obtain_dep ⟨b,hb⟩ := g.inhabited
  have check a t (at' : Check_d M b a t) : Qval_d M B R z G t (e a) := by
    obtain_dep ⟨y,ty⟩ := name_value_l (R := R) (z := z) (U := G)
      (check_name_l M (check_range_l M hZF) (g.proper b hb).1 at')
    exact (Gval_d.unique_l O hZF g ⟨b,t,hb,at',ty⟩ (ground a)) ▸ ty
  obtain_dep ⟨V,pairs,readV⟩ := support_values_l hZF O g (g.proper b hb).1 supp e check
  have relOld s t (ht : M.mem t S) :
      Rd_entry_d (e s) (e t) L ↔ M.mem s S ∧ ∃ p, G p ∧ Entry_d M s p t := by
    constructor
    · intro st
      obtain_dep ⟨hs,_,p,hp,sp⟩ := (readL _ _).mp st
      obtain_dep ⟨p,_,pg,rfl⟩ := (trace p).mp hp
      exact ⟨(image_member_l e inj full).mp hs,p,pg,(old _ _ _).mpr sp⟩
    · rintro ⟨hs,p,pg,sp⟩
      exact (readL _ _).mpr ⟨(image_member_l e inj full).mpr hs,(image_member_l e inj full).mpr ht,
        e p,(trace _).mpr ⟨p,labels s p t ht sp,pg,rfl⟩,(old _ _ _).mp sp⟩
  -- 名称商的成员方程正好读取同一接受关系。
  have graphV : Wc_graph_d (e S) L V := by
    refine ⟨pairs,?_⟩
    intro a x ax
    obtain_dep ⟨t,ht,ta,tx⟩ := (readV a x).mp ax
    subst a
    refine ⟨(image_member_l e inj full).mpr ht, ?_, fun y => ?_⟩
    · intro a ha _
      obtain ⟨s,hs,rfl⟩ := (full S a).mp ha
      obtain_dep ⟨y,sy⟩ := name_value_l (R := R) (z := z) (U := G) ⟨S,hs,supp⟩
      exact ⟨y,(readV _ _).mpr ⟨s,hs,rfl,sy⟩⟩
    · constructor
      · intro yx
        obtain_dep ⟨s,p,sp,pg,sy⟩ := (qval_mem_l O hZF g tx).mp yx
        have hs := (supp_entry_l M supp ht sp).1
        exact ⟨e s,(image_member_l e inj full).mpr hs,
          (relOld s t ht).mpr ⟨hs,p,pg,sp⟩,(readV _ _).mpr ⟨s,hs,rfl,sy⟩⟩
      · rintro ⟨a,_,at',ay⟩
        obtain_dep ⟨s,hs,rfl,sy⟩ := (readV a y).mp ay
        obtain_dep ⟨_,p,pg,sp⟩ := (relOld s t ht).mp at'
        exact (qval_mem_l O hZF g tx).mpr ⟨s,p,sp,pg,sy⟩
  have ff (a : N.Domain) (y : (E).Domain) :
      (E).mem y a.val ↔ ∃ x : N.Domain, N.mem x a ∧ x.val = y :=
    ⟨fun hy => ⟨⟨y,tr a.val a.property y hy⟩,hy,rfl⟩,fun ⟨x,hx,eq⟩ => eq ▸ hx⟩
  have entries a y := image_entries_l (M := N) (N := E) Subtype.val ff graph.1 a y
  -- 传递性把内部图的域与值的全部成员读回扩张。
  have graphK : Wc_graph_d (e S) L K.val := by
    refine ⟨?_,?_⟩
    · intro p hp
      let p' : N.Domain := ⟨p,tr K.val K.property p hp⟩
      obtain_dep ⟨a,y,pa⟩ := graph.1 p' hp
      exact ⟨a.val,y.val,image_kpair_l Subtype.val ff pa⟩
    · intro a y ay
      obtain_dep ⟨a',y',ay',rfl,rfl⟩ := (entries a y).mp ay
      have step := graph.2 a' y' ay'
      refine ⟨step.1,?_,fun x => ?_⟩
      · intro b hb ba
        let b' : N.Domain := ⟨b,tr (e S) hS b hb⟩
        obtain_dep ⟨w,bw⟩ := step.2.1 b' hb ((rel b' a').mpr ba)
        exact ⟨w.val,(entry b' w K).mp bw⟩
      · constructor
        · intro xy
          let x' : N.Domain := ⟨x,tr y'.val y'.property x xy⟩
          obtain_dep ⟨b,hb,ba,bx⟩ := (step.2.2 x').mp xy
          exact ⟨b.val,hb,(rel b a').mp ba,(entry b x' K).mp bx⟩
        · rintro ⟨b,hb,ba,bx⟩
          obtain_dep ⟨b',x',bx',rfl,rfl⟩ := (entries b x).mp bx
          exact (step.2.2 x').mpr ⟨b',hb,(rel b' a').mpr ba,bx'⟩
  have fnK := (YesMetaZFC.SetTheory.Internal.rt_fn_l tr nU hE.1 S' T K).mp fn
  refine ⟨K.val,K.property,fnK.mono_target_l (tr T.val T.property),fun a y => Iff.trans ?_ (readV a y)⟩
  -- 两张实际图满足同一递归方程，故其条目由唯一性识别。
  have compare x y (ax : Rd_entry_d a x K.val) (ay : Rd_entry_d a y V) : x = y :=
    wc_value_unique_l hE.1 (ZF.separates_l hE) wfL ⟨K.val,graphK,ax⟩ ⟨V,graphV,ay⟩
  symm
  constructor
  · intro ay
    let a' : N.Domain := ⟨a,tr (e S) hS a (graphV.2 a y ay).1⟩
    obtain_dep ⟨x,_,ax⟩ := fn.2.1 a' (graphV.2 a y ay).1
    have ax' := (entry a' x K).mp ax
    exact compare _ _ ax' ay ▸ ax'
  · intro ay
    obtain ⟨t,ht,rfl⟩ := (full S a).mp (graphK.2 a y ay).1
    obtain_dep ⟨x,tx⟩ := name_value_l (R := R) (z := z) (U := G) ⟨S,ht,supp⟩
    have ax := (readV _ _).mpr ⟨t,ht,rfl,tx⟩
    exact (compare y x ay ax).symm ▸ ax

end YesMetaZFC.SetTheory.Stationary

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel LargeCardinal Internal
open YesMetaZFC.Model.Forcing.Internal
universe u

/-- 秩层内的实际名称支撑，其全部条件精确收集为同一秩中的集合。 -/
theorem np_labels_l {M : Structure.{u}} (hZF : M.Models ZF) {m V S : M.Domain}
    (rank : V_d (kp_pair_l (ZF.modelsKP hZF)) m V)
    (hS : M.mem S V) :
    ∃ D, M.mem D V ∧ ∀ p, M.mem p D ↔ ∃ t, M.mem t S ∧ ∃ s, Entry_d M s p t := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨α,A,hα,rankA,sub⟩ := (ZF.v_unfold_l I hZF rank S).mp hS
  have hA := ZF.v_mem_l I hZF rankA rank hα
  have trans := v_transitive_l I rankA
  let φ : UnarySchema 1 := { code := closedₛ Formula.existsMem (.bound 1) (.existsE (rd_entry0_m .newest (.bound 2) (.bound 1))) }
  let ρ : Env M 1 := ⟨fun _ => S, fun _ => S⟩
  have sat p : φ.denote ρ p ↔ ∃ t, M.mem t S ∧ ∃ s, Entry_d M s p t := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff,
      Formula.satisfies_exists_iff, rd_entry0_sat_l hZF.1]
    rfl
  obtain_dep ⟨D,sep⟩ := ZF.separation_exists_d hZF φ ρ A
  have labels p := (sep p).trans (and_congr_right fun _ => sat p)
  refine ⟨D,v_subset_mem_l I rank hA (fun p hp => ((labels p).mp hp).1),fun p => ?_⟩
  refine (labels p).trans ⟨And.right, fun h => ⟨?_,h⟩⟩
  obtain_dep ⟨t,ht,s,q,hq,hqt⟩ := h
  obtain_dep ⟨v,hvq,hpv⟩ := (kpair_union_l M hq p).mpr (Or.inr rfl)
  exact trans v (trans q (trans t (sub t ht) q hqt) v hvq) p hpv

variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m V)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
local_alias "E" => extension_l M Z P R P G
include hω rank carrier order generic

/-- O10 给出的同一个 P 包含每个地面低秩支撑的统一求值图。 -/
theorem fe_name_pool_l (measurable : Measurable_d I m)
    (e : M.Domain → (E).Domain) (inj : Function.Injective e)
    (full : ∀ a y, (E).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M P R P G a (e a))
    {A q C L U f : (E).Domain} (quot : Fe_quotient_d Z (G := G) e V A q C L)
    (iso : Wc_iso_d C L U f)
    (nU : Nonempty {x // (E).mem x U}) (native : (rt_model_l U nU).Models ZF)
    {S : M.Domain} (hS : M.mem S V) (supp : Supp_d M P S) :
    ∃ K, (E).mem K U ∧ Fn0_d (e S) U K ∧ ∀ a y, Rd_entry_d a y K ↔
      ∃ t, M.mem t S ∧ e t = a ∧ Qval_d M P R P G t y := by
  have O := ft_order_l Z carrier order
  have hE := preserves_zf_l O Z generic
  obtain_dep ⟨D,hD,labels⟩ := np_labels_l Z rank hS
  obtain_dep ⟨H,hH,trace⟩ := fe_bounded_generic_l hZFC hω rank carrier order generic measurable hE e inj full quot iso hD
  have fj := measurable_fully_jonsson_l hZFC hω measurable
  exact np_value_l Z O generic e inj full ground iso.transitive nU native supp
    (fun s p t ht sp => (labels p).mpr ⟨t,ht,s,sp⟩)
    (fe_ground_cover_l hZFC hω rank carrier order generic fj.2.1 fj.2.2.1 fj.2.2.2.1 hE e inj full quot iso hS) hH trace

/-- 每个地面低秩名称的真实商值都属于 O10 构造的 P。 -/
theorem fe_small_name_value_l (measurable : Measurable_d I m)
    (e : M.Domain → (E).Domain) (inj : Function.Injective e)
    (full : ∀ a y, (E).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M P R P G a (e a))
    {A q C L U f : (E).Domain} (quot : Fe_quotient_d Z (G := G) e V A q C L)
    (iso : Wc_iso_d C L U f)
    (nU : Nonempty {x // (E).mem x U}) (native : (rt_model_l U nU).Models ZF)
    {t : M.Domain} {y : (E).Domain} (ht : M.mem t V) (val : Qval_d M P R P G t y) :
    (E).mem y U := by
  obtain_dep ⟨S,hS,htS,supp⟩ := np_small_support_l Z rank (measurable.regular_l I Z).isLimitOrdinal ht (qval_name_l val)
  obtain_dep ⟨K,hK,_,read⟩ := fe_name_pool_l hZFC hω rank carrier order generic measurable e inj full ground
    quot iso nU native hS supp
  obtain_dep ⟨p,hp,hpK⟩ := (read (e t) y).mpr ⟨t,htS,rfl,val⟩
  obtain_dep ⟨v,hvp,hyv⟩ := (kpair_union_l E hp y).mpr (Or.inr rfl)
  exact iso.transitive v (iso.transitive p (iso.transitive K hK p hpK) v hvp) y hyv

end YesMetaZFC.SetTheory.Stationary

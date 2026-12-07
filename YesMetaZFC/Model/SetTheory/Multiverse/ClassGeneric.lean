import YesMetaZFC.Model.SetTheory.Multiverse.DefinedClasses
import YesMetaZFC.Model.SetTheory.Internal.Countable
import YesMetaZFC.Model.Forcing.Order.GenericTreeGround
import YesMetaZFC.SetTheory.Card.CountablePair

/-! # 可定义类力迫的内部泛型

在可数副本上，以观察者的全部公式码与副本参数枚举稠密迹。每个外部可定义
稠密类的标准公式都编译进入同一个内部枚举。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project InnerModel Internal Model.Forcing.Internal Model.SmallGraph
universe u

section Syntax
variable {H : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation H) (E : Extensional H)

private set_predicate Cg_eval_d / cg_eval_m (c w F z o q a x) in H using I,E :=
  ⟪∃ f ∈ F, Formula.satisfies_orderedPairMem_iff(z,x,f) ∧
    Formula.satisfies_orderedPairMem_iff(o,a,f) ∧ satisfies_sat_l(w,c,q,f)⟫

private set_predicate Cg_trace_d / cg_trace_m (c w F z o q a P A) in H using I,E :=
  ⟪∀ x, x ∈ A ↔ x ∈ P ∧ cg_eval_sat_l(c,w,F,z,o,q,a,x)⟫

private set_predicate Cg_item_d / cg_item_m (c w F z o P T t D) in H using I,E :=
  ⟪∃ q a A, kpair0_sat_l(t,q,a) ∧ cg_trace_sat_l(c,w,F,z,o,q,a,P,A) ∧
    (dense_set_sat_l(P,T,P,A) → Formula.satisfies_extensionalEq_iff_eq(D,A)) ∧
    (¬ dense_set_sat_l(P,T,P,A) → Formula.satisfies_extensionalEq_iff_eq(D,P))⟫
end Syntax

private theorem cg_trace_l (V : Mv_bg_m.{u}) (c F z o q a P : V.model.Domain) :
    ∃ A, Cg_trace_d V.pair_l c V.omega F z o q a P A := by
  let ρ : Env V.model 7 := ⟨fun i => [c,V.omega,F,z,o,q,a].get i,fun _ => a⟩
  let φ : UnarySchema 7 := {
    code := closedₛ (cg_eval_m (𝒞 := kpair_convention_l)
      (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest) }
  obtain_dep ⟨A,hA⟩ := ZF.separation_exists_d V.zf φ ρ P
  exact ⟨A,fun x => (hA x).trans (and_congr_right fun _ => readₛ cg_eval_sat_l V.pair_l V.zf.1 ..)⟩

private theorem cg_family_l (V : Mv_bg_m.{u}) (K : V.world_m) (count : K.countable_d V.omega)
    {P T C F z o : V.model.Domain} (O : Cond_order_d V.model P T P)
    (cC : Scode_d V.pair_l V.omega C) :
    ∃ (D e : V.model.Domain), (∀ A, V.model.mem A D → Dense_set_d V.model P T P A) ∧
      V.model.IsSetFunctionFromTo V.pair_l e V.omega D ∧ V.model.IsSetSurjectiveOnto V.pair_l e V.omega D ∧
      ∀ q a A, V.model.mem q C → V.model.mem a K.carrier →
        Cg_trace_d V.pair_l K.code V.omega F z o q a P A → Dense_set_d V.model P T P A → V.model.mem A D := by
  classical
  let J := V.pair_l
  let Z := V.zf
  let KP₀ := ZF.modelsKP Z
  obtain_dep ⟨X,hX⟩ := ZF.exists_cartesianProduct Z J C K.carrier
  obtain_dep ⟨Y,hY⟩ := ZF.exists_powerSet Z P
  have Pden : Dense_set_d V.model P T P P :=
    ⟨fun t ht => ⟨ht,fun eq => KP.mem_irrefl_d KP₀ P (eq ▸ ht)⟩,
      fun t ht ne => ⟨t,below_refl_l O ht ne,ht⟩⟩
  let ρ : Env V.model 7 := ⟨fun i => [K.code,V.omega,F,z,o,P,T].get i,fun _ => P⟩
  let φ : BinarySchema 7 := {
    code := closedₛ (cg_item_m (𝒞 := kpair_convention_l)
      (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest) }
  have item t D : φ.denote ρ t D ↔ Cg_item_d J K.code V.omega F z o P T t D :=
    readₛ cg_item_sat_l J Z.1 ..
  -- 用全条件域填入不稠密的条目，使整个公式参数积都能进入枚举。
  have total t (ht : V.model.mem t X) : ∃ D, φ.denote ρ t D := by
    obtain_dep ⟨q,_,a,_,pair⟩ := (hX t).mp ht
    obtain_dep ⟨A,hA⟩ := cg_trace_l V K.code F z o q a P
    by_cases h : Dense_set_d V.model P T P A
    · exact ⟨A,(item _ _).mpr ⟨q,a,A,pair,hA,fun _ => rfl,fun hn => (hn h).elim⟩⟩
    · exact ⟨P,(item _ _).mpr ⟨q,a,A,pair,hA,fun hp => (h hp).elim,fun _ => rfl⟩⟩
  have unique t D D' (h : φ.denote ρ t D) (h' : φ.denote ρ t D') : D = D' := by
    obtain_dep ⟨q,a,A,pair,trace,yes,no⟩ := (item _ _).mp h
    obtain_dep ⟨q',a',A',pair',trace',yes',no'⟩ := (item _ _).mp h'
    obtain ⟨rfl,rfl⟩ := J.injective pair pair'
    have eq := Z.1.eq_of_same_members A A' (fun x => (trace x).trans (trace' x).symm)
    subst A'
    by_cases hA : Dense_set_d V.model P T P A
    · exact (yes hA).trans (yes' hA).symm
    · exact (no hA).trans (no' hA).symm
  have dense t D (h : φ.denote ρ t D) : Dense_set_d V.model P T P D := by
    obtain_dep ⟨_,_,A,_,_,yes,no⟩ := (item _ _).mp h
    by_cases hA : Dense_set_d V.model P T P A
    · exact (yes hA).symm ▸ hA
    · exact (no hA).symm ▸ Pden
  obtain_dep ⟨v,hv,vp⟩ := ZF.exists_setFunctionFromTo_of_denote Z J φ ρ (source := X) (target := Y)
    total (fun t _ => unique t) (fun t D _ h => (hY D).mpr fun x hx => ((dense t D h).1 x hx).1)
  obtain_dep ⟨D,ran⟩ := ZF.exists_range_of_setFunction Z J hv.1 hv.2.1
  have vD : V.model.IsSetFunctionFromTo J v X D := ⟨hv.1,hv.2.1,fun t ht => by
    obtain_dep ⟨A,_,ta⟩ := hv.2.2 t ht
    exact ⟨A,(ran A).mpr ⟨t,ta⟩,ta⟩⟩
  obtain_dep ⟨q,n,F₀,k,_,hq,_,_⟩ := source_compile_l J Z V.natural (.truth : Formula 1 0) trivial
  obtain_dep ⟨a,ha⟩ := K.spec.2.1
  obtain_dep ⟨t,qt⟩ := J.total q a
  have ht : V.model.mem t X := (hX t).mpr ⟨q,(cC q).mpr ⟨n,F₀,k,hq⟩,a,ha,qt⟩
  obtain_dep ⟨i,hi⟩ := ZF.countable_product_l J Z V.natural (scode_countable_l J Z V.natural cC) count hX
  obtain_dep ⟨j,hj,back⟩ := ZF.injection_retract_l J Z hi (fun _ h => h) ht
  obtain_dep ⟨e,he,ep⟩ := ZF.exists_compositionFunction Z J hj vD
  refine_pack ⟨D,e,?_,he,?_,?_⟩
  · intro A hA
    obtain_dep ⟨t,ta⟩ := (ran A).mp hA
    exact dense t A ((vp _ _).mp ta).2
  · intro A hA
    obtain_dep ⟨t,ta⟩ := (ran A).mp hA
    obtain_dep ⟨n,hn,tn⟩ := hi.1.2.2 t ((vp _ _).mp ta).1
    exact ⟨n,hn,(ep n A).mpr ⟨hn,t,back t n tn,ta⟩⟩
  · intro q a A hq ha trace hd
    obtain_dep ⟨t,qt⟩ := J.total q a
    have ht := (hX t).mpr ⟨q,hq,a,ha,qt⟩
    have row := (item t A).mpr ⟨q,a,A,qt,trace,fun _ => rfl,fun hn => (hn hd).elim⟩
    exact (ran A).mpr ⟨t,(vp _ _).mpr ⟨ht,row⟩⟩

/-- 指定副本上的实际滤子同时遇到外部原模型中的每个可定义稠密类。 -/
theorem gh_cg_generic_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    {M : (gh_sg_m hw).world_m} (ext : Extensional M.native_l) (P : Mv_poset_m M w)
    (V : Mv_bg_m.{u+1}) (dc : Dc_d V.pair_l V.omega)
    (K : V.world_m) (count : K.countable_d V.omega) (e : K.native_l.Domain → M.native_l.Domain)
    (ei : Function.Injective e) (eo : Function.Surjective e)
    (em : ∀ x y, K.native_l.mem x y ↔ M.native_l.mem (e x) (e y)) :
    ∃ (Q H : V.model.Domain) (G : SG_set.{u}),
      (∀ x : K.native_l.Domain, V.model.mem x.val Q ↔ (gh_sg_m hw).model.mem (e x).val P.carrier) ∧
      V.model.MemberSubset Q K.carrier ∧ V.model.MemberSubset H Q ∧ P.generic_d G ∧
      ∀ x : K.native_l.Domain, V.model.mem x.val H ↔ (e x).val ∈ G := by
  let B := gh_sg_m hw
  let J := V.pair_l
  let Z := V.zf
  let Kp := ZF.modelsKP Z
  obtain_dep ⟨Q,hQ⟩ := gh_sg_def_carrier_l hw ext P.conditions K e eo em
  have qread (x : K.native_l.Domain) : V.model.mem x.val Q ↔ B.model.mem (e x).val P.carrier := by
    exact (hQ x.val).trans ⟨fun ⟨t,eq,h⟩ => (show t = x from Subtype.ext eq) ▸ h,
      fun h => ⟨x,rfl,h⟩⟩
  have inK x (hx : V.model.mem x Q) : V.model.mem x K.carrier := by
    obtain_dep ⟨t,eq,_⟩ := (hQ x).mp hx
    exact eq ▸ t.property
  have inM x (hx : B.model.mem x P.carrier) : B.model.mem x M.carrier := by
    obtain_dep ⟨_,_,_,_,h⟩ := P.conditions
    exact ((h x).mp hx).1
  obtain_dep ⟨v,hv⟩ := P.nonempty
  obtain_dep ⟨p,hp⟩ := eo ⟨v,inM v hv⟩
  have ph : V.model.mem p.val Q := (qread p).mpr ((congrArg Subtype.val hp).symm ▸ hv)
  obtain_dep ⟨_,R,_,Rread⟩ := gh_sg_def_rel_l hw ext P.relation K e eo em ⟨p.val,ph⟩
  have pre : Preord_d V.model Q R := by
    refine ⟨fun x hx => ?_,fun x y z hx hy hz xy yz => ?_⟩
    · let a : K.native_l.Domain := ⟨x,inK x hx⟩
      exact (Rread a a hx hx).mpr (P.refl _ ((qread a).mp hx))
    · let a : K.native_l.Domain := ⟨x,inK x hx⟩
      let b : K.native_l.Domain := ⟨y,inK y hy⟩
      let c : K.native_l.Domain := ⟨z,inK z hz⟩
      exact (Rread a c hx hz).mpr (P.trans _ _ _ ((Rread a b hx hy).mp xy) ((Rread b c hy hz).mp yz))
  obtain_dep ⟨T,Tread,O,_,_⟩ := preord_order_l Z pre
  have edges (x y : K.native_l.Domain) (hx : V.model.mem x.val Q) (hy : V.model.mem y.val Q) :
      V.model.PairMember J x.val y.val T ↔ B.model.PairMember B.pair_l (e x).val (e y).val P.order :=
    (Tread _ _).trans ((and_iff_right hx).trans ((and_iff_right hy).trans (Rread x y hx hy)))
  obtain_dep ⟨C,cC⟩ := scode_exists_l J Z V.natural
  obtain_dep ⟨F,hF⟩ := ZF.exists_functionSpace Z J V.omega K.carrier
  obtain_dep ⟨z,hz⟩ := num_exists_l Kp 0
  obtain_dep ⟨o,ho⟩ := num_exists_l Kp 1
  obtain_dep ⟨D,j,Dden,fn,onto,all⟩ := cg_family_l V K count (F := F) (z := z) (o := o) O cC
  have pull (A : SG_set.{u}) (ha : M.defines_d w A) (sub : B.model.MemberSubset A P.carrier)
      (dense : ∀ x, B.model.mem x P.carrier → ∃ y, B.model.mem y A ∧ B.model.PairMember B.pair_l y x P.order) :
      ∃ Y, V.model.mem Y D ∧ ∀ x : K.native_l.Domain, V.model.mem x.val Y ↔ B.model.mem (e x).val A := by
    obtain_dep ⟨a,φ,cl,src⟩ := gh_sg_def_source_l hw ext ha K e eo em
    obtain_dep ⟨q,l,R,r,v,hq,hv,sem⟩ := source_compile_l J Z V.natural φ cl
    have v₀ : v 0 = z := num_unique_l Z.1 (hv 0) hz
    have v₁ : v 1 = o := num_unique_l Z.1 (hv 1) ho
    obtain_dep ⟨Y,hY⟩ := cg_trace_l V K.code F z o q a.val Q
    have eval (x : K.native_l.Domain) : Cg_eval_d J K.code V.omega F z o q a.val x.val ↔ B.model.mem (e x).val A := by
      let ρ := (⟨fun _ => a,fun _ => a⟩ : Env K.native_l 1).push x
      have read f (hf : V.model.mem f F) (u₀ : V.model.PairMember J z x.val f)
          (u₁ : V.model.PairMember J o a.val f) : Satisfies_d J V.omega K.code q f ↔ B.model.mem (e x).val A := by
        have row (i : Fin 2) : V.model.PairMember J (v i) (ρ.bound i).val f := by
          have hi : i = 0 ∨ i = 1 := by omega
          rcases hi with rfl | rfl
          · exact v₀.symm ▸ u₀
          · exact v₁.symm ▸ u₁
        exact (satisfies_decode_l J Z.1 K.spec hq hF).trans
          ((sem K.carrier K.rel K.spec.2.1 F hF f hf ρ row).trans (src x))
      refine ⟨fun ⟨f,hf,u₀,u₁,hs⟩ => (read f hf u₀ u₁).mp hs,?_⟩
      intro h
      have vi : Function.Injective v := fun i j e => Fin.ext (num_injective_l Kp (hv i) (e.symm ▸ hv j))
      obtain_dep ⟨f,hf,rows⟩ := senv_params_l J Z hF K.spec.2.1 v (fun i => (ρ.bound i).val) vi
        (fun i => num_mem_l Z.1 V.natural (hv i)) (fun i => (ρ.bound i).property)
      have u₀ : V.model.PairMember J z x.val f := v₀ ▸ rows 0
      have u₁ : V.model.PairMember J o a.val f := v₁ ▸ rows 1
      exact ⟨f,hf,u₀,u₁,(read f hf u₀ u₁).mpr h⟩
    have Yread (x : K.native_l.Domain) : V.model.mem x.val Y ↔ B.model.mem (e x).val A :=
      (hY x.val).trans ((and_congr (qread x) (eval x)).trans ⟨And.right,fun h => ⟨sub _ h,h⟩⟩)
    have Yden : Dense_set_d V.model Q T Q Y := by
      refine ⟨fun x hx => ⟨((hY x).mp hx).1,fun eq => KP.mem_irrefl_d Kp Q (eq ▸ ((hY x).mp hx).1)⟩,?_⟩
      intro x hx _
      let t : K.native_l.Domain := ⟨x,inK x hx⟩
      obtain_dep ⟨y,hy,yx⟩ := dense _ ((qread t).mp hx)
      obtain_dep ⟨s,hs⟩ := eo ⟨y,inM y (sub _ hy)⟩
      have eq : (e s).val = y := congrArg (fun a : M.native_l.Domain => a.val) hs
      have sq := (qread s).mpr (eq.symm ▸ sub y hy)
      exact ⟨s.val,⟨sq,fun eq => KP.mem_irrefl_d Kp Q (eq ▸ sq),(edges s t sq hx).mpr (eq.symm ▸ yx)⟩,
        (Yread s).mpr (eq.symm ▸ hy)⟩
    exact ⟨Y,all q a.val Y ((cC q).mpr ⟨l,R,r,hq⟩) a.property hY Yden,Yread⟩
  obtain_dep ⟨H,pH,hH⟩ := countable_filter_l Z O V.natural dc Dden fn onto ph
  have sub : V.model.MemberSubset H Q := fun x hx => (hH.proper x hx).1
  obtain_dep ⟨G,hG⟩ := SG_set.separation P.carrier
    (fun x => ∃ p : K.native_l.Domain, V.model.mem p.val H ∧ (e p).val = x)
  have gread (x : K.native_l.Domain) : V.model.mem x.val H ↔ (e x).val ∈ G := by
    refine ⟨fun h => (hG _).mpr ⟨(qread x).mp (sub _ h),x,h,rfl⟩,?_⟩
    rintro h
    obtain_dep ⟨_,p,hp,eq⟩ := (hG _).mp h
    exact (ei (Subtype.ext eq)) ▸ hp
  refine_pack ⟨Q,H,G,qread,inK,sub,⟨fun x hx => ((hG x).mp hx).1,⟨(e p).val,(gread p).mp pH⟩,?_,?_,?_⟩,gread⟩
  · intro x y xG xy
    obtain_dep ⟨_,a,ha,rfl⟩ := (hG x).mp xG
    have hy := (P.bounds _ _ xy).2
    obtain_dep ⟨b,hb⟩ := eo ⟨y,inM y hy⟩
    have eq : (e b).val = y := congrArg (fun a : M.native_l.Domain => a.val) hb
    have bQ := (qread b).mpr (eq.symm ▸ hy)
    have ab := (edges a b (sub _ ha) bQ).mpr (eq.symm ▸ xy)
    exact eq ▸ (gread b).mp (hH.upward a.val b.val ha bQ ab)
  · intro x y xG yG
    obtain_dep ⟨_,a,ha,rfl⟩ := (hG x).mp xG
    obtain_dep ⟨_,b,hb,rfl⟩ := (hG y).mp yG
    obtain_dep ⟨t,ht,ta,tb⟩ := hH.directed a.val b.val ha hb
    let q : K.native_l.Domain := ⟨t,inK t (sub t ht)⟩
    exact ⟨(e q).val,(gread q).mp ht,(edges q a (sub _ ht) (sub _ ha)).mp ta,
      (edges q b (sub _ ht) (sub _ hb)).mp tb⟩
  · intro A ha subA den
    obtain_dep ⟨Y,hY,Yread⟩ := pull A ha subA den
    obtain_dep ⟨t,ht,tY⟩ := hH.meets p.val pH Y hY (fun q hq => (Dden Y hY).2 q hq.1 hq.2.1)
    let q : K.native_l.Domain := ⟨t,inK t (sub t ht)⟩
    exact ⟨(e q).val,(gread q).mp ht,(Yread q).mp tY⟩

end YesMetaZFC.SetTheory.Multiverse

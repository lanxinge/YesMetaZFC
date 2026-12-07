import YesMetaZFC.Model.Forcing.Boolean.GenericName
import YesMetaZFC.Model.Forcing.CCC.Basic
import YesMetaZFC.Model.Forcing.Iteration.Names.Generic
import YesMetaZFC.Model.Forcing.Extension.Choice
import YesMetaZFC.Model.Forcing.Boolean.RegularValues
import YesMetaZFC.Model.Forcing.Boolean.ConditionValue
import YesMetaZFC.SetTheory.Boolean.Adjoint
import YesMetaZFC.SetTheory.Boolean.Interval

section _merged_0_IntermediateQuotient
/-! # 在原小泛型扩张中构造商条件集

先在 M[H] 中分离 H 所命中的旧正则开集，再分离与它们的全部嵌入像相容的
旧目标正条件。商载体实际属于 M[H]；不在较大的扩张中代造这个集合。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

theorem image_cmp_l (hZF : M.Models ZF) (hN : Extensional N)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ c, M.mem c a ∧ j c = y) {B R z p q : M.Domain} :
    Cmp_d N (j B) (j R) (j z) (j p) (j q) ↔ Cmp_d M B R z p q := by
  have entry := image_entry_iff_l j inj full (KP.exists_pair (ZF.modelsKP hZF)) hN
  constructor
  · rintro ⟨r,hr,rq⟩
    obtain ⟨s,hs,rfl⟩ := (full B r).mp hr.1
    exact ⟨s,⟨hs,fun eq => hr.2.1 (congrArg j eq),(entry s p R).mpr hr.2.2⟩,(entry s q R).mpr rq⟩
  · rintro ⟨r,hr,rq⟩
    exact ⟨j r,⟨(image_member_l j inj full).mpr hr.1,fun eq => hr.2.1 (inj eq),
      (entry r p R).mp hr.2.2⟩,(entry r q R).mp rq⟩

noncomputable def Qread_d (j : M.Domain → N.Domain) (H : M.Domain → Prop) (A L V d J : M.Domain) (D : N.Domain) : Prop :=
  ∀ x, N.mem x D ↔ ∃ q, M.mem q L ∧ q ≠ d ∧ j q = x ∧
    ∀ a y, M.mem a A → (∃ r, H r ∧ M.mem r a) → Entry_d M a y J → Cmp_d M L V d q y

theorem Qread_d.order_l (hZF : M.Models ZF) (hN : Extensional N)
    {j : M.Domain → N.Domain} (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ c, M.mem c a ∧ j c = y)
    {H : M.Domain → Prop} {A L V d J : M.Domain} {D : N.Domain}
    (read : Qread_d j H A L V d J D) (O : Cond_order_d M L V d) : Cond_order_d N D (j V) (j d) := by
  have entry := image_entry_iff_l j inj full (KP.exists_pair (ZF.modelsKP hZF)) hN
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain_dep ⟨q,hq,_,rfl,_⟩ := (read x).mp hx
    exact (entry q q V).mp (O.refl q hq)
  · intro x y z hx hy hz xy yz
    obtain_dep ⟨a,ha,_,rfl,_⟩ := (read x).mp hx
    obtain_dep ⟨b,hb,_,rfl,_⟩ := (read y).mp hy
    obtain_dep ⟨c,hc,_,rfl,_⟩ := (read z).mp hz
    exact (entry a c V).mp (O.trans a b c ha hb hc ((entry a b V).mpr xy) ((entry b c V).mpr yz))
  · intro x hx xd
    obtain_dep ⟨q,hq,_,rfl,_⟩ := (read x).mp hx
    exact congrArg j (O.zero q hq ((entry q d V).mpr xd))

variable (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

theorem quotient_intermediate_l {Q T w A L V d J : M.Domain} (O : Cond_order_d M Q T w)
    {H : M.Domain → Prop} (generic : Generic_d M Q T w H) (fn : M.IsSetFunctionFromTo I J A L) :
    ∃ c, H c ∧ ∃ j : M.Domain → (extension_l M hZF Q T w H).Domain, Function.Injective j ∧
      (∀ a y, (extension_l M hZF Q T w H).mem y (j a) ↔ ∃ c, M.mem c a ∧ j c = y) ∧
      (∀ a t, Check_d M c a t → Qval_d M Q T w H t (j a)) ∧
      ∃ D : (extension_l M hZF Q T w H).Domain, Qread_d j H A L V d J D := by
  let E := extension_l M hZF Q T w H
  have hE : E.Models ZF := preserves_zf_l O hZF generic
  obtain_dep ⟨b,hb⟩ := generic.inhabited
  obtain ⟨γ,name⟩ := gname_exists_l hZF (generic.proper b hb).1
  obtain_dep ⟨Y,value⟩ := name_value_l (R := T) (z := w) (U := H) name.1
  obtain_dep ⟨j,checks,full,inj⟩ := check_map_l O hZF generic hb
  have ground := gname_value_l hZF O generic name value j checks
  have hy r : E.mem (j r) Y ↔ H r :=
    (ground (j r)).trans ⟨fun ⟨s,hs,eq⟩ => inj eq ▸ hs,fun hr => ⟨r,hr,rfl⟩⟩
  let ρ : Env E 1 := ⟨fun _ => Y,fun _ => Y⟩
  let φ : UnarySchema 1 := { code := closedₛ .existsE (.conj (.mem .newest (.bound 1)) (.mem .newest (.bound 2))) }
  obtain_dep ⟨W,members⟩ := ZF.separation_exists_d hE φ ρ (j A)
  have member x : E.mem x W ↔ E.mem x (j A) ∧ ∃ r, E.mem r x ∧ E.mem r Y := by
    have h := members x
    simp only [schema_read, φ,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff] at h
    exact h
  have oldMember a : E.mem (j a) W ↔ M.mem a A ∧ ∃ r, H r ∧ M.mem r a := by
    apply (member (j a)).trans
    apply and_congr (image_member_l j inj full)
    constructor
    · rintro ⟨x,hx,hY⟩
      obtain ⟨r,ra,rfl⟩ := (full a x).mp hx
      exact ⟨r,(hy r).mp hY,ra⟩
    · rintro ⟨r,hr,ra⟩
      exact ⟨j r,(full a (j r)).mpr ⟨r,ra,rfl⟩,(hy r).mpr hr⟩
  let η : Env E 5 := ⟨fun i => [j L,j V,j d,j J,W].get i,fun _ => Y⟩
  let ψ : UnarySchema 5 := { code := closedₛ set[6] ⟪
    ⌜(.newest : Term 6)⌝ₛ ≠ ⌜(.bound 3 : Term 6)⌝ₛ ∧
    (∀ a ∈ ⌜(.bound 5 : Term 6)⌝ₛ, ∀ y, ⌜entry_m⌝ₚ(a,y,⌜(.bound 4 : Term 6)⌝ₛ) →
      ⌜cmp_m⌝ₚ(⌜(.bound 1 : Term 6)⌝ₛ,⌜(.bound 2 : Term 6)⌝ₛ,⌜(.bound 3 : Term 6)⌝ₛ,⌜(.newest : Term 6)⌝ₛ,y))⟫ }
  obtain_dep ⟨D,conditions⟩ := ZF.separation_exists_d hE ψ η (j L)
  have read x : E.mem x D ↔ E.mem x (j L) ∧ x ≠ j d ∧
      ∀ a, E.mem a W → ∀ y, Entry_d E a y (j J) → Cmp_d E (j L) (j V) (j d) x y := by
    apply (conditions x).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, ψ,Formula.satisfies_conj_iff,Formula.extensionalNe,Formula.satisfies_neg_iff,
      Formula.satisfies_extensionalEq_iff_eq hE.1,Formula.satisfies_forallMem_iff,Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff,entry_sat_l E hE.1,cmp_sat_l E hE.1,Definitional.Term.eval_weaken]
    rfl
  have entry := image_entry_iff_l j inj full (KP.exists_pair (ZF.modelsKP hZF)) hE.1
  have imageFn := image_function_l (hEN := hE.1) (hPN := KP.exists_pair (ZF.modelsKP hE)) j inj full fn
  refine_pack ⟨b,hb,j,inj,full,checks,D,fun x => (read x).trans ⟨?_,?_⟩⟩
  · rintro ⟨hx,hz,compat⟩
    obtain ⟨q,hq,rfl⟩ := (full L x).mp hx
    refine ⟨q,hq,fun eq => hz (congrArg j eq),rfl,fun a y ha hit ay => ?_⟩
    exact (image_cmp_l hZF hE.1 j inj full).mp
      (compat (j a) ((oldMember a).mpr ⟨ha,hit⟩) (j y) ((entry a y J).mp ay))
  · rintro ⟨q,hq,hz,rfl,compat⟩
    refine ⟨(image_member_l j inj full).mpr hq,fun eq => hz (inj eq),fun a ha y ay => ?_⟩
    obtain ⟨s,hs,rfl⟩ := (full A a).mp ((member a).mp ha).1
    obtain ⟨t,_,rfl⟩ := (full L y).mp (imageFn.output_mem_of_pairMember ay)
    exact (image_cmp_l hZF hE.1 j inj full).mpr (compat s t hs ((oldMember s).mp ha).2 ((entry s t J).mpr ay))

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_IntermediateQuotient

section _merged_1_QuotientProjection
/-! # 商条件的规范投影判据

伴随律将目标中的相容性化为源中的相容性。对于实际正则开泛型，
与全部被接受元素相容等价于自身被接受，从而消去商定义中的全称相容条件。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u v
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

theorem boolean_cmp_meet_l {A R z a b m : M.Domain} (h : BooleanZF.Boolean_d I A R z)
    (meet : BooleanZF.Meet_d I A R a b m) : Cmp_d M A R z a b ↔ m ≠ z := by
  constructor
  · rintro ⟨r,hr,rb⟩ eq
    have rm := (meet.2 r hr.1).mpr ⟨hr.2.2,rb⟩
    exact hr.2.1 (h.order.antisymm r z hr.1 h.bot_mem (eq ▸ rm) (h.bot_le r hr.1))
  · intro nz
    have bounds := BooleanZF.meet_bounds_d I h.order meet
    exact ⟨m,⟨meet.1,nz,bounds.1⟩,bounds.2⟩

theorem badj_cmp_l {A R z B S w F b a c y : M.Domain}
    (L : BooleanZF.Boolean_d I A R z) (K : BooleanZF.Boolean_d I B S w)
    (h : BooleanZF.Bh_d I A R z B S w F) (ba : BooleanZF.Badj_d I A R B S F b a)
    (cy : Entry_d M c y F) : Cmp_d M B S w b y ↔ Cmp_d M A R z a c := by
  have hc := h.function.input_mem_of_pairMember cy
  have hy := h.function.output_mem_of_pairMember cy
  obtain_dep ⟨n,cn⟩ := L.imp c z hc L.bot_mem
  obtain_dep ⟨t,ht,nt⟩ := h.function.2.2 n cn.1
  have yt := h.neg c n y t cy nt cn
  obtain_dep ⟨m,bm⟩ := K.meet b y ba.1 hy
  obtain_dep ⟨d,ad⟩ := L.meet a c ba.2.1 hc
  obtain_dep ⟨y',ty⟩ := K.imp t w ht K.bot_mem
  have ty : BooleanZF.Imp_d I B S t w y := K.double_neg y t y' hy yt ty ▸ ty
  obtain_dep ⟨c',nc⟩ := L.imp n z cn.1 L.bot_mem
  have nc : BooleanZF.Imp_d I A R n z c := L.double_neg c n c' hc cn nc ▸ nc
  have zeros : m = w ↔ d = z :=
    (K.neg_test_l I ba.1 ht ty bm).symm.trans ((ba.2.2 n t nt).trans (L.neg_test_l I ba.2.1 cn.1 nc ad))
  exact (boolean_cmp_meet_l hZF K bm).trans ((not_congr zeros).trans (boolean_cmp_meet_l hZF L ad).symm)

variable {Q T w K S e : M.Domain} (O : Cond_order_d M Q T w)
  (family : ∀ a, M.mem a K ↔ Ropen_d Q T w a)
  (order : ∀ a b, Entry_d M a b S ↔ M.mem a K ∧ M.mem b K ∧ M.MemberSubset a b)
  (algebra : BooleanZF.Boolean_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) K S e)
  (empty : ∀ q, ¬ M.mem q e)
  {H : M.Domain → Prop} (generic : Generic_d M Q T w H)
include O family order algebra empty generic

omit O in
theorem ropen_hit_cmp_l {a b : M.Domain} (ha : M.mem a K) (hb : M.mem b K)
    (hitA : ∃ q, H q ∧ M.mem q a) (hitB : ∃ q, H q ∧ M.mem q b) : Cmp_d M K S e a b := by
  obtain_dep ⟨m,meet⟩ := algebra.meet a b ha hb
  have inter := ropen_meet_values_l hZF family order algebra ha hb meet
  obtain_dep ⟨q,_,qm⟩ := (ropen_hit_inter_l ((family a).mp ha) ((family b).mp hb) inter generic).mpr ⟨hitA,hitB⟩
  exact (boolean_cmp_meet_l hZF algebra meet).mpr (fun eq => empty q (eq ▸ qm))

theorem ropen_hit_iff_all_cmp_l {a : M.Domain} (ha : M.mem a K) :
    (∃ q, H q ∧ M.mem q a) ↔ ∀ c, M.mem c K → (∃ q, H q ∧ M.mem q c) → Cmp_d M K S e a c := by
  refine ⟨fun hit c hc hhit => ropen_hit_cmp_l hZF family order algebra empty generic ha hc hit hhit,?_⟩
  intro all
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨n,neg⟩ := algebra.imp a e ha algebra.bot_mem
  have hit := (ropen_hit_neg_l hZF O family order generic algebra empty ha neg).mpr no
  obtain_dep ⟨r,hr,rn⟩ := all n neg.1 hit
  exact hr.2.1 (algebra.disjoint_l I ha hr.1 neg hr.2.2 rn)

theorem ropen_interval_hit_neg_l {u A a n : M.Domain} (interval : BooleanZF.Bi_d I K S u A)
    (hit : ∃ q, H q ∧ M.mem q u) (ha : M.mem a A) (neg : BooleanZF.Imp_d I A S a e n) :
    (∃ q, H q ∧ M.mem q n) ↔ ¬ ∃ q, H q ∧ M.mem q a := by
  obtain_dep ⟨v,av⟩ := algebra.imp a e ((interval.carrier a).mp ha).1 algebra.bot_mem
  obtain_dep ⟨m,meet⟩ := algebra.meet u v interval.bound av.1
  have eq := (interval.imp_l I algebra ha av meet).unique_l I (interval.boolean_l I algebra).order neg
  subst m
  have inter := ropen_meet_values_l hZF family order algebra interval.bound av.1 meet
  exact (ropen_hit_inter_l ((family u).mp interval.bound) ((family v).mp av.1) inter generic).trans
    ((and_iff_right hit).trans (ropen_hit_neg_l hZF O family order generic algebra empty ((interval.carrier a).mp ha).1 av))

theorem ropen_interval_hit_iff_all_cmp_l {u A a : M.Domain} (interval : BooleanZF.Bi_d I K S u A)
    (hit : ∃ q, H q ∧ M.mem q u) (ha : M.mem a A) :
    (∃ q, H q ∧ M.mem q a) ↔ ∀ c, M.mem c A → (∃ q, H q ∧ M.mem q c) → Cmp_d M A S e a c := by
  have L := interval.boolean_l I algebra
  constructor
  · intro hhit c hc chit
    obtain_dep ⟨m,meet⟩ := L.meet a c ha hc
    have global := (interval.meet_l I algebra ha hc).mp meet
    have cmp := ropen_hit_cmp_l hZF family order algebra empty generic
      ((interval.carrier a).mp ha).1 ((interval.carrier c).mp hc).1 hhit chit
    exact (boolean_cmp_meet_l hZF L meet).mpr ((boolean_cmp_meet_l hZF algebra global).mp cmp)
  · intro all
    apply Classical.byContradiction
    intro no
    obtain_dep ⟨n,neg⟩ := L.imp a e ha L.bot_mem
    have nhit := (ropen_interval_hit_neg_l hZF O family order algebra empty generic interval hit ha neg).mpr no
    obtain_dep ⟨r,hr,rn⟩ := all n neg.1 nhit
    exact hr.2.1 (L.disjoint_l I ha hr.1 neg hr.2.2 rn)

theorem Qread_d.projection_l {N : Structure.{v}} {j : M.Domain → N.Domain} (inj : Function.Injective j)
    {u A L V d J x a : M.Domain} {D : N.Domain} (interval : BooleanZF.Bi_d I K S u A)
    (hit : ∃ q, H q ∧ M.mem q u) (target : BooleanZF.Boolean_d I L V d)
    (hom : BooleanZF.Bh_d I A S e L V d J) (read : Qread_d j H A L V d J D)
    (xa : BooleanZF.Badj_d I A S L V J x a) :
    N.mem (j x) D ↔ x ≠ d ∧ ∃ q, H q ∧ M.mem q a := by
  have source := interval.boolean_l I algebra
  have accept := ropen_interval_hit_iff_all_cmp_l hZF O family order algebra empty generic interval hit xa.2.1
  constructor
  · intro hx
    obtain_dep ⟨y,_,yz,eq,all⟩ := (read (j x)).mp hx
    have eq := inj eq
    subst y
    refine ⟨yz,accept.mpr (fun c hc chit => ?_)⟩
    obtain_dep ⟨v,_,cv⟩ := hom.function.2.2 c hc
    exact (badj_cmp_l hZF source target hom xa cv).mp (all c v hc chit cv)
  · rintro ⟨nz,hitA⟩
    exact (read (j x)).mpr ⟨x,xa.1,nz,rfl,fun c v hc chit cv =>
      (badj_cmp_l hZF source target hom xa cv).mpr (accept.mp hitA c hc chit)⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_QuotientProjection

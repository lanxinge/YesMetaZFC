import YesMetaZFC.SetTheory.Ideal.WeakSuccessor
import YesMetaZFC.Model.Forcing.Extension.WeakCollection
import YesMetaZFC.Model.Forcing.External.ZFCBase

/-! # 泛型解释扩张中的实际有界良基关系 -/
namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel Model.Forcing Model.Forcing.Internal Model.SmallGraph
universe u
variable {M : Structure.{u}}

private theorem il_empty_name_l (kp : M.Models KP) (Q : M.Domain) : ∃ t, Name_d M Q t := by
  obtain_dep ⟨e,he⟩ := KP.exists_empty kp
  exact ⟨e,name_empty_l M (KP.exists_pair kp) Q e he⟩

/-- 弱地模型全部实际名称的原小图解释域。 -/
noncomputable def il_weak_names_l (kp : M.Models KP) (wf : _root_.WellFounded M.mem) (Q : M.Domain) :
    Name_domain_l.{u,u} M.Domain :=
  name_domain_l M wf (ground_setlike_l M) Q (il_empty_name_l kp Q)

/-- 每个地面对象的检查名字在同一实际滤子下取规范坍塌值。 -/
theorem il_weak_ground_image_l (kp : M.Models KP) (sep : Sep_schema_d M)
    (wf : _root_.WellFounded M.mem) {Q b : M.Domain} {U : M.Domain → Prop} (bQ : M.mem b Q) (hb : U b) :
    let E := ext_structure_l (il_weak_names_l kp wf Q) U
    ∃ e : M.Domain → E.Domain, (∀ a, (e a).val = ground_map_l M wf a) ∧ Function.Injective e ∧
      ∀ a x, E.mem x (e a) ↔ ∃ y, M.mem y a ∧ e y = x := by
  let W := il_weak_names_l kp wf Q
  let E := ext_structure_l W U
  have ind : Mem_ind_d M := fun _ _ step a => wf.induction a step
  have old a : Ext_l W U (ground_map_l M wf a) := by
    obtain_dep ⟨s,hs,_,_⟩ := check_weak_l M kp sep ind bQ a
    exact (ext_iff_l M wf (ground_setlike_l M) Q (il_empty_name_l kp Q) U _).mpr
      ⟨s,check_ground_val_l M kp sep wf bQ hb hs⟩
  let e (a : M.Domain) : E.Domain := ⟨ground_map_l M wf a,old a⟩
  refine ⟨e,fun _ => rfl,fun _ _ h => ground_map_injective_l M wf kp.1 (congrArg Subtype.val h),fun a x => ?_⟩
  exact (ground_map_full_l M wf a x.val).trans (exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun h => Subtype.ext (show (e _).val = x.val from h),congrArg Subtype.val⟩)

/-- 有界证书收集保持 KP，地面的归纳集用同一批检查名称搬运。 -/
theorem il_weak_kp_l (kp : M.Models KP) (sep : Sep_schema_d M) (wf : _root_.WellFounded M.mem)
    {Q R z : M.Domain} (O : Cond_order_d M Q R z) {U : M.Domain → Prop} (g : Generic_d M Q R z U) :
    (ext_structure_l (il_weak_names_l kp wf Q) U).Models KP := by
  let W := il_weak_names_l kp wf Q
  let E := ext_structure_l W U
  let K := ground_setlike_l M
  have empty := il_empty_name_l kp Q
  have hE := ext_extensional_l W U
  have ⟨ext,zero,reg⟩ := ext_zfc_base_l W U
  have sepE : Sep_schema_d E := val_separation_l kp sep wf K empty O g
  refine ⟨hE,fun s hs => ?_⟩
  cases hs with
  | extensionality => exact ext
  | emptySet => exact zero
  | pairing =>
    apply (Structure.satisfiesSentence_iff E _).mpr
    intro f
    simpa only [Axioms.pairing,Sentence.ofFormula,Formula.satisfies_forall_iff,Formula.satisfies_exists_iff,
      Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,Formula.satisfies_disj_iff,
      Formula.satisfies_extensionalEq_iff_eq hE,Definitional.Term.eval_newest,Definitional.Term.eval_weaken,
      Pair_d] using! val_pair_l kp wf K empty g
  | union =>
    apply (Structure.satisfiesSentence_iff E _).mpr
    intro f
    simpa only [Axioms.union,Sentence.ofFormula,Formula.satisfies_forall_iff,Formula.satisfies_exists_iff,
      Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,Formula.satisfies_existsMem_iff,
      Definitional.Term.eval_newest,Definitional.Term.eval_weaken] using! val_union_l kp sep wf K empty g
  | infinity =>
    obtain_dep ⟨b,hb⟩ := g.inhabited
    obtain_dep ⟨e,_,inj,full⟩ := il_weak_ground_image_l kp sep wf (g.proper b hb).1 hb
    have mem {x y} := image_member_l e inj full (a := x) (b := y)
    obtain_dep ⟨A,⟨o,oe,oA⟩,next⟩ := KP.exists_inductive kp
    have ind : E.IsInductive (e A) := by
      refine ⟨⟨e o,fun x h => ?_,mem.mpr oA⟩,?_⟩
      · obtain_dep ⟨v,vo,_⟩ := (full o x).mp h
        exact oe v vo
      · intro x hx
        obtain ⟨v,vA,rfl⟩ := (full A x).mp hx
        obtain_dep ⟨w,sw,wA⟩ := next v vA
        refine ⟨e w,fun y => ?_,mem.mpr wA⟩
        constructor
        · intro h
          obtain ⟨a,aw,rfl⟩ := (full w y).mp h
          exact ((sw a).mp aw).elim (fun h => .inl (mem.mpr h)) (fun h => .inr
            (congrArg e (kp.1.eq_of_same_members _ _ h) ▸ fun _ => Iff.rfl))
        · intro h
          rcases h with h | h
          · obtain ⟨a,av,rfl⟩ := (full v y).mp h
            exact mem.mpr ((sw a).mpr (.inl av))
          · exact (hE.eq_of_same_members _ _ h).symm ▸ mem.mpr ((sw v).mpr (.inr fun _ => Iff.rfl))
    exact (Structure.satisfiesSentence_iff E _).mpr fun f => (Axioms.satisfies_infinity_iff f).mpr ⟨e A,ind⟩
  | foundation => exact reg
  | separation φ =>
    exact (Structure.satisfiesSentence_iff E _).mpr fun f =>
      (Formula.satisfies_forallClosure_iff f (Axioms.Schema.separationCore φ.toUnarySchema)).mpr fun a =>
      (Axioms.Schema.separation_sat_iff_d ⟨a,f⟩ φ.toUnarySchema).mpr (sepE φ.toUnarySchema ⟨a,f⟩)
  | collection φ =>
    exact (Structure.satisfiesSentence_iff E _).mpr fun f =>
      (Formula.satisfies_forallClosure_iff f (Axioms.Schema.collectionCore φ.toBinarySchema)).mpr fun a =>
      (Axioms.Schema.collection_sat_iff_d ⟨a,f⟩ φ.toBinarySchema).mpr (val_collection_l kp sep wf K empty O g φ ⟨a,f⟩)

/-- 原集合在弱解释扩张中有实际幂集，包含该扩张的全部命名子集。 -/
theorem il_weak_ground_power_l (kp : M.Models KP) (sep : Sep_schema_d M)
    (power : ∀ X, ∃ P, M.IsPowerSetOf P X) (wf : _root_.WellFounded M.mem)
    {Q R z b : M.Domain} (O : Cond_order_d M Q R z) {U : M.Domain → Prop}
    (gen : Generic_d M Q R z U) (hb : U b) (A : M.Domain) :
    let E := ext_structure_l (il_weak_names_l kp wf Q) U
    ∃ a P : E.Domain, a.val = ground_map_l M wf A ∧ E.IsPowerSetOf P a := by
  let N := il_weak_names_l kp wf Q
  let E := ext_structure_l N U
  let i := ground_map_l M wf
  have eval x : Ext_l N U x ↔ ∃ τ, Val_d M Q U τ x :=
    ext_iff_l M wf (ground_setlike_l M) Q (il_empty_name_l kp Q) U x
  have ind : Mem_ind_d M := fun _ _ step a => wf.induction a step
  have bQ := (gen.proper b hb).1
  obtain_dep ⟨s,hs,_,_⟩ := check_weak_l M kp sep ind bQ A
  let a : E.Domain := ⟨i A,(eval (i A)).mpr ⟨s,check_ground_val_l M kp sep wf bQ hb hs⟩⟩
  obtain_dep ⟨t,W,w,read⟩ := check_powerset_name_l kp sep power wf O gen hb (A := A)
  let P : E.Domain := ⟨W,(eval W).mpr ⟨t,w⟩⟩
  refine ⟨a,P,rfl,fun Y => (read Y.val).trans ⟨?_,?_⟩⟩
  · exact fun h x hx => h.2 x.val hx
  · intro h
    refine ⟨(eval Y.val).mp Y.property,fun x hx => ?_⟩
    let y : E.Domain := ⟨x,ext_transitive_l N U Y.property hx⟩
    exact h y hx

section
variable (hE : Extensional M)

private set_predicate Il_quot_code_d / il_quot_code_m (Q R T C w p) in M using hE :=
  ⟪∃ g ∈ C, ∃ f ∈ C, kpair0_sat_l(w,g,f) ∧ il_desc_condition_sat_l(Q,R,T,f,g,p)⟫

end

/-- 用地面代表对的检查名字直接形成比较关系，所需集合仅为有界乘积。 -/
theorem il_weak_comparison_name_l (kp : M.Models KP) (sep : Sep_schema_d M)
    (wf : _root_.WellFounded M.mem) {Q R b T C : M.Domain}
    (O : Cond_order_d M Q R Q) {U : M.Domain → Prop} (gen : Generic_d M Q R Q U) (hb : U b) :
    let E := ext_structure_l (il_weak_names_l kp wf Q) U
    ∃ (e : M.Domain → E.Domain) (S : E.Domain),
      (∀ a, (e a).val = ground_map_l M wf a) ∧
      (∀ a x, E.mem x (e a) ↔ ∃ y, M.mem y a ∧ e y = x) ∧
      (∀ w, E.mem w S → ∃ g f, M.mem g C ∧ M.mem f C ∧ KPair_d E w (e g) (e f)) ∧
      (∀ g f, Rd_entry_d (M := E) (e g) (e f) S ↔ M.mem g C ∧ M.mem f C ∧
        ∃ q, U q ∧ ∀ x, M.mem x q → ∃ y z, Rd_entry_d x y f ∧ Rd_entry_d x z g ∧ Rd_entry_d z y T) := by
  let N := il_weak_names_l kp wf Q
  let E := ext_structure_l N U
  let V := sg_structure.{u}
  let i := ground_map_l M wf
  have eval x : Ext_l N U x ↔ ∃ τ, Val_d M Q U τ x :=
    ext_iff_l M wf (ground_setlike_l M) Q (il_empty_name_l kp Q) U x
  obtain_dep ⟨e,emap,ei,full⟩ := il_weak_ground_image_l kp sep wf (gen.proper b hb).1 hb
  have extfull (a : E.Domain) (y : V.Domain) : V.mem y a.val ↔ ∃ x : E.Domain, E.mem x a ∧ x.val = y :=
    ⟨fun h => ⟨⟨y,ext_transitive_l N U a.property h⟩,h,rfl⟩,fun ⟨x,h,e⟩ => by
      rw [← e]
      exact h⟩
  have ifull a y : V.mem y (i a) ↔ ∃ x, M.mem x a ∧ i x = y := ground_map_full_l M wf a y
  have ii := ground_map_injective_l M wf kp.1
  obtain_dep ⟨P,hP⟩ := KP.kprod_exists_l kp C C
  let ρ : Env M 4 := ⟨fun j => [Q,R,T,C].get j,fun _ => Q⟩
  let φ : BinarySchema 4 := {
    code := closedₛ il_quot_code_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest }
  have sat w p : φ.denote ρ w p ↔ ∃ g, M.mem g C ∧ ∃ f, M.mem f C ∧
      KPair_d M w g f ∧ Il_desc_condition_d Q R T f g p := readₛ il_quot_code_sat_l kp.1 ((ρ.push w).push p) ..
  obtain_dep ⟨τ,G,hG,read⟩ := check_subset_name_l kp sep wf (A := P) gen hb φ ρ
  let S : E.Domain := ⟨G,(eval G).mpr ⟨τ,hG⟩⟩
  have rel g f : Rd_entry_d (M := E) (e g) (e f) S ↔ M.mem g C ∧ M.mem f C ∧
      ∃ q, U q ∧ ∀ x, M.mem x q → ∃ y z, Rd_entry_d x y f ∧ Rd_entry_d x z g ∧ Rd_entry_d z y T := by
    constructor
    · rintro ⟨w,c,h⟩
      have c' : KPair_d V w.val (i g) (i f) := by
        simpa only [emap] using image_kpair_l (N := V) Subtype.val extfull c
      obtain_dep ⟨d,_,⟨p,hp,φp⟩,eq⟩ := (read w.val).mp h
      obtain_dep ⟨g',hg,f',hf,k,desc⟩ := (sat d p).mp φp
      have k' : KPair_d V w.val (i g') (i f') := eq ▸ image_kpair_l (N := V) i ifull k
      obtain_dep ⟨eg,ef⟩ := kpair_injective_l V c' k'
      have gEq := ii eg
      have fEq := ii ef
      subst g' f'
      obtain_dep ⟨q,hq,pq,d⟩ := desc
      exact ⟨hg,hf,q,gen.upward p q hp hq pq,d⟩
    · rintro ⟨hg,hf,q,hq,d⟩
      obtain_dep ⟨p,c⟩ := (kp_pair_l kp).total g f
      have qQ := (gen.proper q hq).1
      have h := (sat p q).mpr ⟨g,hg,f,hf,c,q,qQ,O.refl q qQ,d⟩
      refine ⟨e p,image_kpair_l (N := E) e full c,?_⟩
      change V.mem (e p).val G
      rw [emap]
      exact (read (i p)).mpr ⟨p,(hP p).mpr ⟨g,hg,f,hf,c⟩,⟨q,hq,h⟩,rfl⟩
  refine_pack ⟨e,S,emap,full,?_,rel⟩
  intro w hw
  obtain_dep ⟨p,pP,_,eq⟩ := (read w.val).mp hw
  obtain_dep ⟨g,hg,f,hf,c⟩ := (hP p).mp pP
  have ew : e p = w := Subtype.ext ((emap p).trans eq)
  exact ⟨g,f,hg,hf,ew ▸ image_kpair_l (N := E) e full c⟩

/-- 同一实际解释扩张中构造有界代表关系，并验证其中每个非空子集都有关系极小元。 -/
theorem id_weak_bounded_wf_l (kp : M.Models KP) (sep : Sep_schema_d M)
    (power : ∀ A, ∃ P, M.IsPowerSetOf P A)
    (enum : ∀ A, ∃ ν t, M.IsOrdinal ν ∧ M.IsSetFunctionFromTo (kp_pair_l kp) t ν A ∧
      M.IsSetSurjectiveOnto (kp_pair_l kp) t ν A)
    (wf : _root_.WellFounded M.mem) {ω D J Q R b X T C : M.Domain}
    (hw : M.IsOmega ω) (ideal : Id_ideal_d D J) (prec : Id_precipitous_d ω D J)
    (O : Cond_order_d M Q R Q) (pos : Id_pos_carrier_d D J Q)
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset p q)
    {U : M.Domain → Prop} (gen : Generic_d M Q R Q U) (hb : U b)
    (well : Wf_rel_d X T) (pool : ∀ f, M.mem f C → Fn0_d D X f) :
    let E := ext_structure_l (il_weak_names_l kp wf Q) U
    ∃ (e : M.Domain → E.Domain) (S : E.Domain),
      (∀ a, (e a).val = ground_map_l M wf a) ∧
      (∀ a x, E.mem x (e a) ↔ ∃ y, M.mem y a ∧ e y = x) ∧
      (∀ g f, Rd_entry_d (M := E) (e g) (e f) S ↔ M.mem g C ∧ M.mem f C ∧
        ∃ q, U q ∧ ∀ x, M.mem x q → ∃ y z, Rd_entry_d x y f ∧ Rd_entry_d x z g ∧ Rd_entry_d z y T) ∧
      Wf_rel_d (M := E) (e C) S := by
  let N := il_weak_names_l kp wf Q
  let E := ext_structure_l N U
  have eval x : Ext_l N U x ↔ ∃ τ, Val_d M Q U τ x :=
    ext_iff_l M wf (ground_setlike_l M) Q (il_empty_name_l kp Q) U x
  obtain_dep ⟨e,S,emap,full,_,rel⟩ := il_weak_comparison_name_l kp sep wf (T := T) (C := C) O gen hb
  refine_pack ⟨e,S,emap,full,rel,?_⟩
  intro Y sub nonempty
  obtain_dep ⟨s,hs⟩ := (eval Y.val).mp Y.property
  have sub' y (h : y ∈ Y.val) : y ∈ ground_map_l M wf C := by
    let x : E.Domain := ⟨y,ext_transitive_l N U Y.property h⟩
    have h₁ : y ∈ (e C).val := sub x h
    rwa [emap] at h₁
  have ynon : ∃ y : SG_set.{u}, y ∈ Y.val := by
    obtain_dep ⟨y,hy⟩ := nonempty
    exact ⟨y.val,hy⟩
  obtain_dep ⟨f,hf,hY,min⟩ := id_named_subset_min_l kp sep power enum wf hw ideal prec O pos order gen hb well pool hs
    sub' ynon
  refine ⟨e f,?_,fun x hx ed => ?_⟩
  · change (e f).val ∈ Y.val
    rw [emap]
    exact hY
  obtain ⟨g,hg,rfl⟩ := (full C x).mp (sub x hx)
  have hx' : (e g).val ∈ Y.val := hx
  rw [emap] at hx'
  exact min ⟨g,hg,hx',((rel g f).mp ed).2.2⟩

end YesMetaZFC.SetTheory.Ideal

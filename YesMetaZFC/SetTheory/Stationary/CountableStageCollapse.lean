import YesMetaZFC.SetTheory.Stationary.CountableOldOrdinals
import YesMetaZFC.SetTheory.Stationary.CountableStageSubsets
import YesMetaZFC.Model.Forcing.Order.FilterExtension
import YesMetaZFC.Model.Forcing.Order.GenericTreeGround

/-! # 在较高实际低塔中命中较低扩张的全部稠密集 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}}

private set_predicate ct_hit_table_native_d / ct_hit_table_m (H C F x) in M satisfies ct_hit_table_native_sat_l :=
  ⟪∃ p ∈ H, p ∈ C ∧ rd_entry0_sat_l(x, p, F)⟫

private theorem ct_hit_table_sat_l (z : Extensional E) {n} (ρ : Env E n) (H C F x : Term n) :
    Formula.satisfies ρ (ct_hit_table_m H C F x) ↔
      ∃ p, E.mem p (H.eval ρ) ∧ E.mem p (C.eval ρ) ∧ Rd_entry_d (x.eval ρ) p (F.eval ρ) := by
  simp only [ct_hit_table_m,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff,rd_entry0_sat_l z,Definitional.Term.eval_weaken]
  rfl

/-- 在任意含同一泛型迹的背景模型中，逐表解释规范地面子集名。 -/
theorem ct_table_value_l (z : M.Models ZF) (zE : E.Models ZF)
    (e : M.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {G : M.Domain → Prop} {H : E.Domain} (hit : ∀ x, E.mem x H ↔ ∃ p, G p ∧ e p = x)
    (B C F : M.Domain) :
    ∃ Y, E.MemberSubset Y (e B) ∧ ∀ x, E.mem (e x) Y ↔
      M.mem x B ∧ ∃ p, (M.mem p C ∧ G p) ∧ Rd_entry_d x p F := by
  let φ : UnarySchema 3 := { code := closedₛ ct_hit_table_m (.bound 1) (.bound 2) (.bound 3) .newest }
  let ρ : Env E 3 := ⟨fun i => [H,e C,e F].get i,fun _ => H⟩
  obtain_dep ⟨Y,sep⟩ := ZF.separation_exists_d zE φ ρ (e B)
  have ee := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP z)) zE.1
  have em {a b} : E.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  refine ⟨Y,fun x hx => ((sep x).mp hx).1,fun x => (sep (e x)).trans (and_congr em ?_)⟩
  apply (UnarySchema.read_open _ _ ρ (e x)).trans
  apply (ct_hit_table_sat_l zE.1 ..).trans
  constructor
  · rintro ⟨p,hp,hc,v⟩
    obtain ⟨q,hq,rfl⟩ := (hit p).mp hp
    exact ⟨q,⟨em.mp hc,hq⟩,(ee _ _ _).mpr v⟩
  · rintro ⟨q,⟨hq,gq⟩,v⟩
    exact ⟨e q,(hit _).mpr ⟨q,gq,rfl⟩,em.mpr hq,(ee _ _ _).mp v⟩

private set_predicate ct_eval_table_native_d / ct_eval_table_m (H B C F Y) in M satisfies ct_eval_table_native_sat_l :=
  ⟪∀ x ∈ B, x ∈ Y ↔ ct_hit_table_sat_l(H, C, F, x)⟫

private theorem ct_eval_table_sat_l (z : Extensional E) {n} (ρ : Env E n) (H B C F Y : Term n) :
    Formula.satisfies ρ (ct_eval_table_m H B C F Y) ↔
      ∀ x, E.mem x (B.eval ρ) → (E.mem x (Y.eval ρ) ↔
        ∃ p, E.mem p (H.eval ρ) ∧ E.mem p (C.eval ρ) ∧ Rd_entry_d x p (F.eval ρ)) := by
  simp only [ct_eval_table_m,Formula.satisfies_forallMem_iff,Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff,ct_hit_table_sat_l z,Definitional.Term.eval_weaken]
  rfl

private theorem ct_eval_array_l (z : E.Models ZF) {H B C N : E.Domain} :
    ∃ Y F, E.IsPowerSetOf Y B ∧ E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) F N Y ∧
      ∀ t x, Rd_entry_d t x F → ∀ a, E.mem a x ↔
        E.mem a B ∧ ∃ p, E.mem p H ∧ E.mem p C ∧ Rd_entry_d a p t := by
  let I := kp_pair_l (ZF.modelsKP z)
  obtain_dep ⟨Y,pow⟩ := ZF.exists_powerSet z B
  let φ : BinarySchema 3 := {
    code := closedₛ .conj (Formula.subset .newest (.bound 3)) (ct_eval_table_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest) }
  let ρ : Env E 3 := ⟨fun i => [H,B,C].get i,fun _ => H⟩
  have sat t x : φ.denote ρ t x ↔ ∀ a, E.mem a x ↔
      E.mem a B ∧ ∃ p, E.mem p H ∧ E.mem p C ∧ Rd_entry_d a p t := by
    have iff₀ : φ.denote ρ t x ↔ E.MemberSubset x B ∧
        ∀ a, E.mem a B → (E.mem a x ↔ ∃ p, E.mem p H ∧ E.mem p C ∧ Rd_entry_d a p t) := by
      simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_subset_iff,ct_eval_table_sat_l z.1]
      rfl
    exact iff₀.trans ⟨fun ⟨sub,read⟩ a => ⟨fun ha => ⟨sub a ha,(read a (sub a ha)).mp ha⟩,
      fun ⟨ha,h⟩ => (read a ha).mpr h⟩,fun read => ⟨fun a ha => ((read a).mp ha).1,
      fun a ha => (read a).trans (and_iff_right ha)⟩⟩
  obtain_dep ⟨F,funF,law⟩ := ZF.exists_setFunctionFromTo_of_denote z I φ ρ (source := N) (target := Y) (by
    intro t _
    let ψ : UnarySchema 3 := { code := closedₛ ct_hit_table_m (.bound 1) (.bound 2) (.bound 3) .newest }
    let σ : Env E 3 := ⟨fun i => [H,C,t].get i,fun _ => H⟩
    obtain_dep ⟨x,sep⟩ := ZF.separation_exists_d z ψ σ B
    exact ⟨x,(sat t x).mpr fun a => (sep a).trans (and_congr_right fun _ => readₛ ct_hit_table_sat_l z.1 ..)⟩)
    (fun t _ x y hx hy => z.1.eq_of_same_members x y (fun a => ((sat t x).mp hx a).trans (((sat t y).mp hy a).symm)))
    (fun t x _ hx => (pow x).mpr (fun a ha => (((sat t x).mp hx a).mp ha).1))
  exact ⟨Y,F,pow,funF,fun t x tx => (sat t x).mp ((law t x).mp tx).2⟩

/-- 两层地面滤子相容时，较低扩张中的旧载体子集都由同一份地面接受表读取。 -/
theorem ct_subsets_lift_l (z : M.Models ZF) (zE : E.Models ZF)
    {Q R b B : M.Domain} (O : Cond_order_d M Q R b)
    {G : M.Domain → Prop} (g : Generic_d M Q R b G)
    (j : M.Domain → (extension_l M z Q R b G).Domain)
    (gnd : ∀ a, Gval_d M Q R b G a (j a))
    (e : M.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, E.mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x)
    {H : E.Domain} (hit : ∀ x, E.mem x H ↔ ∃ p, G p ∧ e p = x)
    {x : (extension_l M z Q R b G).Domain}
    (hx : (extension_l M z Q R b G).MemberSubset x (j B)) :
    ∃ y, E.MemberSubset y (e B) ∧ ∀ a, E.mem (e a) y ↔ (extension_l M z Q R b G).mem (j a) x := by
  obtain_dep ⟨C,prod⟩ := ZF.exists_cartesianProduct z (kp_pair_l (ZF.modelsKP z)) B Q
  obtain_dep ⟨T,_,read⟩ := (ct_subset_tables_l z prod (fun _ h => h) O g j gnd).1 x hx
  obtain_dep ⟨y,sub,law⟩ := ct_table_value_l z zE e ei ef hit B Q T
  refine ⟨y,sub,fun a => (law a).trans ?_⟩
  exact ⟨fun ⟨ha,p,⟨_,gp⟩,ap⟩ => (read a).mpr ⟨ha,p,gp,ap⟩,
    fun h => by
      obtain_dep ⟨ha,p,gp,ap⟩ := (read a).mp h
      exact ⟨ha,p,⟨(g.proper p gp).1,gp⟩,ap⟩⟩

/-- 只枚举规范子集接受表。所生成的实际滤子命中低扩张中的全部稠密集。 -/
theorem ct_countable_tables_generic_l (z : M.Models ZF) (zE : E.Models ZF)
    {ω Q R b B T D N : M.Domain} (O : Cond_order_d M Q R b) (O' : Cond_order_d M B T B)
    (prod : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP z)) D B Q) (pow : M.IsPowerSetOf N D)
    {G₀ : M.Domain → Prop} (g : Generic_d M Q R b G₀)
    (j : M.Domain → (extension_l M z Q R b G₀).Domain) (ji : Function.Injective j)
    (jf : ∀ a x, (extension_l M z Q R b G₀).mem x (j a) ↔ ∃ c, M.mem c a ∧ j c = x)
    (gnd : ∀ a, Gval_d M Q R b G₀ a (j a))
    (e : M.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, E.mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x)
    {H : E.Domain} (hit : ∀ x, E.mem x H ↔ ∃ p, G₀ p ∧ e p = x)
    (hw : E.IsOmega (e ω)) (dc : Dc_d (kp_pair_l (ZF.modelsKP zE)) (e ω))
    (count : E.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP zE)) (e N) (e ω))
    {c : M.Domain} (hc : M.mem c B) :
    ∃ K, E.MemberSubset K (e B) ∧ E.mem (e c) K ∧
      Generic_d (extension_l M z Q R b G₀) (j B) (j T) (j B)
        (Em_generic_d j (fun p => E.mem (e p) K)) := by
  let V := extension_l M z Q R b G₀
  let zV := preserves_zf_l O z g
  let J := kp_pair_l (ZF.modelsKP zE)
  have eM {x y : M.Domain} : E.mem (e x) (e y) ↔ M.mem x y := image_member_l e ei ef
  have jM {x y : M.Domain} : V.mem (j x) (j y) ↔ M.mem x y := image_member_l j ji jf
  have ee := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP z)) zE.1
  have je := image_entry_iff_l j ji jf (KP.exists_pair (ZF.modelsKP z)) zV.1
  obtain_dep ⟨Y,L,_,fn,law⟩ := ct_eval_array_l zE (H := H) (B := e B) (C := e Q) (N := e N)
  obtain_dep ⟨d,empty⟩ := KP.exists_empty (ZF.modelsKP z)
  have dN := eM.mpr ((pow d).mpr (fun x hx => (empty x hx).elim))
  obtain_dep ⟨i,ii⟩ := count
  obtain_dep ⟨F,ff,onto⟩ := ZF.injection_retract_l J zE ii (fun _ h => h) dN
  obtain_dep ⟨A,fa,comp⟩ := ZF.exists_compositionFunction zE J ff fn
  obtain_dep ⟨C,dense⟩ := dense_family_l zE (e B) (e T) (e B)
  obtain ⟨D₀,range⟩ := ZF.exists_range_of_setFunction zE J fa.1 fa.2.1
  obtain ⟨C₀,cut⟩ := KP.intersection_exists_d (ZF.modelsKP zE) C D₀
  let OE := image_cond_order_l (ZF.modelsKP z) zE.1 e ei ef O'
  obtain_dep ⟨s,fs,zero,step⟩ := countable_run_l zE OE hw dc fa (eM.mpr hc)
  obtain_dep ⟨K,members,gK,_⟩ := sequence_filter_l zE OE hw (D := C₀) fs (by
    intro i j p q succ ip jq
    exact (step i j p q succ ip jq).1) (by
    intro D hD
    obtain_dep ⟨i,iD⟩ := (range D).mp ((cut D).mp hD).2
    have iw := fa.input_mem_of_pairMember iD
    obtain_dep ⟨j,succ,jw⟩ := hw.1.2 i iw
    obtain_dep ⟨p,_,ip⟩ := fs.2.2 i iw
    obtain_dep ⟨q,_,jq⟩ := fs.2.2 j jw
    exact ⟨j,q,jq,(step i j p q succ ip jq).2 D iD ((dense D).mp ((cut D).mp hD).1)⟩)
  obtain_dep ⟨o,empty₀,_⟩ := hw.1.1
  refine ⟨K,fun x hx => (gK.proper x hx).1,
    (members _).mpr ⟨eM.mpr hc,o,e c,zero o empty₀,OE.refl _ (eM.mpr hc)⟩,
    gK.extension_generic_l z zE.1 zV e ei ef j ji jf O' ?_⟩
  intro S hd
  have sx : V.MemberSubset S (j B) := fun x hx => (hd.1 x hx).1
  obtain_dep ⟨D,hD,read⟩ := (ct_subset_tables_l z prod (fun _ h => h) O g j gnd).1 S sx
  have dN := eM.mpr ((pow D).mpr hD)
  obtain_dep ⟨Y,_,DY⟩ := fn.2.2 (e D) dN
  have readE x : E.mem (e x) Y ↔ V.mem (j x) S := by
    apply (law _ _ DY (e x)).trans
    apply Iff.trans _ (read x).symm
    refine and_congr eM ⟨?_,?_⟩
    · rintro ⟨q,gq,qQ,edge⟩
      obtain ⟨p,hp,rfl⟩ := (hit q).mp gq
      exact ⟨p,hp,(ee _ _ _).mpr edge⟩
    · rintro ⟨p,hp,xp⟩
      exact ⟨e p,(hit _).mpr ⟨p,hp,rfl⟩,eM.mpr (g.proper p hp).1,(ee _ _ _).mp xp⟩
  have hd' : Dense_set_d E (e B) (e T) (e B) Y := by
    refine ⟨fun x hx => ⟨((law _ _ DY x).mp hx).1,?_⟩,?_⟩
    · intro eq
      subst x
      exact KP.mem_irrefl_d (ZF.modelsKP z) B (eM.mp ((law _ _ DY _).mp hx).1)
    · intro p hp ne
      obtain ⟨p,pB,rfl⟩ := (ef B p).mp hp
      obtain_dep ⟨q,qp,qS⟩ := hd.2 (j p) (jM.mpr pB) (fun eq => ne (congrArg e (ji eq)))
      obtain ⟨q,qB,rfl⟩ := (jf B q).mp qp.1
      exact ⟨e q,⟨eM.mpr qB,fun eq => qp.2.1 (congrArg j (ei eq)),
        (ee _ _ _).mp ((je _ _ _).mpr qp.2.2)⟩,(readE q).mpr qS⟩
  obtain_dep ⟨n,nω,dn⟩ := ii.1.2.2 (e D) dN
  have nY : Rd_entry_d n Y A := (comp n Y).mpr ⟨nω,e D,onto _ _ dn,DY⟩
  have YC := (cut Y).mpr ⟨(dense Y).mpr hd',(range Y).mpr ⟨n,nY⟩⟩
  obtain_dep ⟨p,hp⟩ := gK.inhabited
  obtain_dep ⟨q,qK,qY⟩ := gK.meets p hp Y YC (fun r hr => hd'.2 r hr.1 hr.2.1)
  obtain ⟨q,_,rfl⟩ := (ef B q).mp (gK.proper q qK).1
  exact ⟨q,qK,(readE q).mp qY⟩

variable (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
variable (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)

include h in
theorem ct_low_size_l (s : Cr_stage_m Z ω η) : M.CardinalLessOrEqual I s.conditions s.height := by
  obtain_dep ⟨w,_,hw,above,reg,strong,_,_⟩ := h.woodin _ _ s.edge
  have eq := Z.1.eq_of_same_members w ω (fun x => ⟨hw.2 ω h.omega.1 x,h.omega.2 w hw.1 x⟩)
  obtain_dep ⟨f,bf⟩ := ZFC.inaccessible_enumeration_l I hZFC h.omega (eq ▸ above) reg strong s.rank
  obtain_dep ⟨g,hg⟩ := ZF.exists_inverseBijection Z I bf
  obtain_dep ⟨j,fj⟩ := ZF.exists_inclusionInjection Z I (fun c hc => ((s.carrier c).mp hc).1.1)
  exact ZF.exists_compositionInjection Z I fj hg.1

include h in
/-- 较高塔只需把规范名字的地面大小界坍为可数，便能在其实际扩张中生成较低扩张的泛型。 -/
theorem ct_higher_generic_l {s t : Cr_stage_m Z ω η} {κ B T c : M.Domain}
    (ht : M.mem κ t.height) (hs : M.MemberSubset s.height κ) (inf : M.IsInfiniteCardinal I ω κ)
    (size : M.CardinalLessOrEqual I B κ) (O : Cond_order_d M B T B) (hc : M.mem c B)
    (j : M.Domain → (extension_l M Z s.conditions s.relation s.conditions (fun p => M.mem p s.conditions ∧ G p)).Domain)
    (ji : Function.Injective j)
    (jf : ∀ a x, (extension_l M Z s.conditions s.relation s.conditions (fun p => M.mem p s.conditions ∧ G p)).mem x (j a) ↔
      ∃ c, M.mem c a ∧ j c = x)
    (jg : ∀ a, Gval_d M s.conditions s.relation s.conditions (fun p => M.mem p s.conditions ∧ G p) a (j a))
    (e : M.Domain → (extension_l M Z t.conditions t.relation t.conditions (fun p => M.mem p t.conditions ∧ G p)).Domain)
    (ei : Function.Injective e)
    (ef : ∀ a x, (extension_l M Z t.conditions t.relation t.conditions (fun p => M.mem p t.conditions ∧ G p)).mem x (e a) ↔
      ∃ c, M.mem c a ∧ e c = x)
    (eg : ∀ a, Gval_d M t.conditions t.relation t.conditions (fun p => M.mem p t.conditions ∧ G p) a (e a)) :
    let E := extension_l M Z t.conditions t.relation t.conditions (fun p => M.mem p t.conditions ∧ G p)
    ∃ H K, (∀ y, E.mem y H ↔ ∃ p, (M.mem p s.conditions ∧ G p) ∧ e p = y) ∧
      E.MemberSubset K (e B) ∧ E.mem (e c) K ∧
      Generic_d (extension_l M Z s.conditions s.relation s.conditions (fun p => M.mem p s.conditions ∧ G p))
        (j B) (j T) (j B) (Em_generic_d j (fun p => E.mem (e p) K)) := by
  let E := extension_l M Z t.conditions t.relation t.conditions (fun p => M.mem p t.conditions ∧ G p)
  let gt := h.low_generic_l hZFC t
  let ot := ct_order_l Z t.carrier t.order
  let gs := h.low_generic_l hZFC s
  let os := ct_order_l Z s.carrier s.order
  have CE := preserves_zfc_l ot hZFC gt
  have zE := ZFC.models_zf_l CE
  obtain_dep ⟨w,_,hw,wt,reg,strong,_,_⟩ := h.woodin _ _ t.edge
  have eq := Z.1.eq_of_same_members w ω (fun x => ⟨hw.2 ω h.omega.1 x,h.omega.2 w hw.1 x⟩)
  have wω : M.mem ω t.height := eq ▸ wt
  have st : M.mem s.height t.height := by
    have sub : M.MemberSubset s.height t.height := fun x hx => reg.1.1.transitive κ ht x (hs x hx)
    have nsub : ¬ M.MemberSubset t.height s.height := fun rev =>
      KP.mem_irrefl_d (ZF.modelsKP Z) κ (hs κ (rev κ ht))
    exact Structure.IsOrdinal.mem_of_properSubset Z.1 (v_ordinal_l I s.rank) reg.1.1 ⟨sub,fun eq => nsub (fun x hx => (eq x).mpr hx)⟩ (KP.difference_exists_d (ZF.modelsKP Z) s.height t.height)
  have carrier : M.MemberSubset s.conditions t.conditions := Ct_carrier_d.mono_l I s.carrier t.carrier
    (ZF.v_mono_l I Z s.rank t.rank (reg.1.1.transitive s.height st))
  obtain_dep ⟨D,prod⟩ := ZF.exists_cartesianProduct Z I B s.conditions
  obtain_dep ⟨N,pow⟩ := ZF.exists_powerSet Z D
  obtain_dep ⟨f,fs⟩ := ct_low_size_l hZFC h s
  obtain_dep ⟨g,fg⟩ := ZF.exists_inclusionInjection Z I hs
  have sSize := ZF.exists_compositionInjection Z I fs fg
  have bound := ZF.infinite_product_l I Z h.omega inf size sSize prod
  obtain_dep ⟨ν,hν,f,hf⟩ := ZF.strong_power_bound_l I Z strong ht bound pow
  obtain_dep ⟨i,ii⟩ := ct_old_ordinal_count_l hZFC h.omega wω reg.isLimitOrdinal t.rank hν t.carrier t.order gt e ei ef eg
  have count := ZF.exists_compositionInjection zE (kp_pair_l (ZF.modelsKP zE)) (image_injection_l e ei ef hf) ii
  have hwE := image_omega_l (hEN := zE.1) e ei ef Z (internal_foundation_l ot Z gt) h.omega
    (fun X => KP.difference_exists_d (ZF.modelsKP zE) X (e ω))
  obtain_dep ⟨H₀,hit,_⟩ := gt.value_set_l Z ot e eg
  obtain_dep ⟨H,int⟩ := KP.intersection_exists_d (ZF.modelsKP zE) H₀ (e s.conditions)
  have read y : E.mem y H ↔ ∃ p, (M.mem p s.conditions ∧ G p) ∧ e p = y := by
    constructor
    · intro hy
      obtain ⟨p,hp,rfl⟩ := (hit y).mp ((int y).mp hy).1
      exact ⟨p,⟨(image_member_l e ei ef).mp ((int _).mp hy).2,hp.2⟩,rfl⟩
    · rintro ⟨p,⟨hp,gp⟩,rfl⟩
      exact (int _).mpr ⟨(hit _).mpr ⟨p,⟨carrier p hp,gp⟩,rfl⟩,(image_member_l e ei ef).mpr hp⟩
  obtain_dep ⟨K,sub,hK,gK⟩ := ct_countable_tables_generic_l Z zE os O prod pow gs j ji jf jg e ei ef
    read hwE (ZFDC.dc_l (ZFC.models_zfdc_l CE) hwE) count hc
  exact_pack ⟨H,K,read,sub,hK,gK⟩

end YesMetaZFC.SetTheory.Stationary


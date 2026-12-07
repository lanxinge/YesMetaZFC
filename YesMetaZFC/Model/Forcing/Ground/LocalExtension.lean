import YesMetaZFC.Model.Forcing.Ground.SourceExtension
import YesMetaZFC.Model.Forcing.Ground.BackgroundExtension
import YesMetaZFC.Model.Forcing.Ground.NameComparison
import YesMetaZFC.Model.Forcing.Ground.Ordinals
import YesMetaZFC.Model.Forcing.Embedding.Rank

/-! # 地面传递集合模型的泛型扩张在全扩张中的实际呈示 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.Internal
universe u v

theorem image_cond_order_reflect_l {M : Structure.{u}} {N : Structure.{v}} (ZM : M.Models KP)
    (ZN : Extensional N) (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {Q T z : M.Domain} (O : Cond_order_d N (e Q) (e T) (e z)) : Cond_order_d M Q T z := by
  have entry a b := image_entry_iff_l e ei ef (KP.exists_pair ZM) ZN a b T
  have mem {a : M.Domain} := image_member_l e ei ef (a := a) (b := Q)
  exact ⟨fun a h => (entry a a).mpr (O.refl (e a) (mem.mpr h)),
    fun a b c ha hb hc ab bc => (entry a c).mpr
      (O.trans (e a) (e b) (e c) (mem.mpr ha) (mem.mpr hb) (mem.mpr hc) ((entry a b).mp ab) ((entry b c).mp bc)),
    fun a ha az => ei (O.zero (e a) (mem.mpr ha) ((entry a z).mp az))⟩

/-- 使用逐点固定的偏序时，提升直接落在同一滤子形成的目标商上。 -/
theorem em_lift_same_l {M : Structure.{u}} {N : Structure.{v}} (ZM : M.Models ZF) (ZN : N.Models ZF)
    (e : M.Domain → N.Domain) (ee : Pe_d e)
    {Q T z : M.Domain} {Q' T' z' : N.Domain} (_q : e Q = Q') (_t : e T = T') (_z : e z = z')
    (_O : Cond_order_d M Q T z) {G : M.Domain → Prop} {H : N.Domain → Prop}
    (_g : Generic_d M Q T z G) (_h : Generic_d N Q' T' z' H) (_same : ∀ p, G p → H (e p)) :
    ∃ j : (extension_l M ZM Q T z G).Domain → (extension_l N ZN Q' T' z' H).Domain,
      Function.Injective j ∧ @Pe_d (extension_l M ZM Q T z G) (extension_l N ZN Q' T' z' H) j ∧
      (∀ t x, Qval_d M Q T z G t x → Qval_d N Q' T' z' H (e t) (j x)) ∧
      (Function.Surjective e → Function.Surjective j) := by
  subst Q' T' z'
  refine ⟨em_lift_l ZM.1 ZN.1 e ee _same,em_lift_injective_l ZM ZN e ee _same _O _g _h,
    fun φ hc ρ => em_lift_elementary_l ZM ZN e ee _same _O _g _h φ hc ρ,
    fun _ _ => em_lift_value_l ZM.1 ZN.1 e ee _same,?_⟩
  intro onto y
  obtain_dep ⟨t,nt,ty⟩ := value_name_l y
  obtain ⟨s,rfl⟩ := onto t
  obtain_dep ⟨x,sx⟩ := name_value_l (R := T) (z := z) (U := G) ((em_name_l ZM.1 ZN.1 e ee).mpr nt)
  exact ⟨x,qval_unique_l (em_lift_value_l ZM.1 ZN.1 e ee _same sx) ty⟩

variable {M : Structure.{u}} (Z : M.Models ZF) {c X R : M.Domain}
  (s : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
local notation "I" => kp_pair_l (ZF.modelsKP Z)
local notation "N" => smdl_structure_l I (R := R) (And.left (And.right (And.left s)))

private set_predicate Lg_bad_d / lg_bad_m (V W t) in M :=
  ⟪∃ x y, rd_entry0_sat_l(t,x,V) ∧ rd_entry0_sat_l(t,y,W) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

/-- 同一个实际泛型将地面传递集合模型的原名字商呈示为全扩张中的传递集合。
    扩张内还存在从旧名字到取值的整张函数图。所有局部名字在全扩张中的取值相同。 -/
theorem local_ground_extension_l (_tr : M.TransitiveSet X) (ZN : (N).Models ZF)
    {Q T z : (N).Domain} (_O : Cond_order_d N Q T z)
    {G : M.Domain → Prop} (_g : Generic_d M Q.val T.val z.val G)
    (e : M.Domain → (extension_l M Z Q.val T.val z.val G).Domain) (_ei : Function.Injective e)
    (_ef : ∀ a y, (extension_l M Z Q.val T.val z.val G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (_eg : ∀ a, Gval_d M Q.val T.val z.val G a (e a)) :
    let E := extension_l M Z Q.val T.val z.val G
    let L := extension_l N ZN Q T z (G ∘ Subtype.val)
    ∃ Y V : E.Domain, ∃ j : L.Domain → E.Domain,
      E.TransitiveSet Y ∧ Function.Injective j ∧
      (∀ x, E.mem x Y ↔ ∃ a, j a = x) ∧
      (∀ a y, E.mem y (j a) ↔ ∃ b, L.mem b a ∧ j b = y) ∧
      (∀ a y, Qval_d N Q T z (G ∘ Subtype.val) a y → Qval_d M Q.val T.val z.val G a.val (j y)) ∧
      ∀ t x, Entry_d E (e t) x V ↔ ∃ a : (N).Domain, ∃ y : L.Domain,
        a.val = t ∧ Qval_d N Q T z (G ∘ Subtype.val) a y ∧
        Qval_d M Q.val T.val z.val G t x ∧ j y = x := by
  let E := extension_l M Z Q.val T.val z.val G
  let L := extension_l N ZN Q T z (G ∘ Subtype.val)
  have tr := _tr
  have O := _O
  have g := _g
  have ei := _ei
  have ef := _ef
  have eg := _eg
  have f := smem_full_l I s tr
  have fi : Function.Injective (Subtype.val : (N).Domain → M.Domain) := fun _ _ h => Subtype.ext h
  have OM := image_cond_order_l (ZF.modelsKP ZN) Z.1 Subtype.val fi f O
  let ZE := preserves_zf_l OM Z g
  let J := kp_pair_l (ZF.modelsKP ZE)
  have gN := g.ground_pull_l (ZF.modelsKP ZN) Z.1 Subtype.val fi f
  obtain_dep ⟨s',tr',ZN',H,code,p,read,onto,ep,hits,g',_⟩ := Smem_d.extension_source_l Z s tr ZN O g e ei ef eg
  let N' := smdl_structure_l J (R := e R) s'.1.2.1
  let U : N'.Domain → Prop := fun a => E.mem a.val H
  let L' := extension_l N' ZN' (p Q) (p T) (p z) U
  have O' := em_order_l ZN.1 ZN'.1 p ep O
  have code' : Gset_d (p Q).val (p T).val (p z).val (e X) H := by simpa only [read] using code
  obtain_dep ⟨A,q,C,S,cert⟩ := bg_quotient_l ZE s' tr' ZN' O' code'
  obtain_dep ⟨Y,F,Yt,_,bij,k,ki,kY,kf,keep⟩ := bg_quot_collapse_l ZE s' tr' ZN' O' code' cert
  obtain_dep ⟨V,vfn,edges⟩ := ZF.exists_compositionFunction ZE J (fn0_function_l (ZF.modelsKP ZE) cert.function) bij.1.1
  have accepted a (ha : (G ∘ Subtype.val) a) : U (p a) := (hits a).mpr ha
  let l : L.Domain → L'.Domain := em_lift_l ZN.1 ZN'.1 p ep accepted
  have li := em_lift_injective_l ZN ZN' p ep accepted O gN g'
  have values {a x} (ax : Qval_d N Q T z (G ∘ Subtype.val) a x) :
      Qval_d N' (p Q) (p T) (p z) U (p a) (l x) := em_lift_value_l ZN.1 ZN'.1 p ep accepted ax
  have ls : Function.Surjective l := by
    intro y
    obtain_dep ⟨t,nt,ty⟩ := value_name_l y
    obtain ⟨a,rfl⟩ := onto t
    obtain_dep ⟨x,ax⟩ := name_value_l (R := T) (z := z) (U := G ∘ Subtype.val)
      ((em_name_l ZN.1 ZN'.1 p ep).mpr nt)
    exact ⟨x,qval_unique_l (values ax) ty⟩
  have lm (x y : L.Domain) : L.mem x y ↔ L'.mem (l x) (l y) := by
    let ρ : Env L 2 := ⟨Fin.cases y (fun _ => x),fun _ => x⟩
    exact em_lift_elementary_l ZN ZN' p ep accepted O gN g' (.mem (.bound 1) .newest)
      (by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]) ρ
  have js (a : L.Domain) y : E.mem y (k (l a)) ↔ ∃ b, L.mem b a ∧ k (l b) = y := by
    rw [kf]
    constructor
    · rintro ⟨b,ba,by'⟩
      obtain ⟨v,rfl⟩ := ls b
      exact ⟨v,(lm v a).mpr ba,by'⟩
    · rintro ⟨b,ba,by'⟩
      exact ⟨l b,(lm b a).mp ba,by'⟩
  have nameM {a : (N).Domain} (na : Name_d N Q a) : Name_d M Q.val a.val := by
    obtain_dep ⟨S,ha,hS⟩ := na
    exact ⟨S.val,(image_member_l Subtype.val fi f).mpr ha,(image_supp_l (ZF.modelsKP ZN) Z.1 Subtype.val fi f).mp hS⟩
  have readV t x : Entry_d E (e t) x V ↔ ∃ a : (N).Domain, ∃ y : L.Domain,
      a.val = t ∧ Qval_d N Q T z (G ∘ Subtype.val) a y ∧ k (l y) = x := by
    constructor
    · intro tx
      obtain_dep ⟨tA,d,td,dx⟩ := (edges (e t) x).mp tx
      let a' : N'.Domain := ⟨e t,cert.inside _ tA⟩
      obtain_dep ⟨a,pa⟩ := onto a'
      have at₀ : a.val = t := ei ((read a).symm.trans (congrArg Subtype.val pa))
      have na := (em_name_l ZN.1 ZN'.1 p ep).mpr (pa.symm ▸ (cert.names a').mp tA)
      obtain_dep ⟨y,ay⟩ := name_value_l (R := T) (z := z) (U := G ∘ Subtype.val) na
      have out := bij.1.1.1.2 d (k (l y)) x (keep (p a) _ d (values ay) (pa.symm ▸ td)) dx
      exact ⟨a,y,at₀,ay,out⟩
    · rintro ⟨a,y,rfl,ay,yx⟩
      have nt := (cert.names (p a)).mpr (qval_name_l (values ay))
      obtain_dep ⟨d,_,td⟩ := cert.function.2.1 (p a).val nt
      exact (edges _ _).mpr ⟨read a ▸ nt,d,read a ▸ td,yx ▸ keep (p a) _ d (values ay) td⟩
  -- 两张实际求值表的反例名字可以在背景扩张中取极小元。
  let φ : UnarySchema 1 := {code := closedₛ name_m (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => Q.val,fun _ => Q.val⟩
  obtain_dep ⟨S,sep⟩ := ZF.separation_exists_d Z φ ρ X
  have readS a : M.mem a S ↔ M.mem a X ∧ Name_d M Q.val a :=
    (sep a).trans (and_congr_right fun _ => readₛ name_sat_l M Z.1 ..)
  have supp : Supp_d M Q.val S := by
    intro a ha v hv
    obtain_dep ⟨aX,W,aW,ws⟩ := (readS a).mp ha
    obtain_dep ⟨t,b,pair,tW,bQ⟩ := ws a aW v hv
    exact ⟨t,b,pair,(readS t).mpr ⟨(rd_entry_transitive_l tr aX ⟨v,pair,hv⟩).1,W,tW,ws⟩,bQ⟩
  obtain_dep ⟨b,gb⟩ := g.inhabited
  obtain_dep ⟨d,checks,_,_⟩ := check_map_l OM Z g gb
  have eq : d = e := funext fun a => (gval_check_map_l OM Z g gb d checks a (e a)).mp (eg a)
  subst d
  obtain_dep ⟨W,_,wv⟩ := support_values_l Z OM g (g.proper b gb).1 supp e checks
  let ψ : UnarySchema 2 := {code := closedₛ lg_bad_m (.bound 2) (.bound 1) .newest}
  let η : Env E 2 := ⟨Fin.cases W (fun _ => V),fun _ => V⟩
  obtain_dep ⟨K,ksep⟩ := ZF.separation_exists_d ZE ψ η (e X)
  have bad t : E.mem t K ↔ E.mem t (e X) ∧ Lg_bad_d V W t :=
    (ksep t).trans (and_congr_right fun _ => readₛ lg_bad_sat_l ZE.1 ..)
  have next {a : (N).Domain} {y : L.Domain} {x : E.Domain}
      (ay : Qval_d N Q T z (G ∘ Subtype.val) a y) (ax : Qval_d M Q.val T.val z.val G a.val x)
      (outside : ¬ E.mem (e a.val) K) : k (l y) = x := by
    apply Classical.byContradiction
    intro ne
    exact outside ((bad _).mpr ⟨(image_member_l e ei ef).mpr a.property,k (l y),x,
      (readV _ _).mpr ⟨a,y,rfl,ay,rfl⟩,(wv _ _).mpr ⟨a.val,(readS _).mpr ⟨a.property,qval_name_l ax⟩,rfl,ax⟩,ne⟩)
  have empty t : ¬ E.mem t K := by
    intro ht
    obtain_dep ⟨u,hu,least⟩ := entry_min_l ZE ⟨t,ht⟩
    obtain_dep ⟨ux,y,x,uy,uv,ne⟩ := (bad u).mp hu
    obtain ⟨a,_,rfl⟩ := (ef X u).mp ux
    obtain_dep ⟨a',v,aa,ay,rfl⟩ := (readV a y).mp uy
    obtain_dep ⟨w,_,wa,ax⟩ := (wv _ _).mp uv
    have eq := ei (wa.trans (congrArg e aa).symm)
    subst w
    have old := image_entry_iff_l Subtype.val fi f (KP.exists_pair (ZF.modelsKP ZN)) Z.1
    have img := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) ZE.1
    have outside {s p : (N).Domain} (sp : Entry_d N s p a') : ¬ E.mem (e s.val) K :=
      least _ _ (aa ▸ (img s.val p.val a'.val).mp ((old s p a').mp sp))
    apply ne (ZE.1.eq_of_same_members _ _ (fun w => ?_))
    constructor
    · intro hw
      obtain_dep ⟨r,rv,rw⟩ := (js v w).mp hw
      obtain_dep ⟨s,p,sp,gp,sr⟩ := (qval_mem_l O ZN gN ay).mp rv
      obtain_dep ⟨q,sq⟩ := name_value_l (R := T.val) (z := z.val) (U := G) (nameM (qval_name_l sr))
      have eq := (next sr sq (outside sp)).symm.trans rw
      exact eq ▸ (qval_mem_l OM Z g ax).mpr ⟨s.val,p.val,(old s p a').mp sp,gp,sq⟩
    · intro hw
      obtain_dep ⟨s,p,sp,gp,sw⟩ := (qval_mem_l OM Z g ax).mp hw
      obtain_dep ⟨sX,pX⟩ := rd_entry_transitive_l tr a'.property sp
      let s' : (N).Domain := ⟨s,sX⟩
      let p' : (N).Domain := ⟨p,pX⟩
      have sp' := (old s' p' a').mpr sp
      obtain_dep ⟨r,sr⟩ := name_value_l (R := T) (z := z) (U := G ∘ Subtype.val) (name_entry_l N (qval_name_l ay) sp').1
      exact (js v w).mpr ⟨r,(qval_mem_l O ZN gN ay).mpr ⟨s',p',sp',gp,sr⟩,next sr sw (outside sp')⟩
  have eval a y (ay : Qval_d N Q T z (G ∘ Subtype.val) a y) : Qval_d M Q.val T.val z.val G a.val (k (l y)) := by
    obtain_dep ⟨x,ax⟩ := name_value_l (R := T.val) (z := z.val) (U := G) (nameM (qval_name_l ay))
    exact (next ay ax (empty (e a.val))).symm ▸ ax
  refine_pack ⟨Y,V,k ∘ l,Yt,ki.comp li,?_,js,eval,fun t x => (readV t x).trans ⟨?_,?_⟩⟩
  · intro x
    constructor
    · intro hx
      obtain_dep ⟨d,_,dx⟩ := bij.2 x hx
      obtain_dep ⟨t,tq⟩ := cert.onto d (bij.1.1.input_mem_of_pairMember dx)
      let t' : N'.Domain := ⟨t,cert.inside t (cert.function.bound_l tq).1⟩
      obtain_dep ⟨y,ty⟩ := name_value_l (R := p T) (z := p z) (U := U)
        ((cert.names t').mp (cert.function.bound_l tq).1)
      obtain ⟨a,rfl⟩ := ls y
      exact ⟨a,bij.1.1.1.2 d (k (l a)) x (keep t' _ d ty tq) dx⟩
    · rintro ⟨a,rfl⟩
      exact kY (l a)
  · rintro ⟨a,y,at',ay,yx⟩
    exact_pack ⟨a,y,at',ay,at' ▸ (yx ▸ eval a y ay),yx⟩
  · rintro ⟨a,y,at',ay,_,yx⟩
    exact ⟨a,y,at',ay,yx⟩

end YesMetaZFC.Model.Forcing.Internal

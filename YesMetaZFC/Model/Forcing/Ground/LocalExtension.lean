import YesMetaZFC.Model.Forcing.Ground.SourceExtension
import YesMetaZFC.Model.Forcing.Ground.BackgroundExtension
import YesMetaZFC.Model.Forcing.Ground.NameComparison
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
  obtain ⟨t,nt,ty⟩ := value_name_l y
  obtain ⟨s,rfl⟩ := onto t
  obtain ⟨x,sx⟩ := name_value_l (R := T) (z := z) (U := G) ((em_name_l ZM.1 ZN.1 e ee).mpr nt)
  exact ⟨x,qval_unique_l (em_lift_value_l ZM.1 ZN.1 e ee _same sx) ty⟩

variable {M : Structure.{u}} (Z : M.Models ZF) {c X R : M.Domain}
  (s : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
local notation "I" => kp_pair_l (ZF.modelsKP Z)
local notation "N" => smdl_structure_l I (R := R) (And.left (And.right (And.left s)))

/-- 同一个实际泛型将地面传递集合模型的原名字商呈示为全扩张中的传递集合。
    扩张内还存在从旧名字到取值的整张函数图。所有局部名字在全扩张中的取值相同。 -/
theorem local_ground_extension_l (_tr : M.TransitiveSet X) (ZN : (N).Models ZF)
    {Q T z : (N).Domain} (_O : Cond_order_d N Q T z)
    {G : M.Domain → Prop} (_g : Generic_d M Q.val T.val z.val G)
    (e : M.Domain → (extension_l M Z Q.val T.val z.val G).Domain) (_ei : Function.Injective e)
    (_ef : ∀ a y, (extension_l M Z Q.val T.val z.val G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (_eg : ∀ a, Gval_d M Q.val T.val z.val G a (e a)) (_acc : Acc M.mem X) :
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
  have acc := _acc
  have f := smem_full_l I s tr
  have fi : Function.Injective (Subtype.val : (N).Domain → M.Domain) := fun _ _ h => Subtype.ext h
  have OM := image_cond_order_l (ZF.modelsKP ZN) Z.1 Subtype.val fi f O
  let ZE := preserves_zf_l OM Z g
  let J := kp_pair_l (ZF.modelsKP ZE)
  have gN := g.ground_pull_l (ZF.modelsKP ZN) Z.1 Subtype.val fi f
  obtain ⟨s',tr',ZN',H,code,p,read,onto,ep,hits,g',_⟩ := Smem_d.extension_source_l Z s tr ZN O g e ei ef eg
  let N' := smdl_structure_l J (R := e R) s'.1.2.1
  let U : N'.Domain → Prop := fun a => E.mem a.val H
  let L' := extension_l N' ZN' (p Q) (p T) (p z) U
  have O' := em_order_l ZN.1 ZN'.1 p ep O
  have code' : Gset_d (p Q).val (p T).val (p z).val (e X) H := by simpa only [read] using code
  obtain ⟨A,q,C,S,cert⟩ := bg_quotient_l ZE s' tr' ZN' O' code'
  obtain ⟨Y,F,Yt,_,bij,k,ki,kY,kf,keep⟩ := bg_quot_collapse_l ZE s' tr' ZN' O' code' cert
  obtain ⟨V,vfn,edges⟩ := ZF.exists_compositionFunction ZE J (fn0_function_l (ZF.modelsKP ZE) cert.function) bij.1.1
  have accepted a (ha : (G ∘ Subtype.val) a) : U (p a) := (hits a).mpr ha
  let l : L.Domain → L'.Domain := em_lift_l ZN.1 ZN'.1 p ep accepted
  have li := em_lift_injective_l ZN ZN' p ep accepted O gN g'
  have values {a x} (ax : Qval_d N Q T z (G ∘ Subtype.val) a x) :
      Qval_d N' (p Q) (p T) (p z) U (p a) (l x) := em_lift_value_l ZN.1 ZN'.1 p ep accepted ax
  have ls : Function.Surjective l := by
    intro y
    obtain ⟨t,nt,ty⟩ := value_name_l y
    obtain ⟨a,rfl⟩ := onto t
    obtain ⟨x,ax⟩ := name_value_l (R := T) (z := z) (U := G ∘ Subtype.val)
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
    obtain ⟨S,ha,hS⟩ := na
    exact ⟨S.val,(image_member_l Subtype.val fi f).mpr ha,(image_supp_l (ZF.modelsKP ZN) Z.1 Subtype.val fi f).mp hS⟩
  have low (x : M.Domain) (hx : Acc M.mem x) : ∀ a : (N).Domain, a.val = x → Acc (N).mem a := by
    induction hx with
    | intro x _ ih =>
      intro a ax
      exact .intro a (fun b ba => ih b.val (ax ▸ (image_member_l Subtype.val fi f).mpr ba) b rfl)
  have agree {a : (N).Domain} {v : L.Domain} {x : E.Domain}
      (av : Qval_d N Q T z (G ∘ Subtype.val) a v) (ax : Qval_d M Q.val T.val z.val G a.val x) : k (l v) = x :=
    image_qval_agree_l ZE.1 ZN Z Subtype.val fi f O OM gN g (fun _ => Iff.rfl)
      (k ∘ l) id js (fun _ _ => ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,rfl⟩ => h⟩)
      (low a.val (acc.inv a.property) a rfl) v x av ax
  refine ⟨Y,V,k ∘ l,Yt,ki.comp li,?_,js,?_,?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨d,_,dx⟩ := bij.2 x hx
      obtain ⟨t,tq⟩ := cert.onto d (bij.1.1.input_mem_of_pairMember dx)
      let t' : N'.Domain := ⟨t,cert.inside t (cert.function.bound_l tq).1⟩
      obtain ⟨y,ty⟩ := name_value_l (R := p T) (z := p z) (U := U)
        ((cert.names t').mp (cert.function.bound_l tq).1)
      obtain ⟨a,rfl⟩ := ls y
      exact ⟨a,bij.1.1.1.2 d (k (l a)) x (keep t' _ d ty tq) dx⟩
    · rintro ⟨a,rfl⟩
      exact kY (l a)
  · intro a y ay
    obtain ⟨x,ax⟩ := name_value_l (R := T.val) (z := z.val) (U := G) (nameM (qval_name_l ay))
    change Qval_d M Q.val T.val z.val G a.val (k (l y))
    rw [agree ay ax]
    exact ax
  · intro t x
    constructor
    · intro tx
      obtain ⟨tA,d,td,dx⟩ := (edges (e t) x).mp tx
      let a' : N'.Domain := ⟨e t,cert.inside _ tA⟩
      obtain ⟨a,pa⟩ := onto a'
      have at₀ : a.val = t := ei ((read a).symm.trans (congrArg Subtype.val pa))
      have na := (em_name_l ZN.1 ZN'.1 p ep).mpr (pa.symm ▸ (cert.names a').mp tA)
      obtain ⟨y,ay⟩ := name_value_l (R := T) (z := z) (U := G ∘ Subtype.val) na
      have out := bij.1.1.1.2 d (k (l y)) x (keep (p a) _ d (values ay) (pa.symm ▸ td)) dx
      obtain ⟨w,aw⟩ := name_value_l (R := T.val) (z := z.val) (U := G) (nameM na)
      exact ⟨a,y,at₀,ay,(at₀ ▸ ((agree ay aw).symm.trans out) ▸ aw),out⟩
    · rintro ⟨a,y,rfl,ay,_,yx⟩
      have nt := (cert.names (p a)).mpr (qval_name_l (values ay))
      obtain ⟨d,_,td⟩ := cert.function.2.1 (p a).val nt
      exact (edges _ _).mpr ⟨read a ▸ nt,d,read a ▸ td,yx ▸ keep (p a) _ d (values ay) td⟩

end YesMetaZFC.Model.Forcing.Internal

import YesMetaZFC.Model.Forcing.Ground.BackgroundExtension
import YesMetaZFC.Model.Forcing.Extension.GenericSet
import YesMetaZFC.Model.SetTheory.ProjectCorrespondence
import YesMetaZFC.Model.Forcing.Ground.Ordinals

/-! # 共同泛型在原传递模型上的实际扩张 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {E : Structure.{u}}

/-- 用外层的同一个 L 构造传递的 P[L]，地面元素沿原检查映射保持值。 -/
theorem cc_common_model_l (z : E.Models ZF) {P S R : E.Domain} (tr : E.TransitiveSet P)
    (sP : E.mem S P) (rP : E.mem R P) {np : Nonempty {x // E.mem x P}}
    (zp : (rt_model_l P np).Models ZFC) (order : Cond_order_d E S R S)
    {g : E.Domain → Prop} (gen : Generic_d E S R S g)
    (j : E.Domain → (extension_l E z S R S g).Domain) (ji : Function.Injective j)
    (jf : ∀ a x, (extension_l E z S R S g).mem x (j a) ↔ ∃ b, E.mem b a ∧ j b = x)
    (jg : ∀ a, Gval_d E S R S g a (j a)) :
    let F := extension_l E z S R S g
    ∃ T L, F.TransitiveSet T ∧ F.MemberSubset (j P) T ∧ F.mem L T ∧
      (∀ x, F.mem x L ↔ ∃ p, g p ∧ j p = x) ∧
      (∀ x, F.mem x T ∧ F.IsOrdinal x ↔ ∃ a, E.mem a P ∧ E.IsOrdinal a ∧ j a = x) ∧
      ∃ nt : Nonempty {x // F.mem x T}, (rt_model_l T nt).Models ZFC := by
  let F := extension_l E z S R S g
  let zF := preserves_zf_l order z gen
  let I := kp_pair_l (ZF.modelsKP zF)
  let Q := rt_model_l P np
  have mem {a b : E.Domain} : F.mem (j a) (j b) ↔ E.mem a b := image_member_l j ji jf
  have tr' : F.TransitiveSet (j P) := by
    intro a ha b hb
    obtain ⟨a,ha₀,rfl⟩ := (jf P a).mp ha
    obtain ⟨b,hb₀,rfl⟩ := (jf a b).mp hb
    exact mem.mpr (tr a ha₀ b hb₀)
  obtain ⟨c,W,model,rel⟩ := smdl_membership_l I zF ⟨j S,mem.mpr sP⟩
  let src : Smem_d I c (j P) W := ⟨model,rel⟩
  let Q' := smdl_structure_l I (R := W) src.1.2.1
  let corr (a : Q.Domain) (b : Q'.Domain) := j a.val = b.val
  have mem' (a b : Q'.Domain) : Q'.mem a b ↔ F.mem a.val b.val :=
    ⟨fun h => ((src.2 _ _).mp h).2.2,fun h => (src.2 _ _).mpr ⟨a.property,b.property,h⟩⟩
  have zp' : Q'.Models ZFC := pc_models_l corr
    (fun a => ⟨⟨j a.val,mem.mpr a.property⟩,rfl⟩)
    (fun b => by obtain ⟨a,aP,ab⟩ := (jf P b.val).mp b.property; exact ⟨⟨a,aP⟩,ab⟩)
    (fun {a b x y} (ax : corr a x) (by₀ : corr b y) =>
      (mem (a := a.val) (b := b.val)).symm.trans (ax ▸ by₀ ▸ (mem' x y).symm))
    (fun ha hb => Subtype.ext (ha.symm.trans hb)) zp
  let zQ := ZFC.models_zf_l zp'
  let B : Q'.Domain := ⟨j S,mem.mpr sP⟩
  let D : Q'.Domain := ⟨j R,mem.mpr rP⟩
  have fi : Function.Injective (Subtype.val : Q'.Domain → F.Domain) := fun _ _ eq => Subtype.ext eq
  have ff := smem_full_l I src tr'
  have ent := image_entry_iff_l Subtype.val fi ff (KP.exists_pair (ZF.modelsKP zQ)) zF.1
  have ee := image_entry_iff_l j ji jf (KP.exists_pair (ZF.modelsKP z)) zF.1
  have O : Cond_order_d Q' B D B := by
    have unpack (p : Q'.Domain) (hp : Q'.mem p B) : ∃ a, E.mem a S ∧ j a = p.val :=
      (jf S p.val).mp ((mem' p B).mp hp)
    constructor
    · intro p hp
      obtain ⟨a,ha,eq⟩ := unpack p hp
      exact (ent p p D).mpr (eq ▸ (ee a a R).mp (order.refl a ha))
    · intro p q r hp hq hr pq qr
      obtain ⟨a,ha,ea⟩ := unpack p hp
      obtain ⟨b,hb,eb⟩ := unpack q hq
      obtain ⟨c,hc,ec⟩ := unpack r hr
      have ab := (ee a b R).mpr (ea.symm ▸ eb.symm ▸ (ent p q D).mp pq)
      have bc := (ee b c R).mpr (eb.symm ▸ ec.symm ▸ (ent q r D).mp qr)
      exact (ent p r D).mpr (ea ▸ ec ▸ (ee a c R).mp (order.trans a b c ha hb hc ab bc))
    · intro p hp pz
      obtain ⟨a,ha,eq⟩ := unpack p hp
      have az := (ee a S R).mpr (eq.symm ▸ (ent p B D).mp pz)
      exact fi (eq.symm.trans (congrArg j (order.zero a ha az)))
  obtain ⟨L,lmem,lg⟩ := gen.value_set_l z order j jg
  have coded : Gset_d B.val D.val B.val (j P) L := lg P
  let G := fun p : Q'.Domain => F.mem p.val L
  have generic := ((src.generic_code_l I zF.1 tr' (ZF.modelsKP zQ) B D B L).mp coded).2
  let X := extension_l Q' zQ B D B G
  obtain ⟨T,f,tt,ran,inj,full,fixed,onto⟩ := bg_extension_l zF src tr' zQ O coded
  obtain ⟨p,hp⟩ := generic.inhabited
  obtain ⟨k,ck,_,_,ord⟩ := check_map_ordinals_l O zQ generic hp
  have kg a := (gval_check_map_l O zQ generic hp k ck a (k a)).mpr rfl
  have same a : f (k a) = a.val := fixed a (k a) (kg a)
  have cover : F.MemberSubset (j P) T := fun x hx => by
    have eq : f (k ⟨x,hx⟩) = x := same ⟨x,hx⟩
    exact eq ▸ ran (k ⟨x,hx⟩)
  obtain ⟨L₀,read,_⟩ := generic.value_set_l zQ O k kg
  have lEq : f L₀ = L := zF.1.eq_of_same_members _ _ fun x => by
    rw [full]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨p,hp,rfl⟩ := (read a).mp ha
      exact (same p).symm ▸ hp
    · intro hx
      let p : Q'.Domain := ⟨x,tr' _ B.property x (coded.proper x hx).1⟩
      exact ⟨k p,(read _).mpr ⟨p,hx,rfl⟩,same p⟩
  let nt : Nonempty {x // F.mem x T} := ⟨⟨f (k p),ran (k p)⟩⟩
  let T₀ := rt_model_l T nt
  let h (x : X.Domain) (y : T₀.Domain) := f x = y.val
  have zt : T₀.Models ZFC := pc_models_l h
    (fun x => ⟨⟨f x,ran x⟩,rfl⟩) (fun y => onto y.val y.property)
    (fun {x y a b} (xa : h x a) (yb : h y b) => by
      change X.mem x y ↔ F.mem a.val b.val
      rw [← xa,← yb]
      exact (image_member_l f inj full).symm)
    (fun ha hb => Subtype.ext (ha.symm.trans hb)) (preserves_zfc_l O zp' generic)
  have ord_map {A B : Structure} (za : A.Models KP) (zb : B.Models KP)
      (i : A.Domain → B.Domain) (ii : Function.Injective i)
      (ifull : ∀ a x, B.mem x (i a) ↔ ∃ b, A.mem b a ∧ i b = x) (x : A.Domain) :
      A.IsOrdinal x ↔ B.IsOrdinal (i x) := by
    let ρ : Env A 1 := ⟨fun _ => x,fun _ => x⟩
    exact (KP.ord0_sat_l za ρ .newest).symm.trans
      ((delta0_image_l i ii ifull (KP.ord0_delta_l .newest) ρ).trans (KP.ord0_sat_l zb (image_env_l i ρ) .newest))
  have zk := ZF.modelsKP (preserves_zf_l O zQ generic)
  have zf := ZF.modelsKP zF
  have ordinals x : F.mem x T ∧ F.IsOrdinal x ↔ ∃ a, E.mem a P ∧ E.IsOrdinal a ∧ j a = x := by
    constructor
    · rintro ⟨xT,ox⟩
      obtain ⟨y,rfl⟩ := onto x xT
      have oy := (ord_map zk zf f inj full y).mpr ox
      obtain ⟨a,_,rfl⟩ := (ord y).mp oy
      obtain ⟨b,hb,eq⟩ := (jf P a.val).mp a.property
      exact ⟨b,hb,(ord_map (ZF.modelsKP z) zf j ji jf b).mpr (eq.symm ▸ ((same a) ▸ ox)),eq.trans (same a).symm⟩
    · rintro ⟨a,ha,oa,rfl⟩
      exact ⟨cover _ (mem.mpr ha),(ord_map (ZF.modelsKP z) zf j ji jf a).mp oa⟩
  exact ⟨T,L,tt,cover,lEq ▸ ran L₀,lmem,ordinals,nt,zt⟩

end YesMetaZFC.SetTheory.Stationary

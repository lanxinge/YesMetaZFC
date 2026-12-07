import YesMetaZFC.Model.Forcing.Ground.BackgroundExtension
import YesMetaZFC.Model.Forcing.Extension.GenericSet
import YesMetaZFC.Model.SetTheory.ProjectCorrespondence
import YesMetaZFC.Model.Forcing.Ground.Ordinals
import YesMetaZFC.SetTheory.Stationary.CountableCommonReals
import YesMetaZFC.SetTheory.Stationary.CountableSharpValue
import YesMetaZFC.SetTheory.Stationary.CountableSharpTower
import YesMetaZFC.SetTheory.Stationary.CountableSharpNamePool
import YesMetaZFC.SetTheory.Stationary.CountableSharpMeasured

section _merged_0_CountableCommonModel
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
  obtain_dep ⟨c,W,model,rel⟩ := smdl_membership_l I zF ⟨j S,mem.mpr sP⟩
  let src : Smem_d I c (j P) W := ⟨model,rel⟩
  let Q' := smdl_structure_l I (R := W) src.1.2.1
  let corr (a : Q.Domain) (b : Q'.Domain) := j a.val = b.val
  have mem' (a b : Q'.Domain) : Q'.mem a b ↔ F.mem a.val b.val :=
    ⟨fun h => ((src.2 _ _).mp h).2.2,fun h => (src.2 _ _).mpr ⟨a.property,b.property,h⟩⟩
  have zp' : Q'.Models ZFC := pc_models_l corr
    (fun a => ⟨⟨j a.val,mem.mpr a.property⟩,rfl⟩)
    (fun b => by obtain_dep ⟨a,aP,ab⟩ := (jf P b.val).mp b.property; exact ⟨⟨a,aP⟩,ab⟩)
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
      obtain_dep ⟨a,ha,eq⟩ := unpack p hp
      exact (ent p p D).mpr (eq ▸ (ee a a R).mp (order.refl a ha))
    · intro p q r hp hq hr pq qr
      obtain_dep ⟨a,ha,ea⟩ := unpack p hp
      obtain_dep ⟨b,hb,eb⟩ := unpack q hq
      obtain_dep ⟨c,hc,ec⟩ := unpack r hr
      have ab := (ee a b R).mpr (ea.symm ▸ eb.symm ▸ (ent p q D).mp pq)
      have bc := (ee b c R).mpr (eb.symm ▸ ec.symm ▸ (ent q r D).mp qr)
      exact (ent p r D).mpr (ea ▸ ec ▸ (ee a c R).mp (order.trans a b c ha hb hc ab bc))
    · intro p hp pz
      obtain_dep ⟨a,ha,eq⟩ := unpack p hp
      have az := (ee a S R).mpr (eq.symm ▸ (ent p B D).mp pz)
      exact fi (eq.symm.trans (congrArg j (order.zero a ha az)))
  obtain_dep ⟨L,lmem,lg⟩ := gen.value_set_l z order j jg
  have coded : Gset_d B.val D.val B.val (j P) L := lg P
  let G := fun p : Q'.Domain => F.mem p.val L
  have generic := ((src.generic_code_l I zF.1 tr' (ZF.modelsKP zQ) B D B L).mp coded).2
  let X := extension_l Q' zQ B D B G
  obtain_dep ⟨T,f,tt,ran,inj,full,fixed,onto⟩ := bg_extension_l zF src tr' zQ O coded
  obtain_dep ⟨p,hp⟩ := generic.inhabited
  obtain_dep ⟨k,ck,_,_,ord⟩ := check_map_ordinals_l O zQ generic hp
  have kg a := (gval_check_map_l O zQ generic hp k ck a (k a)).mpr rfl
  have same a : f (k a) = a.val := fixed a (k a) (kg a)
  have cover : F.MemberSubset (j P) T := fun x hx => by
    have eq : f (k ⟨x,hx⟩) = x := same ⟨x,hx⟩
    exact eq ▸ ran (k ⟨x,hx⟩)
  obtain_dep ⟨L₀,read,_⟩ := generic.value_set_l zQ O k kg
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
      obtain_dep ⟨b,hb,eq⟩ := (jf P a.val).mp a.property
      exact ⟨b,hb,(ord_map (ZF.modelsKP z) zf j ji jf b).mpr (eq.symm ▸ ((same a) ▸ ox)),eq.trans (same a).symm⟩
    · rintro ⟨a,ha,oa,rfl⟩
      exact ⟨cover _ (mem.mpr ha),(ord_map (ZF.modelsKP z) zf j ji jf a).mp oa⟩
  exact_pack ⟨T,L,tt,cover,lEq ▸ ran L₀,lmem,ordinals,nt,zt⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_0_CountableCommonModel

section _merged_1_CountableSharpCommon
/-! # 共同扩张中的实际实数基和 sharp 比较 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v w
variable {M : Structure.{u}} {E : Structure.{v}} {F : Structure.{w}}

/-- 两份实数使用相同地面自然数，完整图读取唯一确定其真实像。 -/
private theorem cs_real_image_l (zF : F.Models ZF) {N : Structure}
    (j : N.Domain → F.Domain)
    (jf : ∀ a x, F.mem x (j a) ↔ ∃ b, N.mem b a ∧ j b = x)
    (k : M.Domain → N.Domain) (ki : Function.Injective k)
    (kf : ∀ a x, N.mem x (k a) ↔ ∃ b, M.mem b a ∧ k b = x)
    (i : M.Domain → F.Domain) {ω : M.Domain} (fix : ∀ n, M.mem n ω → j (k n) = i n)
    {y : N.Domain} {x : F.Domain} (fy : Fn0_d (k ω) (k ω) y) (fx : Fn0_d (i ω) (i ω) x)
    (read : Fn_read_d i k y x) : j y = x := by
  have rel : ∀ p, N.mem p y → ∃ a b, KPair_d N p a b := fun p hp => by
    obtain_dep ⟨a,_,b,_,ab⟩ := fy.1 p hp
    exact ⟨a,b,ab⟩
  have rj : F.IsSetRelation (kp_pair_l (ZF.modelsKP zF)) (j y) := fun p hp => by
    obtain ⟨q,hq,rfl⟩ := (jf y p).mp hp
    obtain_dep ⟨a,b,ab⟩ := rel q hq
    exact ⟨j a,j b,image_kpair_l j jf ab⟩
  have trans : Fn_read_d i k y (j y) := by
    intro a b
    apply (image_entries_l j jf rel a b).trans
    constructor
    · rintro ⟨u,v,uv,ua,vb⟩
      obtain ⟨m,hm,rfl⟩ := (kf ω u).mp (fy.bound_l uv).1
      obtain ⟨n,hn,rfl⟩ := (kf ω v).mp (fy.bound_l uv).2
      exact ⟨m,n,(fix m hm).symm.trans ua,(fix n hn).symm.trans vb,uv⟩
    · rintro ⟨m,n,ma,nb,mn⟩
      obtain_dep ⟨a,ha,ea⟩ := (kf ω (k m)).mp (fy.bound_l mn).1
      obtain_dep ⟨b,hb,eb⟩ := (kf ω (k n)).mp (fy.bound_l mn).2
      exact ⟨k m,k n,mn,(fix m (ki ea ▸ ha)).trans ma,(fix n (ki eb ▸ hb)).trans nb⟩
  exact trans.unique_l (ZF.modelsKP zF) read rj (fn0_function_l (ZF.modelsKP zF) fx).1.1

variable (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local_alias "N" => cr_structure_l hZFC h
local_alias "NZ" => ZFC.models_zf_l (cr_models_zfc_l hZFC h)

/-- 同一外层泛型同时给出 T=P[L]、原 V[H] 的满成员呈示和同一个实际实数集。 -/
theorem cr_common_real_model_l (z : E.Models ZF) (e : M.Domain → E.Domain)
    (ei : Function.Injective e) (ef : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {Ht : E.Domain} (hits : ∀ x, E.mem x Ht ↔ ∃ p, G p ∧ e p = x)
    (inc : ∀ i j δ ε, M.SuccessorOf j i → Rd_entry_d i δ η → Rd_entry_d j ε η → M.mem δ ε)
    (above : M.mem ω m) (reg : M.IsRegularCardinal I m) (strong : M.IsStrongLimitCardinal I m)
    (acc : Acc M.mem W)
    {A₀ q C R₀ C₀ S₀ j₀ D f A P₀ : E.Domain} (quot : Fe_quotient_d Z (G := G) e W A₀ q C R₀)
    (lo : Wc_iso_d C₀ S₀ D f) (map : E.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP z)) j₀ C₀ C)
    {b μ : (N).Domain} (ib : Cr_image_d hZFC h W b) (rank : V_d (kp_pair_l (ZF.modelsKP NZ)) μ b)
    (nb : Nonempty {p // (N).mem p b}) (model : (rt_model_l b nb).Models ZFC)
    (rel : Cr_rank_iso_d hZFC h e q j₀ f D b) (nd : Nonempty {x // E.mem x D})
    (modelD : (rt_model_l D nd).Models ZFC) (readA : ∀ x, E.mem x A ↔ E.mem x D ∧ Fn0_d (e ω) (e ω) x)
    (tr : E.TransitiveSet P₀) (fixed : E.MemberSubset (e W) P₀)
    {np : Nonempty {x // E.mem x P₀}} (modelP : (rt_model_l P₀ np).Models ZFC)
    (trace : ∀ Q, M.mem Q W → ∃ H, E.mem H P₀ ∧ ∀ x, E.mem x H ↔ ∃ p, M.mem p Q ∧ G p ∧ e p = x)
    {B T σ : M.Domain} (product : Fp_product_d Z ω η B T) (name : Rp_name_d Z ω η B σ)
    (bW : M.mem B W) (tW : M.mem T W)
    {S V : E.Domain} (poset : Cc_poset_d hZFC e G ω η B T S V) {g : E.Domain → Prop} (gen : Generic_d E S V S g) :
    let F := extension_l E z S V S g
    ∃ j : E.Domain → F.Domain, Function.Injective j ∧
      (∀ a x, F.mem x (j a) ↔ ∃ y, E.mem y a ∧ j y = x) ∧
      (∀ a, Gval_d E S V S g a (j a)) ∧
      ∃ H, F.MemberSubset H (j (e B)) ∧
        let G₀ := fun p => F.mem (j (e p)) H
        let N₀ := extension_l M Z B T B G₀
        Generic_d M B T B G₀ ∧ ∃ A_H, Qval_d M B T B G₀ σ A_H ∧
          ∃ k : M.Domain → N₀.Domain, Function.Injective k ∧
            (∀ a x, N₀.mem x (k a) ↔ ∃ b, M.mem b a ∧ k b = x) ∧
            (∀ a, Gval_d M B T B G₀ a (k a)) ∧
            ∃ l : N₀.Domain → F.Domain, Function.Injective l ∧
              (∀ a x, F.mem x (l a) ↔ ∃ b, N₀.mem b a ∧ l b = x) ∧
              (∀ a, M.mem a W → l (k a) = j (e a)) ∧
              (∀ a, Acc M.mem a → l (k a) = j (e a)) ∧ l A_H = j A ∧
              ∃ X, F.TransitiveSet X ∧ F.MemberSubset (j P₀) X ∧ F.MemberSubset (j D) X ∧ F.mem H X ∧
                (∀ x, F.mem x X ∧ F.IsOrdinal x ↔ ∃ a, E.mem a P₀ ∧ E.IsOrdinal a ∧ j a = x) ∧
                ∃ nx : Nonempty {x // F.mem x X}, (rt_model_l X nx).Models ZFC := by
  let F := extension_l E z S V S g
  let zF := preserves_zf_l poset.order z gen
  have wW := ZF.v_ordinal_mem_l I Z h.rank above
  have zP := ZFC.models_zf_l modelP
  have low := cr_rank_in_p_l hZFC h z e ei ef above reg strong quot lo map rel ib tr fixed zP trace
  obtain_dep ⟨sP,vP⟩ := cc_poset_in_p_l hZFC h z e ei ef product wW bW tW reg.isLimitOrdinal poset tr fixed zP trace
  obtain_dep ⟨j,ji,jf,jg,H,sub,gH,union,A_H,value,k,ki,kf,kg,reals,onto⟩ :=
    cr_common_real_union_l hZFC h z e ei ef hits reg.isLimitOrdinal inc quot ib rank nb model lo.transitive rel nd modelD readA product name poset gen
  let i := j ∘ e
  have ii : Function.Injective i := ji.comp ei
  have ifull a x : F.mem x (i a) ↔ ∃ b, M.mem b a ∧ i b = x := by
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := (jf (e a) x).mp hx
      obtain ⟨b,hb,rfl⟩ := (ef a y).mp hy
      exact ⟨b,hb,rfl⟩
    · rintro ⟨b,hb,rfl⟩
      exact (jf _ _).mpr ⟨e b,(ef _ _).mpr ⟨b,hb,rfl⟩,rfl⟩
  have htrace x : F.mem x H ↔ ∃ p, F.mem (i p) H ∧ i p = x := by
    constructor
    · intro hx
      obtain ⟨p,_,rfl⟩ := (ifull B x).mp (sub x hx)
      exact ⟨p,hx,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact hp
  obtain_dep ⟨l,li,lf,fix⟩ := cs_generic_image_l Z zF (product.order_l Z) gH i ii ifull htrace
  have lg a (ha : M.mem a W) := fix k kg a (acc.inv ha)
  have ln a (ha : M.mem a ω) := lg a (v_transitive_l I h.rank ω wW a ha)
  have same : l A_H = j A := zF.1.eq_of_same_members _ _ fun x => by
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := (lf A_H x).mp hx
      obtain_dep ⟨fy,v,hv,read⟩ := onto y hy
      have eq := cs_real_image_l zF l lf k ki kf i ln fy ((reals v).mp hv).1 read
      exact eq.symm ▸ hv
    · intro hx
      obtain_dep ⟨fx,y,hy,read⟩ := (reals x).mp hx
      have eq := cs_real_image_l zF l lf k ki kf i ln (onto y hy).1 fx read
      exact (lf A_H x).mpr ⟨y,hy,eq⟩
  obtain_dep ⟨X,L,trX,keep,lX,readL,ord,nx,zX⟩ := cc_common_model_l z tr sP vP modelP poset.order gen j ji jf jg
  have old {a : M.Domain} (ha : M.mem a W) : F.mem (i a) X :=
    keep _ ((image_member_l j ji jf).mpr (fixed _ ((image_member_l e ei ef).mpr ha)))
  have hX := poset.union_in_model_l hZFC z ei ef gen j ji jf trX lX (old bW) (old tW) readL sub union (ZFC.models_zf_l zX)
  have dX : F.MemberSubset (j D) X := fun x hx => keep x ((image_subset_iff_l j ji jf).mpr low x hx)
  exact_pack ⟨j,ji,jf,jg,H,sub,gH,A_H,value,k,ki,kf,kg,l,li,lf,lg,fix k kg,same,X,trX,keep,dX,hX,ord,nx,zX⟩

/-- 在同一正则比较高度上，左侧 SH31 的实际值和右侧原乘积的实际值给出 SH32。
    同时把地面任务码的成员关系读回原全乘积的顶条件。 -/
theorem cr_common_sharp_at_l (z : E.Models ZF) (zF : F.Models ZF)
    (e : M.Domain → E.Domain) (j : E.Domain → F.Domain) (ji : Function.Injective j)
    (jf : ∀ a x, F.mem x (j a) ↔ ∃ b, E.mem b a ∧ j b = x)
    (ii : Function.Injective (j ∘ e)) (ifull : ∀ a x, F.mem x (j (e a)) ↔ ∃ b, M.mem b a ∧ j (e b) = x)
    {B C σ δ : M.Domain} (product : Fp_product_d Z ω η B C) (name : Rp_name_d Z ω η B σ)
    {H X : F.Domain} (hH : F.MemberSubset H (j (e B)))
    (gen : Generic_d M B C B (fun p => F.mem (j (e p)) H))
    (k : M.Domain → (extension_l M Z B C B (fun p => F.mem (j (e p)) H)).Domain)
    (kg : ∀ a, Gval_d M B C B (fun p => F.mem (j (e p)) H) a (k a))
    (l : (extension_l M Z B C B (fun p => F.mem (j (e p)) H)).Domain → F.Domain)
    (li : Function.Injective l)
    (lf : ∀ a x, F.mem x (l a) ↔ ∃ b, (extension_l M Z B C B (fun p => F.mem (j (e p)) H)).mem b a ∧ l b = x)
    (fix : ∀ a, M.mem a W → l (k a) = j (e a))
    (wW : M.mem ω W) (bW : M.mem B W) (δm : M.mem δ m) (acc : Acc M.mem W) (lim : M.IsLimitOrdinal m)
    {c S : M.Domain} (src : Smem_d I c W S) (native : (smdl_structure_l I (R := S) src.1.2.1).Models ZF)
    {q j₀ f D A BN : E.Domain} {b t w r α d : (N).Domain}
    (rel : Cr_rank_iso_d hZFC h e q j₀ f D b) (trD : E.TransitiveSet D) (rank : V_d (kp_pair_l (ZF.modelsKP NZ)) t b)
    (tLim : (N).IsLimitOrdinal t) (αt : (N).mem α t)
    (wc : Cr_rank_copy_d hZFC h e q j₀ f w (e ω)) (rc : Cr_rank_copy_d hZFC h e q j₀ f r A)
    (dc : Cr_rank_copy_d hZFC h e q j₀ f d BN) (αc : Cr_rank_copy_d hZFC h e q j₀ f α (e δ))
    {nb : Nonempty {p // (N).mem p b}} (zb : (rt_model_l b nb).Models ZF) (short : Cr_sharp_club_d NZ w r α d)
    (tr : F.TransitiveSet X) (hX : F.mem H X) (dX : F.MemberSubset (j D) X)
    (fixed : ∀ a, M.mem a W → F.mem (j (e a)) X)
    {nx : Nonempty {x // F.mem x X}} (zX : (rt_model_l X nx).Models ZF)
    (regX : (rt_model_l X nx).IsRegularCardinal (kp_pair_l (ZF.modelsKP zX)) ⟨j (e δ),fixed δ (ZF.v_ordinal_mem_l I Z h.rank δm)⟩)
    {A_H E_H : (extension_l M Z B C B (fun p => F.mem (j (e p)) H)).Domain}
    (av : Qval_d M B C B (fun p => F.mem (j (e p)) H) σ A_H) (aEq : l A_H = j A)
    (regH : (extension_l M Z B C B (fun p => F.mem (j (e p)) H)).IsRegularCardinal
      (kp_pair_l (ZF.modelsKP (preserves_zf_l (product.order_l Z) Z gen))) (k δ))
    (right : Cr_sharp_club_d (preserves_zf_l (product.order_l Z) Z gen) (k ω) A_H (k δ) E_H) :
    F.mem (j BN) X ∧ j BN = l E_H ∧
    ∀ r, M.mem r W → ∀ {o σw σδ σr}, (∀ x, ¬ M.mem x o) →
      Check_d M o ω σw → Check_d M o δ σδ → Check_d M o r σr →
      (E.mem (e r) BN ↔ Forces_d M B C B (cr_sharp_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
        (⟨fun i => [σw,σ,σδ,σr].get i,fun _ => σ⟩ : Env M 4) o) := by
  let O := product.order_l Z
  let zH := preserves_zf_l O Z gen
  have δW := ZF.v_ordinal_mem_l I Z h.rank δm
  have δk : (extension_l M Z B C B (fun p => F.mem (j (e p)) H)).mem (k δ) (k m) := by
    obtain_dep ⟨p,hp⟩ := gen.inhabited
    obtain_dep ⟨l',checks,full,inj⟩ := check_map_l O Z gen hp
    have eq : l' = k := funext fun a => (gval_check_map_l O Z gen hp l' checks a (k a)).mp (kg a)
    subst l'
    exact (image_member_l k inj full).mpr δm
  obtain_dep ⟨_,_,leftShort⟩ := short
  obtain_dep ⟨δ₀,_,_,copy,_,_,_,hw,ha,hδ,hB,_,_,left⟩ :=
    cr_sharp_left_model_l hZFC h z zF rel trD rank tLim αt wc rc dc zb leftShort j ji jf tr dX zX
  have eq := (rel.compare α α δ₀ (e δ) copy αc).1.mp rfl
  subst δ₀
  obtain_dep ⟨H₁,g₁,right⟩ := right
  obtain ⟨hH₁,hg₁⟩ := cr_capture_sharp_club_l Z zF h.rank lim src native bW acc O gen k kg
    (j ∘ e) ii ifull l lf hH (fun _ => Iff.rfl) tr hX fixed zX δk right
  have moved := Cr_sharp_at_d.image_l zH zF l li lf right
  rw [fix ω wW,fix δ δW,aEq] at moved
  obtain_dep ⟨_,valD,cert⟩ := Cr_sharp_at_d.in_transitive_l zF moved tr zX hw ha hδ hH₁ hg₁
  have eqT := Cr_sharp_club_d.eq_l zX regX ⟨_,_,left⟩ ⟨_,_,cert⟩
  have out : j BN = l E_H := (congrArg Subtype.val eqT).trans valD
  refine ⟨hB,out,?_⟩
  intro r hr o sw sd sr empty cw cd cr
  have v := (image_member_l j ji jf (a := e r) (b := BN)).symm
  rw [out,← fix r hr] at v
  exact v.trans ((image_member_l l li lf).trans
    (cr_sharp_top_read_l hZFC name h.omega h.heights product empty cw cd cr gen k kg av regH right).symm)

end YesMetaZFC.SetTheory.Stationary
end _merged_1_CountableSharpCommon

import YesMetaZFC.Model.Forcing.Collapse.FirstBlockReplace

/-! # 联合积的有限前缀保留原标签 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 右侧有限前缀的正则恒等包含，在左侧乘上原小偏序后仍是正则恒等包含。 -/
theorem Prod_d.prefix_reg_l {Q T P R J U n C S D V ω η : M.Domain}
    (joint : Prod_d Z Q T P R J U) (short : Prod_d Z Q T C S D V)
    (stage : Fp_prefix_d Z ω η n C S) (full : Fp_product_d Z ω η P R)
    (hn : M.mem n ω) (O : Cond_order_d M Q T Q) :
    ∃ F, Reg_map_d M D V D J U J F ∧
      ∀ p q, Entry_d M p q F ↔ M.mem p D ∧ q = p := by
  obtain ⟨F,_,entries⟩ := aut_id_l Z D V D
  obtain ⟨E,reg,inc⟩ := stage.regular_l Z full hn
  have sub {p} (hp : M.mem p C) : M.mem p P := ((stage.product_read_l Z full hn).1 p).mp hp |>.1
  have move {p} (hp : M.mem p D) : M.mem p J := by
    obtain ⟨q,hq,s,hs,qs⟩ := (short.pair p).mp hp
    exact (joint.pair p).mpr ⟨q,hq,s,sub hs,qs⟩
  have nz {p D} (hp : M.mem p D) : p ≠ D := fun e => KP.mem_irrefl_d (ZF.modelsKP Z) D (e ▸ hp)
  have id {p} (hp : M.mem p C) : Entry_d M p p E := (inc p p).mpr ⟨hp,rfl⟩
  refine ⟨F,⟨fun p hp _ => ⟨p,(entries p p).mpr ⟨hp,rfl⟩⟩,?_,?_,?_,?_⟩,entries⟩
  · intro p q pq
    obtain ⟨hp,e⟩ := (entries p q).mp pq
    subst q
    exact ⟨hp,nz hp,move hp,nz (move hp)⟩
  · intro p q x y px qy pq
    obtain ⟨hp,ep⟩ := (entries p x).mp px
    obtain ⟨hq,eq⟩ := (entries q y).mp qy
    subst x y
    obtain ⟨a,_,b,hb,pair⟩ := (short.pair p).mp hp
    obtain ⟨c,_,d,hd,pair'⟩ := (short.pair q).mp hq
    obtain ⟨ac,bd⟩ := (short.pair_order_l Z hp hq pair pair').mp pq
    exact (joint.pair_order_l Z (move hp) (move hq) pair pair').mpr
      ⟨ac,reg.mono b d b d (id hb) (id hd) bd⟩
  · intro p q x y px qy cmp
    obtain ⟨hp,ep⟩ := (entries p x).mp px
    obtain ⟨hq,eq⟩ := (entries q y).mp qy
    subst x y
    obtain ⟨a,_,b,hb,pair⟩ := (short.pair p).mp hp
    obtain ⟨c,_,d,hd,pair'⟩ := (short.pair q).mp hq
    obtain ⟨v,vp,vq⟩ := cmp
    obtain ⟨e,he,f,hf,vf⟩ := (joint.pair v).mp vp.1
    obtain ⟨ea,fb⟩ := (joint.pair_order_l Z vp.1 (move hp) vf pair).mp vp.2.2
    obtain ⟨ec,fd⟩ := (joint.pair_order_l Z vp.1 (move hq) vf pair').mp vq
    obtain ⟨r,rb,rd⟩ := reg.compat b d b d (id hb) (id hd) ⟨f,⟨hf,nz hf,fb⟩,fd⟩
    obtain ⟨w,wr⟩ := (I).total e r
    have hw := (short.pair w).mpr ⟨e,he,r,rb.1,wr⟩
    exact ⟨w,⟨hw,nz hw,(short.pair_order_l Z hw hp wr pair).mpr ⟨ea,rb.2.2⟩⟩,
      (short.pair_order_l Z hw hq wr pair').mpr ⟨ec,rd⟩⟩
  · intro x hx _ p y py xy
    obtain ⟨hp,ep⟩ := (entries p y).mp py
    subst y
    obtain ⟨a,ha,b,hb,xb⟩ := (joint.pair x).mp hx
    obtain ⟨c,_,d,hd,pd⟩ := (short.pair p).mp hp
    have bd := ((joint.pair_order_l Z hx (move hp) xb pd).mp xy).2
    obtain ⟨r,hr,_,red⟩ := reg.reduction b hb (nz hb) d d (id hd) bd
    obtain ⟨w,wr⟩ := (I).total a r
    have hw := (short.pair w).mpr ⟨a,ha,r,hr,wr⟩
    refine ⟨w,hw,nz hw,fun t v tv tw => ?_⟩
    obtain ⟨ht,et⟩ := (entries t v).mp tv
    subst v
    obtain ⟨e,he,f,hf,tf⟩ := (short.pair t).mp ht
    obtain ⟨ea,fr⟩ := (short.pair_order_l Z ht hw tf wr).mp tw
    obtain ⟨s,sb,sf⟩ := red f f (id hf) fr
    obtain ⟨l,ls⟩ := (I).total e s
    have hl := (joint.pair l).mpr ⟨e,he,s,sb.1,ls⟩
    exact ⟨l,⟨hl,nz hl,(joint.pair_order_l Z hl hx ls xb).mpr ⟨ea,sb.2.2⟩⟩,
      (joint.pair_order_l Z hl (move ht) ls tf).mpr ⟨O.refl e he,sf⟩⟩

/-- 联合积的前缀滤子以原条件的成员关系截取，原名字在两层直接取同一个值。 -/
theorem Prod_d.prefix_extension_l {Q T P R J U n C S D V ω η W b : M.Domain}
    (joint : Prod_d Z Q T P R J U) (short : Prod_d Z Q T C S D V)
    (stage : Fp_prefix_d Z ω η n C S) (full : Fp_product_d Z ω η P R)
    (hw : M.IsOmega ω) (hn : M.mem n ω) (heights : M.IsSetFunctionFromTo I η ω W)
    (O : Cond_order_d M Q T Q) (OJ : Cond_order_d M J U J) (OD : Cond_order_d M D V D)
    (hb : M.mem b Q) (top : ∀ q, M.mem q Q → Entry_d M q b T)
    {F : M.Domain → Prop} (gen : Generic_d M J U J F) :
    let H := fun p => M.mem p D ∧ F p
    let X := Internal.extension_l M Z D V D H
    let Y := Internal.extension_l M Z J U J F
    Generic_d M D V D H ∧
      ∃ i : X.Domain → Y.Domain, Function.Injective i ∧
        (∀ a x, Y.mem x (i a) ↔ ∃ c, X.mem c a ∧ i c = x) ∧
        ∀ a t, Qval_d M D V D H t a → Qval_d M J U J F t (i a) := by
  obtain ⟨E,reg,en⟩ := joint.prefix_reg_l Z short stage full hn O
  let OP := full.order_l Z
  obtain ⟨A,_,ag,ar⟩ := joint.right_map_l Z O OP hb top
  obtain ⟨p,hp⟩ := gen.inhabited
  obtain ⟨q,hq,r,hr,qr⟩ := (joint.pair p).mp (gen.proper p hp).1
  obtain ⟨s,rs⟩ := (I).total b r
  have hs := (joint.pair s).mpr ⟨b,hb,r,hr,rs⟩
  have ps := (joint.pair_order_l Z (gen.proper p hp).1 hs qr rs).mpr ⟨top q hq,OP.refl r hr⟩
  let K := Pull_generic_d M A F
  have k := reg_generic_l OP OJ Z ar gen ⟨r,s,(ag r s).mpr ⟨hr,rs⟩,gen.upward p s hp hs ps⟩
  obtain ⟨kn,_⟩ := stage.extension_l Z full hw hn heights k
  obtain ⟨t,ht,tK⟩ := kn.inhabited
  obtain ⟨v,tv,vF⟩ := tK
  have hv := (short.pair v).mpr ⟨b,hb,t,ht,((ag t v).mp tv).2⟩
  have hit : ∃ p, Pull_generic_d M E F p := ⟨v,v,(en v v).mpr ⟨hv,rfl⟩,vF⟩
  have same : Pull_generic_d M E F = (fun p => M.mem p D ∧ F p) := funext fun p => propext
    ⟨fun ⟨q,pq,hq⟩ => ⟨((en p q).mp pq).1,((en p q).mp pq).2 ▸ hq⟩,
     fun ⟨hp,hpF⟩ => ⟨p,(en p p).mpr ⟨hp,rfl⟩,hpF⟩⟩
  have gg := reg_generic_l OD OJ Z reg gen hit
  have emb := stage_extension_l OD OJ Z reg gen hit
  rw [same] at gg emb
  obtain ⟨e,values,full',ei⟩ := emb
  exact ⟨gg,e,ei,full',fun a t at' => values a t t at' (nmap_identity_l Z en (qval_name_l at'))⟩

end YesMetaZFC.Model.Forcing.Internal

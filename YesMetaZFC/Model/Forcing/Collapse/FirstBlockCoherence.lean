import YesMetaZFC.Model.Forcing.Collapse.FirstBlockReplace

section _merged_0_ProductPrefixJoint
/-! # 联合积的有限前缀保留原标签 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 右侧有限前缀的正则恒等包含，在左侧乘上原小偏序后仍是正则恒等包含。 -/
theorem Prod_d.prefix_reg_l {Q T P R J U n C S D V ω η : M.Domain}
    (joint : Prod_d Z Q T P R J U) (short : Prod_d Z Q T C S D V)
    (stage : Fp_prefix_d Z ω η n C S) (full : Fp_product_d Z ω η P R)
    (hn : M.mem n ω) (O : Cond_order_d M Q T Q) :
    ∃ F, Reg_map_d M D V D J U J F ∧
      ∀ p q, Entry_d M p q F ↔ M.mem p D ∧ q = p := by
  obtain_dep ⟨F,_,entries⟩ := aut_id_l Z D V D
  obtain_dep ⟨E,reg,inc⟩ := stage.regular_l Z full hn
  have sub {p} (hp : M.mem p C) : M.mem p P := ((stage.product_read_l Z full hn).1 p).mp hp |>.1
  have move {p} (hp : M.mem p D) : M.mem p J := by
    obtain_dep ⟨q,hq,s,hs,qs⟩ := (short.pair p).mp hp
    exact (joint.pair p).mpr ⟨q,hq,s,sub hs,qs⟩
  have nz {p D} (hp : M.mem p D) : p ≠ D := fun e => KP.mem_irrefl_d (ZF.modelsKP Z) D (e ▸ hp)
  have id {p} (hp : M.mem p C) : Entry_d M p p E := (inc p p).mpr ⟨hp,rfl⟩
  refine ⟨F,⟨fun p hp _ => ⟨p,(entries p p).mpr ⟨hp,rfl⟩⟩,?_,?_,?_,?_⟩,entries⟩
  · intro p q pq
    obtain_dep ⟨hp,e⟩ := (entries p q).mp pq
    subst q
    exact ⟨hp,nz hp,move hp,nz (move hp)⟩
  · intro p q x y px qy pq
    obtain_dep ⟨hp,ep⟩ := (entries p x).mp px
    obtain_dep ⟨hq,eq⟩ := (entries q y).mp qy
    subst x y
    obtain_dep ⟨a,_,b,hb,pair⟩ := (short.pair p).mp hp
    obtain_dep ⟨c,_,d,hd,pair'⟩ := (short.pair q).mp hq
    obtain_dep ⟨ac,bd⟩ := (short.pair_order_l Z hp hq pair pair').mp pq
    exact (joint.pair_order_l Z (move hp) (move hq) pair pair').mpr
      ⟨ac,reg.mono b d b d (id hb) (id hd) bd⟩
  · intro p q x y px qy cmp
    obtain_dep ⟨hp,ep⟩ := (entries p x).mp px
    obtain_dep ⟨hq,eq⟩ := (entries q y).mp qy
    subst x y
    obtain_dep ⟨a,_,b,hb,pair⟩ := (short.pair p).mp hp
    obtain_dep ⟨c,_,d,hd,pair'⟩ := (short.pair q).mp hq
    obtain_dep ⟨v,vp,vq⟩ := cmp
    obtain_dep ⟨e,he,f,hf,vf⟩ := (joint.pair v).mp vp.1
    obtain_dep ⟨ea,fb⟩ := (joint.pair_order_l Z vp.1 (move hp) vf pair).mp vp.2.2
    obtain_dep ⟨ec,fd⟩ := (joint.pair_order_l Z vp.1 (move hq) vf pair').mp vq
    obtain_dep ⟨r,rb,rd⟩ := reg.compat b d b d (id hb) (id hd) ⟨f,⟨hf,nz hf,fb⟩,fd⟩
    obtain_dep ⟨w,wr⟩ := (I).total e r
    have hw := (short.pair w).mpr ⟨e,he,r,rb.1,wr⟩
    exact ⟨w,⟨hw,nz hw,(short.pair_order_l Z hw hp wr pair).mpr ⟨ea,rb.2.2⟩⟩,
      (short.pair_order_l Z hw hq wr pair').mpr ⟨ec,rd⟩⟩
  · intro x hx _ p y py xy
    obtain_dep ⟨hp,ep⟩ := (entries p y).mp py
    subst y
    obtain_dep ⟨a,ha,b,hb,xb⟩ := (joint.pair x).mp hx
    obtain_dep ⟨c,_,d,hd,pd⟩ := (short.pair p).mp hp
    have bd := ((joint.pair_order_l Z hx (move hp) xb pd).mp xy).2
    obtain_dep ⟨r,hr,_,red⟩ := reg.reduction b hb (nz hb) d d (id hd) bd
    obtain_dep ⟨w,wr⟩ := (I).total a r
    have hw := (short.pair w).mpr ⟨a,ha,r,hr,wr⟩
    refine ⟨w,hw,nz hw,fun t v tv tw => ?_⟩
    obtain_dep ⟨ht,et⟩ := (entries t v).mp tv
    subst v
    obtain_dep ⟨e,he,f,hf,tf⟩ := (short.pair t).mp ht
    obtain_dep ⟨ea,fr⟩ := (short.pair_order_l Z ht hw tf wr).mp tw
    obtain_dep ⟨s,sb,sf⟩ := red f f (id hf) fr
    obtain_dep ⟨l,ls⟩ := (I).total e s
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
  obtain_dep ⟨E,reg,en⟩ := joint.prefix_reg_l Z short stage full hn O
  let OP := full.order_l Z
  obtain_dep ⟨A,_,ag,ar⟩ := joint.right_map_l Z O OP hb top
  obtain_dep ⟨p,hp⟩ := gen.inhabited
  obtain_dep ⟨q,hq,r,hr,qr⟩ := (joint.pair p).mp (gen.proper p hp).1
  obtain_dep ⟨s,rs⟩ := (I).total b r
  have hs := (joint.pair s).mpr ⟨b,hb,r,hr,rs⟩
  have ps := (joint.pair_order_l Z (gen.proper p hp).1 hs qr rs).mpr ⟨top q hq,OP.refl r hr⟩
  let K := Pull_generic_d M A F
  have k := reg_generic_l OP OJ Z ar gen ⟨r,s,(ag r s).mpr ⟨hr,rs⟩,gen.upward p s hp hs ps⟩
  obtain_dep ⟨kn,_⟩ := stage.extension_l Z full hw hn heights k
  obtain_dep ⟨t,ht,tK⟩ := kn.inhabited
  obtain_dep ⟨v,tv,vF⟩ := tK
  have hv := (short.pair v).mpr ⟨b,hb,t,ht,((ag t v).mp tv).2⟩
  have hit : ∃ p, Pull_generic_d M E F p := ⟨v,v,(en v v).mpr ⟨hv,rfl⟩,vF⟩
  have same : Pull_generic_d M E F = (fun p => M.mem p D ∧ F p) := funext fun p => propext
    ⟨fun ⟨q,pq,hq⟩ => ⟨((en p q).mp pq).1,((en p q).mp pq).2 ▸ hq⟩,
     fun ⟨hp,hpF⟩ => ⟨p,(en p p).mpr ⟨hp,rfl⟩,hpF⟩⟩
  have gg := reg_generic_l OD OJ Z reg gen hit
  have emb := stage_extension_l OD OJ Z reg gen hit
  rw [same] at gg emb
  obtain_dep ⟨e,values,full',ei⟩ := emb
  exact ⟨gg,e,ei,full',fun a t at' => values a t t at' (nmap_identity_l Z en (qval_name_l at'))⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_ProductPrefixJoint

section _merged_1_FirstBlockCoherence
/-! # 首块吸收的有限前缀与全扩张逐名字交换 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "ext" => Internal.extension_l

/-- 先从实际联合滤子选一张首块图，再沿这张图同时吸收全积和每个非空前缀。 -/
theorem fp_first_coherent_l {ω η κ o n W P R Q T J U b : M.Domain}
    (hw : M.IsOmega ω) (ho : M.mem o ω) (empty : ∀ x, ¬ M.mem x o)
    (hn : M.mem n ω) (succ : M.SuccessorOf n o)
    (heights : M.IsSetFunctionFromTo I η ω W) (row : Entry_d M o κ η)
    (card : M.IsUncountableCardinal I ω κ) (size : M.CardinalLessOrEqual I Q κ)
    (O : Cond_order_d M Q T Q) (hb : M.mem b Q) (top : ∀ q, M.mem q Q → Entry_d M q b T)
    (product : Fp_product_d Z ω η P R)
    (joint : Prod_d Z Q T P R J U) (OJ : Cond_order_d M J U J)
    {F : M.Domain → Prop} (gen : Generic_d M J U J F) :
    ∃ G : M.Domain → Prop, Generic_d M P R P G ∧
      ∃ f : (ext M Z P R P G).Domain → (ext M Z J U J F).Domain,
        (∀ a b, a ∈ b ↔ f a ∈ f b) ∧ Function.Injective f ∧ Function.Surjective f ∧
        (∀ a x, Gval_d M P R P G a x ↔ Gval_d M J U J F a (f x)) ∧
        ∀ m C S t, M.mem m ω → m ≠ o → Fp_stage_d Z ω η m C S t →
          ∃ D V, Prod_d Z Q T C S D V ∧ Cond_order_d M D V D ∧
            let H := fun p => M.mem p C ∧ G p
            let K := fun p => M.mem p D ∧ F p
            let X := ext M Z C S C H
            let Y := ext M Z D V D K
            Generic_d M C S C H ∧ Generic_d M D V D K ∧
            ∃ e : X.Domain → Y.Domain, (∀ a b, a ∈ b ↔ e a ∈ e b) ∧
              Function.Injective e ∧ Function.Surjective e ∧
              (∀ a x, Gval_d M C S C H a x ↔ Gval_d M D V D K a (e x)) ∧
              ∀ x y, (∃ τ, Qval_d M C S C H τ x ∧ Qval_d M P R P G τ y) ↔
                ∃ σ, Qval_d M D V D K σ (e x) ∧ Qval_d M J U J F σ (f y) := by
  let OP := product.order_l Z
  obtain_dep ⟨C₁,S₁,t₁,first⟩ := product.stage_l Z hw hn heights
  let O₁ := first.stage.order_l Z
  obtain_dep ⟨A,B,small,OA⟩ := product_order_l Z O O₁
  obtain ⟨g₁,_⟩ := joint.prefix_extension_l Z small first.stage product hw hn heights O OJ OA hb top gen
  obtain_dep ⟨a,F₁,ha,map⟩ := first_prefix_absorb_l zC hw card size ho empty hn succ heights.1 row O top hb first.stage small OA g₁
  obtain_dep ⟨q₀,hq₀,s₀,hs₀,pair₀⟩ := (small.pair a).mp ha.1
  have fs₀ := (first.stage.conditions s₀).mp hs₀
  have hsP : M.mem s₀ P := (product.conditions s₀).mpr ⟨n,hn,fs₀⟩
  have cut₀ : M.IsRestrictionOf I s₀ s₀ n :=
    ⟨fs₀.function.1,fun i s => ⟨fun h => ⟨(fs₀.domain i).mpr ⟨s,h⟩,h⟩,And.right⟩⟩
  have noTail : ∀ p, M.mem p P → Fr_tail_d n p s₀ := fun _ _ i s hi hs =>
    (hi ((fs₀.domain i).mpr ⟨s,hs⟩)).elim
  obtain_dep ⟨L,Lmap,Ledges⟩ := fp_first_replace_l Z hw empty hn succ first.stage (Or.inl product) OP OJ
    small joint map ha.1 pair₀ pair₀ hsP cut₀ noTail
  let G := Pull_generic_d M L F
  have g : Generic_d M P R P G := reg_generic_l OP OJ Z Lmap.toReg_map_d gen
    (Lmap.toReg_map_d.dense_hit_l Z OJ gen ha.2 Lmap.dense)
  obtain_dep ⟨f,fval,fmem,fi,fo,fg⟩ := Lmap.toReg_map_d.dense_ground_values_l Z OP OJ Lmap.functional gen ha.2 Lmap.dense
  refine_pack ⟨G,g,f,fmem,fi,fo,fg,?_⟩
  intro m C S t hm pos stage
  let OS := stage.stage.order_l Z
  obtain_dep ⟨D,V,short,OD⟩ := product_order_l Z O OS
  obtain_dep ⟨k,i,ii,_,iv⟩ := joint.prefix_extension_l Z short stage.stage product hw hm heights O OJ OD hb top gen
  have sub : M.MemberSubset n m := by
    rcases (hw.isOrdinal (ZF.modelsKP Z)).wellOrder.linear.compare n hn m hm with eq | lt | gt
    · exact fun i hi => (eq i).mp hi
    · exact (hw.members_areOrdinals (ZF.modelsKP Z) m hm).transitive n lt
    · rcases (succ m).mp gt with h | h
      · exact (empty m h).elim
      · exact (pos (Z.1.eq_of_same_members m o h)).elim
  have ft := (stage.stage.conditions t).mp stage.member
  obtain_dep ⟨r,fr,cr,_,read⟩ := ft.splice_l Z fs₀ sub
  have rt : Ft_join_d n s₀ t r := ⟨fr.function.1,read⟩
  have hrC := (stage.stage.conditions r).mpr fr
  have hrP : M.mem r P := (product.conditions r).mpr ⟨m,hm,fr⟩
  have tailTop p (hp : M.mem p C) : Fr_tail_d n p r := by
    intro i s hi is
    exact ((stage.stage.order p t).mp (stage.top p hp)).2.2 i s ((fr_join_tail_l Z fs₀.domain rt i s hi).mpr is)
  obtain_dep ⟨d,dr⟩ := (I).total q₀ r
  have hd := (short.pair d).mpr ⟨q₀,hq₀,r,hrC,dr⟩
  have hdJ := (joint.pair d).mpr ⟨q₀,hq₀,r,hrP,dr⟩
  have dF : F d := by
    obtain_dep ⟨v,hv,hvF⟩ := k.inhabited
    obtain_dep ⟨q,hq,s,hs,vs⟩ := (short.pair v).mp hv
    obtain_dep ⟨w,hwF,wa,wv⟩ := gen.directed a v ha.2 hvF
    have hwJ := (gen.proper w hwF).1
    obtain_dep ⟨l,hl,u,hu,wu⟩ := (joint.pair w).mp hwJ
    have haJ := (gen.proper a ha.2).1
    have hvJ := (gen.proper v hvF).1
    obtain ⟨lq₀,us₀⟩ := (joint.pair_order_l Z hwJ haJ wu pair₀).mp wa
    obtain_dep ⟨_,us⟩ := (joint.pair_order_l Z hwJ hvJ wu vs).mp wv
    obtain_dep ⟨j,_,fu⟩ := (product.conditions u).mp hu
    have le₀ := ((product.order u s₀).mp us₀).2.2
    obtain_dep ⟨x,cx,fx⟩ := fu.restrict_l Z (le₀.domain_l I fu fs₀)
    have frt : Fr_tail_d n u r := by
      intro i y hi iy
      obtain_dep ⟨t,it,yt⟩ := tailTop s hs i y hi iy
      obtain_dep ⟨t',it',tt'⟩ := ((product.order u s).mp us).2.2 i t it
      exact ⟨t',it',fun a ay => tt' a (yt a ay)⟩
    have ur := (fr_order_l Z cx cr).mpr ⟨((fr_order_l Z cx cut₀).mp le₀).1,frt⟩
    exact gen.upward w d hwF hdJ ((joint.pair_order_l Z hwJ hdJ wu dr).mpr
      ⟨lq₀,(product.order u r).mpr ⟨hu,hrP,ur⟩⟩)
  have dk : M.mem d D ∧ F d := ⟨hd,dF⟩
  obtain_dep ⟨L',L'map,L'edges⟩ := fp_first_replace_l Z hw empty hn succ first.stage
    (Or.inr ⟨m,hm,stage.stage⟩) OS OD small short map ha.1 pair₀ dr hrC cr tailTop
  have restrict p v : Entry_d M p v L' ↔ M.mem p C ∧ Entry_d M p v L := by
    have subC (hp : M.mem p C) := (product.conditions p).mpr ⟨m,hm,(stage.stage.conditions p).mp hp⟩
    have pne (hp : M.mem p C) : p ≠ o := by
      intro e
      obtain_dep ⟨s,⟨a,pair,ha⟩⟩ := ((stage.stage.conditions p).mp hp).domain o |>.mp (sub o succ.predecessor_mem)
      exact empty a (e ▸ ha)
    constructor
    · intro h
      obtain_dep ⟨hp,hr⟩ := (L'edges p v).mp h
      refine ⟨hp,(Ledges p v).mpr ⟨subC hp,?_⟩⟩
      exact hr.elim (fun h => (pne hp h.1).elim) Or.inr
    · rintro ⟨hp,hv⟩
      refine (L'edges p v).mpr ⟨hp,?_⟩
      exact ((Ledges p v).mp hv).2.elim (fun h => (pne hp h.1).elim) Or.inr
  let H := fun p => M.mem p C ∧ G p
  let K := fun p => M.mem p D ∧ F p
  have same : Pull_generic_d M L' K = H := funext fun p => propext
    ⟨fun ⟨v,pv,_,vf⟩ => ⟨((restrict p v).mp pv).1,v,((restrict p v).mp pv).2,vf⟩,
     fun ⟨hp,v,pv,vf⟩ => let pv' := (restrict p v).mpr ⟨hp,pv⟩
       ⟨v,pv',(L'map.domain p v pv').2.2.1,vf⟩⟩
  have eg := L'map.toReg_map_d.dense_ground_values_l Z OS OD L'map.functional k dk L'map.dense
  rw [same] at eg
  obtain_dep ⟨e,ev,em,ei,eo,ec⟩ := eg
  obtain_dep ⟨h,l,li,_,lv,_⟩ := stage.stage.extension_l Z product hw hm heights g
  have commute x : i (e x) = f (l x) := by
    obtain_dep ⟨τ,nt,vτ⟩ := value_name_l x
    obtain ⟨σ,ns⟩ := nmap_exists_l M Z L τ
    have n' := (nmap_restriction_l Z restrict nt).mp ns
    exact qval_unique_l (iv _ _ (ev x τ σ vτ n')) (fval _ _ _ (lv x τ vτ) ns)
  refine_pack ⟨D,V,short,OD,h,k,e,em,ei,eo,ec,fun x y => ?_⟩
  have lhs : (∃ τ, Qval_d M C S C H τ x ∧ Qval_d M P R P G τ y) ↔ l x = y := by
    exact ⟨fun ⟨τ,vτ,vy⟩ => qval_unique_l (lv x τ vτ) vy,fun eq => by
      obtain_dep ⟨τ,_,vτ⟩ := value_name_l x
      exact ⟨τ,vτ,eq ▸ lv x τ vτ⟩⟩
  have rhs : (∃ σ, Qval_d M D V D K σ (e x) ∧ Qval_d M J U J F σ (f y)) ↔ i (e x) = f y := by
    exact ⟨fun ⟨σ,vσ,vy⟩ => qval_unique_l (iv _ σ vσ) vy,fun eq => by
      obtain_dep ⟨σ,_,vσ⟩ := value_name_l (e x)
      exact ⟨σ,vσ,eq ▸ iv _ σ vσ⟩⟩
  exact lhs.trans ((fi.eq_iff.symm.trans ((commute x).symm ▸ Iff.rfl)).trans rhs.symm)

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_FirstBlockCoherence

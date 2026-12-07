import YesMetaZFC.SetTheory.Stationary.CountableStageCollapse
import YesMetaZFC.Model.Forcing.Collapse.AbsorptionProduct
import YesMetaZFC.Model.Forcing.Collapse.ProductFixedTail

/-! # 将真实低塔扩张吸收到原前缀之上的坍缩 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (h : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l h
local notation "I" => kp_pair_l (ZF.modelsKP Z)

private theorem ct_pair_set_l (z : M.Models ZF) (zE : E.Models ZF)
    {Q R B T C S : M.Domain} (prod : Prod_d z Q R B T C S)
    (e : M.Domain → E.Domain) (_ei : Function.Injective e)
    (ef : ∀ a x, E.mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x)
    {H K : E.Domain} {G : M.Domain → Prop} (hit : ∀ x, E.mem x H ↔ ∃ p, G p ∧ e p = x)
    (hQ : ∀ p, G p → M.mem p Q) (kB : E.MemberSubset K (e B)) :
    ∃ J, ∀ x, E.mem x J ↔ ∃ c, (M.mem c C ∧ ∃ p q, KPair_d M c p q ∧ G p ∧ E.mem (e q) K) ∧ e c = x := by
  let I₀ := kp_pair_l (ZF.modelsKP z)
  obtain_dep ⟨J,cart⟩ := ZF.exists_cartesianProduct zE (kp_pair_l (ZF.modelsKP zE)) H K
  refine ⟨J,fun x => (cart x).trans ⟨?_,?_⟩⟩
  · rintro ⟨p,hp,q,hq,pair⟩
    obtain ⟨p,gp,rfl⟩ := (hit p).mp hp
    obtain ⟨q,qB,rfl⟩ := (ef B q).mp (kB q hq)
    obtain_dep ⟨c,pc⟩ := I₀.total p q
    exact ⟨c,⟨(prod.pair c).mpr ⟨p,hQ p gp,q,qB,pc⟩,p,q,pc,gp,hq⟩,
      kpair_unique_l E zE.1 (image_kpair_l e ef pc) pair⟩
  · rintro ⟨c,⟨_,p,q,pair,gp,hq⟩,rfl⟩
    exact ⟨e p,(hit _).mpr ⟨p,gp,rfl⟩,e q,hq,image_kpair_l e ef pair⟩

/-- 在稳定的同一背景中，商吸收后的旧坍缩滤子仍为实际集合。
    原扩张的全部元素沿成员满映射进入原前缀加此坍缩的扩张。 -/
theorem ct_absorb_prefix_l (zE : E.Models ZF)
    {ω κ Q R a B T C S μ : M.Domain}
    (hw : M.IsOmega ω) (card : M.IsUncountableCardinal I ω κ)
    (O : Cond_order_d M Q R Q) (OB : Cond_order_d M B T B) (OC : Cond_order_d M C S C)
    (top : ∀ q, M.mem q Q → Entry_d M q a R)
    (size : M.CardinalLessOrEqual I Q κ) (hμ : M.mem μ κ) (cSize : M.CardinalLessOrEqual I C μ)
    (space : Fseq_space_d I ω κ B)
    (ord : ∀ p q, Entry_d M p q T ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    {G : M.Domain → Prop} (g : Generic_d M Q R Q G) (ha : G a)
    (j : M.Domain → (extension_l M Z Q R Q G).Domain) (ji : Function.Injective j)
    (jf : ∀ b x, (extension_l M Z Q R Q G).mem x (j b) ↔ ∃ c, M.mem c b ∧ j c = x)
    (jc : ∀ x t, Check_d M a x t → Qval_d M Q R Q G t (j x))
    (e : M.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ b x, E.mem x (e b) ↔ ∃ c, M.mem c b ∧ e c = x)
    {H K : E.Domain} (hit : ∀ x, E.mem x H ↔ ∃ p, G p ∧ e p = x)
    (subK : E.MemberSubset K (e B))
    (gK : Generic_d (extension_l M Z Q R Q G) (j B) (j T) (j B)
      (Em_generic_d j (fun p => E.mem (e p) K)))
    {Y : (extension_l M Z Q R Q G).Domain}
    (subY : (extension_l M Z Q R Q G).MemberSubset Y (j C))
    (gY : Generic_d M C S C (fun q => (extension_l M Z Q R Q G).mem (j q) Y)) :
    ∃ H' : M.Domain → Prop, ∃ hs : Generic_d M C S C H',
      (∀ p, H' p ↔ (extension_l M Z Q R Q G).mem (j p) Y) ∧
      let V := extension_l M Z C S C H'
      let zV := preserves_zf_l OC Z hs
      ∃ u : M.Domain → V.Domain, Function.Injective u ∧
        (∀ a x, V.mem x (u a) ↔ ∃ b, M.mem b a ∧ u b = x) ∧
        (∀ a, Gval_d M C S C H' a (u a)) ∧
        V.IsOmega (u ω) ∧ V.IsUncountableCardinal (kp_pair_l (ZF.modelsKP zV)) (u ω) (u κ) ∧
        ∃ U K', E.MemberSubset K' (e B) ∧ Cond_order_d V (u B) U (u B) ∧
          (∀ p q, Entry_d V p q U ↔ V.mem p (u B) ∧ V.mem q (u B) ∧ V.MemberSubset q p) ∧
          let K₀ := Em_generic_d u (fun p => E.mem (e p) K')
          Generic_d V (u B) U (u B) K₀ ∧
          ∃ f : (extension_l M Z Q R Q G).Domain → (extension_l V zV (u B) U (u B) K₀).Domain,
            Function.Injective f ∧
            (∀ x y, (extension_l V zV (u B) U (u B) K₀).mem y (f x) ↔
              ∃ a, (extension_l M Z Q R Q G).mem a x ∧ f a = y) ∧
            ∀ a, Gval_d V (u B) U (u B) K₀ (u a) (f (j a)) := by
  let L := extension_l M Z Q R Q G
  let zL := preserves_zf_l O Z g
  let A := Em_generic_d j (fun p => E.mem (e p) K)
  let L' := extension_l L zL (j B) (j T) (j B) A
  let OB' := image_cond_order_l (ZF.modelsKP Z) zL.1 j ji jf OB
  obtain_dep ⟨P,R',pair,OP⟩ := product_order_l Z O OB
  let GP := Prod_generic_d Z P j A
  obtain_dep ⟨gP,isoP⟩ := pair.extension_l Z O OB OP top g ha j jc (fun _ _ _ _ => Iff.rfl) OB' gK
  let LP := extension_l M Z P R' P GP
  have nz (p C : M.Domain) (hp : M.mem p C) : p ≠ C := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) C (eq ▸ hp)
  have inf : M.IsInfiniteCardinal I ω κ := ⟨card.1,ZF.exists_inclusionInjection Z I (card.1.1.transitive.memberSubset card.2)⟩
  have bSize := ZF.fseq_bound_l I Z hw inf (ZF.exists_inclusionInjection Z I (fun (x : M.Domain) hx => hx)) space
  have pSize := ZF.infinite_product_l I Z hw inf size bSize pair.pair
  obtain_dep ⟨d,gd⟩ := gP.inhabited
  have dP := (gP.proper d gd).1
  have col := pair.right_collapses_l Z O OB OP (g.proper a ha).1 top (fseq_psurj_l Z hw space ord ⟨ω,card.2⟩) dP
  obtain_dep ⟨Γ,_,gF,isoF⟩ := kripke_generic_l h OP hw card pSize space OB ord gP gd col
  let GF := Pull_generic_d M Γ GP
  let LF := extension_l M Z B T B GF
  obtain_dep ⟨b,gb⟩ := gF.inhabited
  obtain_dep ⟨k,kc,kf,ki⟩ := check_map_l OB Z gF gb
  obtain_dep ⟨c,gc⟩ := gK.inhabited
  obtain_dep ⟨l,lc,lf,li⟩ := check_map_l OB' zL gK gc
  have gl x := (gval_check_map_l OB' zL gK gc l lc x (l x)).mpr rfl
  obtain_dep ⟨f,mem,fi,onto,base⟩ := isoF.trans_l isoP
  have square x : f (k x) = l (j x) :=
    ((base x (k x)).mp ((gval_check_map_l OB Z gF gb k kc x (k x)).mpr rfl)).unique_l OB' zL gK (gl (j x))
  obtain_dep ⟨y,eq⟩ := onto (l Y)
  have read p : LF.mem (k p) y ↔ L.mem (j p) Y := by
    have bridge := mem (k p) y
    rw [square,eq] at bridge
    exact bridge.trans (image_member_l l li lf)
  have yC : LF.MemberSubset y (k C) := by
    intro x hx
    apply (mem x (k C)).mpr
    rw [square]
    exact (image_subset_iff_l l li lf).mpr subY _ (eq ▸ (mem x y).mp hx)
  let H' := fun p => LF.mem (k p) y
  have hs : Generic_d M C S C H' := by
    have he : H' = (fun p => L.mem (j p) Y) := funext fun p => propext (read p)
    exact he.symm ▸ gY
  obtain_dep ⟨b',hb',u,ui,uf,uc,uw,uκ,F,U,g',fs,uo,OU,gen,k',ki',kf',fixed,
    D,_,K₁,gK₁,_,f',mem',fi',onto',base',_⟩ :=
    small_absorption_value_l h OB OC hw card hμ space ord cSize gF gb k ki kf kc y hs yC
  let V := extension_l M Z C S C H'
  let zV := preserves_zf_l OC Z hs
  have Fe : F = u B := by
    have old := image_fseq_l Z zV u ui uf hw uw space
    exact zV.1.eq_of_same_members F (u B) (fun x => (fs x).trans (old x).symm)
  subst F
  have g'B : LF.MemberSubset K₁ (k B) := by
    intro x hx
    obtain ⟨p,gp,rfl⟩ := (gK₁ x).mp hx
    have eq := fixed B
    rw [← eq]
    exact (image_member_l k' ki' kf').mpr (gen.proper p gp).1
  obtain_dep ⟨fP,fPm,fPi,fPo,fPg⟩ := isoF
  have fPg' x : Gval_d M P R' P GP x (fP (k x)) :=
    (fPg x (k x)).mp ((gval_check_map_l OB Z gF gb k kc x (k x)).mpr rfl)
  have pY : LP.MemberSubset (fP K₁) (fP (k B)) := by
    intro v hv
    obtain ⟨v,rfl⟩ := fPo v
    exact (fPm v (k B)).mp (g'B v ((fPm v K₁).mpr hv))
  obtain ⟨A₀,readA₀⟩ := ct_pair_set_l Z zE pair e ei ef hit (fun p hp => (g.proper p hp).1) subK
  have hitP x : E.mem x A₀ ↔ ∃ p, GP p ∧ e p = x := by
    apply (readA₀ x).trans
    apply exists_congr
    intro p
    apply and_congr_left
    intro _
    apply and_congr_right
    intro _
    exact exists_congr fun a => exists_congr fun b => and_congr_right fun _ =>
      and_congr_right fun _ => ⟨fun hb => ⟨b,hb,rfl⟩,fun ⟨t,ht,eq⟩ => ji eq ▸ ht⟩
  obtain_dep ⟨K',sub',read'⟩ := ct_subsets_lift_l Z zE OP gP (fP ∘ k) fPg' e ei ef hitP pY
  have good p : E.mem (e p) K' ↔ g' (u p) := by
    apply (read' p).trans ((fPm _ _).symm.trans ?_)
    rw [← fixed p]
    constructor
    · intro hx
      obtain_dep ⟨r,hr,eq⟩ := (gK₁ _).mp hx
      exact ki' eq ▸ hr
    · intro hp
      exact (gK₁ _).mpr ⟨u p,hp,rfl⟩
  have ee : Em_generic_d u (fun p => E.mem (e p) K') = g' := by
    funext x
    apply propext
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact (good p).mp hp
    · intro hx
      obtain ⟨p,_,rfl⟩ := (uf B x).mp (gen.proper x hx).1
      exact ⟨p,(good p).mpr hx,rfl⟩
  have kept : Miso_over_d (extension_l V zV (u B) U (u B) g') L'
      (fun a => Gval_d V (u B) U (u B) g' (u a))
      (fun a => Gval_d L (j B) (j T) (j B) A (j a)) := by
    have start : Miso_over_d (extension_l V zV (u B) U (u B) g') LF
        (fun a => Gval_d V (u B) U (u B) g' (u a)) (Gval_d M B T B GF) :=
      ⟨f',mem',fi',onto',fun a x => (base' (u a) x).trans
        (fixed a ▸ (gval_check_map_l OB Z gF gb k kc a (f' x)).symm)⟩
    exact start.trans_l ⟨f,mem,fi,onto,base⟩
  obtain_dep ⟨v,vm,vi,vs,over⟩ := kept.symm_l
  have vf x y : (extension_l V zV (u B) U (u B) g').mem y (v x) ↔ ∃ t, L'.mem t x ∧ v t = y := by
    constructor
    · intro hy
      obtain_dep ⟨t,ht⟩ := vs y
      exact ⟨t,(vm t x).mpr (ht.symm ▸ hy),ht⟩
    · rintro ⟨t,ht,rfl⟩
      exact (vm t x).mp ht
  refine_pack ⟨H',hs,read,u,ui,uf,fun a => (gval_check_map_l OC Z hs hb' u uc a (u a)).mpr rfl,
    uw,uκ,U,K',sub',OU,uo,?_⟩
  rw [ee]
  exact ⟨gen,v ∘ l,vi.comp li,fun x y => (vf (l x) y).trans (by
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨w,hw,rfl⟩ := (lf x t).mp ht
      exact ⟨w,hw,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨l w,(lf x _).mpr ⟨w,hw,rfl⟩,rfl⟩),fun a => (over a (l (j a))).mp (gl (j a))⟩

private set_predicate Ct_push_d / ct_push_m (H D F R q) in M :=
  ⟪∃ p ∈ H, ∃ x ∈ D, rd_entry0_sat_l(p, x, F) ∧ rd_entry0_sat_l(x, q, R)⟫

private theorem ct_push_set_l (z : M.Models ZF) (zE : E.Models ZF)
    (e : M.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {G : M.Domain → Prop} {H F : E.Domain} (hit : ∀ x, E.mem x H ↔ ∃ p, G p ∧ e p = x)
    (D R : M.Domain) :
    ∃ X, E.MemberSubset X (e D) ∧ ∀ q, E.mem (e q) X ↔ M.mem q D ∧
      ∃ p x, G p ∧ M.mem x D ∧ Entry_d E (e p) (e x) F ∧ Entry_d M x q R := by
  let φ : UnarySchema 4 := { code := closedₛ ct_push_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest }
  let ρ : Env E 4 := ⟨fun i => [H,e D,F,e R].get i,fun _ => H⟩
  have sat q : φ.denote ρ q ↔ ∃ p, E.mem p H ∧ ∃ x, E.mem x (e D) ∧ Entry_d E p x F ∧ Entry_d E x q (e R) := by
    simp only [φ,ct_push_m,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l zE.1,Definitional.Term.eval_weaken]
    rfl
  obtain_dep ⟨X,sep⟩ := ZF.separation_exists_d zE φ ρ (e D)
  have em {a b : M.Domain} : E.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  have ee := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP z)) zE.1
  refine ⟨X,fun x hx => ((sep x).mp hx).1,fun q => (sep _).trans (and_congr em ((sat _).trans ⟨?_,?_⟩))⟩
  · rintro ⟨p,hp,x,hx,px,xq⟩
    obtain ⟨a,ga,rfl⟩ := (hit p).mp hp
    obtain ⟨b,bD,rfl⟩ := (ef D x).mp hx
    exact_pack ⟨a,b,ga,bD,px,(ee _ _ _).mpr xq⟩
  · rintro ⟨a,b,ga,bD,ab,bq⟩
    exact_pack ⟨e a,(hit _).mpr ⟨a,ga,rfl⟩,e b,em.mpr bD,ab,(ee _ _ _).mp bq⟩

/-- 坍缩像沿尾块稠密图读回同一背景，再与给定原前缀拼接成实际长滤子。 -/
theorem ct_tail_absorb_l (zE : E.Models ZF)
    {ω κ A W n k l C R P T B : M.Domain}
    (hw : M.IsOmega ω) (hk : M.mem k ω) (hl : M.mem l ω) (succ : M.SuccessorOf l k)
    (letk : Entry_d M k κ A) (inh : ∃ x, M.mem x κ)
    (fa : M.IsSetFunctionFromTo I A ω W) (nl : M.MemberSubset n l) (kn : ¬ M.mem k n)
    (short : Fp_prefix_d Z ω A n C R) (long : Fp_prefix_d Z ω A l P T)
    (size : M.CardinalLessOrEqual I P κ)
    {G : M.Domain → Prop} (g : Generic_d M C R C G)
    (u : M.Domain → (extension_l M Z C R C G).Domain) (ui : Function.Injective u)
    (uf : ∀ a x, (extension_l M Z C R C G).mem x (u a) ↔ ∃ b, M.mem b a ∧ u b = x)
    (ug : ∀ a, Gval_d M C R C G a (u a))
    (uw : (extension_l M Z C R C G).IsOmega (u ω))
    (uκ : (extension_l M Z C R C G).IsUncountableCardinal
      (kp_pair_l (ZF.modelsKP (preserves_zf_l (short.order_l Z) Z g))) (u ω) (u κ))
    (space : Fseq_space_d I ω κ B)
    (e : M.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {H K : E.Domain} (hit : ∀ x, E.mem x H ↔ ∃ p, G p ∧ e p = x)
    (subK : E.MemberSubset K (e B))
    {U : (extension_l M Z C R C G).Domain}
    (OU : Cond_order_d (extension_l M Z C R C G) (u B) U (u B))
    (uo : ∀ p q, Entry_d (extension_l M Z C R C G) p q U ↔
      (extension_l M Z C R C G).mem p (u B) ∧ (extension_l M Z C R C G).mem q (u B) ∧
      (extension_l M Z C R C G).MemberSubset q p)
    (gK : Generic_d (extension_l M Z C R C G) (u B) U (u B) (Em_generic_d u (fun p => E.mem (e p) K))) :
    ∃ H', E.MemberSubset H' (e P) ∧
      (∀ q, M.mem q C → (G q ↔ ∃ p, E.mem (e p) H' ∧ Fp_le_d I p q)) ∧
      let G' := fun p => E.mem (e p) H'
      let V := extension_l M Z C R C G
      let zV := preserves_zf_l (short.order_l Z) Z g
      let V' := extension_l V zV (u B) U (u B) (Em_generic_d u (fun p => E.mem (e p) K))
      Generic_d M P T P G' ∧ Miso_over_d V' (extension_l M Z P T P G')
        (fun a => Gval_d V (u B) U (u B) (Em_generic_d u (fun p => E.mem (e p) K)) (u a))
        (Gval_d M P T P G') := by
  let V := extension_l M Z C R C G
  let CV := preserves_zfc_l (short.order_l Z) h g
  let zV := ZFC.models_zf_l CV
  let A₀ := Em_generic_d u (fun p => E.mem (e p) K)
  let J₀ := kp_pair_l (ZF.modelsKP zV)
  have nz (p C : M.Domain) (hp : M.mem p C) : p ≠ C := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) C (eq ▸ hp)
  obtain_dep ⟨b,d,D,R',J,S,F,bC,topC,tail,dD,topD,prod,OJ,map,graph⟩ := short.fixed_tail_l Z long hw hl fa nl
  have OD := tail.order_l Z
  let od := image_cond_order_l (ZF.modelsKP Z) zV.1 u ui uf OD
  have eD : V.mem (u d) (u D) := (image_member_l u ui uf).mpr dD
  have top a (ha : V.mem a (u D)) : Entry_d V a (u d) (u R') := by
    obtain ⟨p,pD,rfl⟩ := (uf D a).mp ha
    exact (image_entry_iff_l u ui uf (KP.exists_pair (ZF.modelsKP Z)) zV.1 _ _ _).mp (topD p pD)
  obtain_dep ⟨i,ii⟩ := size
  obtain_dep ⟨j,jj⟩ := ZF.exists_inclusionInjection Z I (fun x hx => ((tail.conditions x).mp hx).1)
  obtain_dep ⟨f,ff⟩ := ZF.exists_compositionInjection Z I jj ii
  have card : V.CardinalLessOrEqual J₀ (u D) (u κ) := ⟨u f,image_injection_l u ui uf ff⟩
  have cert := (tail.last_certificate_l Z long hw hk hl succ fa.1 letk inh kn nl ((short.conditions b).mp bC)).image_l Z zV u ui uf
  have dp := fun eq => nz d D dD (ui eq)
  obtain_dep ⟨a,T₀,w,f,ha,ad,hT,hw₀,name⟩ := (cert.collapse_l zV od eD dp).name_l CV od eD dp
  obtain_dep ⟨D',B',V₀,Γ,cone,_,bs,bo,_,kmap⟩ := kripke_map_l CV od uw uκ card name ha ad hT hw₀
  have eq : D' = u D := zV.1.eq_of_same_members _ _ (fun x => (cone x).trans
    ⟨And.left,fun hx => by
      obtain ⟨p,pD,rfl⟩ := (uf D x).mp hx
      exact ⟨hx,fun eq => nz p D pD (ui eq),top _ hx⟩⟩)
  subst D'
  have eq : B' = u B := zV.1.eq_of_same_members _ _ (fun x => (bs x).trans ((image_fseq_l Z zV u ui uf hw uw space) x).symm)
  subst B'
  have push : Dmap_d (u B) U (u B) (u D) (u R') (u D) Γ :=
    ⟨kmap.total,kmap.domain,kmap.functional,fun p q x y px qy pq => kmap.mono p q x y px qy ((bo p q).mpr ((uo p q).mp pq)),
      fun p q x y px qy compat => by
        obtain_dep ⟨r,rp,rq⟩ := kmap.compat p q x y px qy compat
        exact ⟨r,⟨rp.1,rp.2.1,(uo r p).mpr ((bo r p).mp rp.2.2)⟩,(uo r q).mpr ((bo r q).mp rq)⟩,
      kmap.dense⟩
  obtain ⟨C₀,cart⟩ := ZF.exists_cartesianProduct Z I B D
  have cart' := image_product_l (hEN := zV.1) (hPN := KP.exists_pair (ZF.modelsKP zV)) u ui uf cart
  obtain ⟨Γ₀,gΓ⟩ := KP.intersection_exists_d (ZF.modelsKP zV) Γ (u C₀)
  have edges x y : Entry_d V x y Γ₀ ↔ Entry_d V x y Γ := by
    constructor
    · rintro ⟨p,xy,hp⟩
      exact ⟨p,xy,((gΓ p).mp hp).1⟩
    · rintro ⟨p,xy,hp⟩
      have typed := push.domain x y ⟨p,xy,hp⟩
      exact ⟨p,xy,(gΓ p).mpr ⟨hp,(cart' p).mpr ⟨x,typed.1.1,y,typed.2.1,xy⟩⟩⟩
  obtain_dep ⟨Γ',_,readΓ⟩ := ct_subsets_lift_l Z zE (short.order_l Z) g u ug e ei ef hit
    (x := Γ₀) (fun p hp => ((gΓ p).mp hp).2)
  have graph' p q : Entry_d E (e p) (e q) Γ' ↔ Entry_d V (u p) (u q) Γ := by
    obtain_dep ⟨s,ps⟩ := (I).total p q
    have equiv : Entry_d V (u p) (u q) Γ₀ ↔ V.mem (u s) Γ₀ := by
      refine ⟨fun ⟨v,pair,hv⟩ => ?_,fun hx => ⟨u s,image_kpair_l u uf ps,hx⟩⟩
      exact kpair_unique_l V zV.1 pair (image_kpair_l u uf ps) ▸ hv
    exact (show Entry_d E (e p) (e q) Γ' ↔ E.mem (e s) Γ' from
      ⟨fun ⟨v,pair,hv⟩ => kpair_unique_l E zE.1 pair (image_kpair_l e ef ps) ▸ hv,
        fun hx => ⟨e s,image_kpair_l e ef ps,hx⟩⟩).trans ((readΓ s).trans (equiv.symm.trans (edges _ _)))
  have hitK y : E.mem y K ↔ ∃ p, E.mem (e p) K ∧ e p = y := by
    constructor
    · intro hy
      obtain ⟨p,_,rfl⟩ := (ef B y).mp (subK y hy)
      exact ⟨p,hy,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact hp
  obtain_dep ⟨K',sub',push'⟩ := ct_push_set_l Z zE e ei ef (F := Γ') hitK D R'
  have ue := image_entry_iff_l u ui uf (KP.exists_pair (ZF.modelsKP Z)) zV.1
  have same : Push_generic_d (u D) (u R') Γ A₀ = Em_generic_d u (fun p => E.mem (e p) K') := by
    funext x
    apply propext
    constructor
    · rintro ⟨xD,v,y,⟨p,hp,rfl⟩,py,yx⟩
      obtain ⟨a,ha,rfl⟩ := (uf D x).mp xD
      obtain ⟨b,hb,rfl⟩ := (uf D y).mp (push.domain _ _ py).2.1
      exact ⟨a,(push' a).mpr ⟨ha,p,b,hp,hb,(graph' p b).mpr py,(ue b a R').mpr yx⟩,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      obtain_dep ⟨aD,p,b,hp,bD,pb,ba⟩ := (push' a).mp ha
      exact_pack ⟨(image_member_l u ui uf).mpr aD,u p,u b,⟨p,hp,rfl⟩,(graph' p b).mp pb,(ue b a R').mp ba⟩
  obtain_dep ⟨tailG,isoTail⟩ := push.push_extension_l zV OU od eD top gK
  rw [same] at tailG isoTail
  obtain_dep ⟨a,ga⟩ := g.inhabited
  have gb := g.upward a b ga bC (topC a (g.proper a ga).1)
  obtain_dep ⟨u',uc,_,_⟩ := check_map_l (short.order_l Z) Z g gb
  have eq : u' = u := funext fun a => (gval_check_map_l (short.order_l Z) Z g gb u' uc a (u a)).mp (ug a)
  subst u'
  let K₀ := Em_generic_d u (fun p => E.mem (e p) K')
  let G₀ := Prod_generic_d Z J u K₀
  obtain ⟨g₀,iso₀⟩ := prod.extension_l Z (short.order_l Z) OD OJ topC g gb u uc (fun _ _ _ _ => Iff.rfl) od tailG
  obtain ⟨H₀,read₀⟩ := ct_pair_set_l Z zE prod e ei ef hit (fun p hp => (g.proper p hp).1) sub'
  have hit₀ x : E.mem x H₀ ↔ ∃ p, G₀ p ∧ e p = x := by
    apply (read₀ x).trans
    apply exists_congr
    intro p
    apply and_congr_left
    intro _
    apply and_congr_right
    intro _
    exact exists_congr fun a => exists_congr fun b => and_congr_right fun _ =>
      and_congr_right fun _ => ⟨fun hb => ⟨b,hb,rfl⟩,fun ⟨t,ht,eq⟩ => ui eq ▸ ht⟩
  obtain_dep ⟨H',subH,readH⟩ := ct_push_set_l Z zE e ei ef (F := e F) hit₀ P T
  have ee := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) zE.1
  have eq : Push_generic_d P T F G₀ = (fun p => E.mem (e p) H') := by
    funext p
    apply propext
    apply Iff.trans _ (readH p).symm
    refine and_congr_right fun _ => exists_congr fun q => exists_congr fun a => and_congr_right fun _ => ⟨?_,?_⟩
    · rintro ⟨qa,ap⟩
      exact ⟨(map.domain _ _ qa).2.1,(ee _ _ _).mp qa,ap⟩
    · rintro ⟨_,qa,ap⟩
      exact ⟨(ee _ _ _).mpr qa,ap⟩
  obtain_dep ⟨p,pP,topP⟩ := long.top_l Z hw hl fa
  obtain_dep ⟨gP,isoP⟩ := map.push_extension_l Z OJ (long.order_l Z) pP topP g₀
  have bound {p q : M.Domain} (le : Fp_le_d I p q) (qC : M.mem q C)
      {p₀ t} (pJoin : Ft_join_d n p₀ t p) : Fp_le_d I p₀ q := by
    intro i x ix
    have in₀ := (((short.conditions q).mp qC).domain i).mpr ⟨x,ix⟩
    obtain_dep ⟨y,iy,xy⟩ := le i x ix
    exact ⟨y,((pJoin.2 i y).mp iy).elim id (fun h => (h.1 in₀).elim),xy⟩
  refine ⟨H',subH,?_,eq ▸ gP,eq ▸ ((isoTail.comp_l u).trans_l (iso₀.symm_l.trans_l isoP))⟩
  intro q qC
  constructor
  · intro gq
    obtain_dep ⟨y,hy⟩ := tailG.inhabited
    have yD := (tailG.proper y hy).1
    obtain_dep ⟨r,hr,yr⟩ := hy
    have rD := (image_member_l u ui uf).mp (yr.symm ▸ yD)
    obtain_dep ⟨v,pair⟩ := (I).total q r
    have vJ := (prod.pair v).mpr ⟨q,qC,r,rD,pair⟩
    have h : G₀ v := ⟨vJ,q,r,pair,gq,⟨r,hr,rfl⟩⟩
    obtain_dep ⟨p,vp⟩ := map.total v vJ (nz v J vJ)
    obtain_dep ⟨_,q',r',pair',jp⟩ := (graph _ _).mp vp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair' pair
    have pP := (map.domain _ _ vp).2.1
    exact ⟨p,Eq.mp (congrFun eq p) (show Push_generic_d P T F G₀ p from ⟨pP,v,p,h,vp,(long.order_l Z).refl p pP⟩),
      fun i x ix => ⟨x,(jp.2 i x).mpr (Or.inl ix),fun _ h => h⟩⟩
  · rintro ⟨p,hp,pq⟩
    obtain_dep ⟨_,v,r,⟨_,q₀,t₀,pair,hq₀,_⟩,vr,rp⟩ := (Eq.mpr (congrFun eq p) hp)
    obtain_dep ⟨_,q₁,t₁,pair',jr⟩ := (graph _ _).mp vr
    obtain ⟨e₀,e₁⟩ := kpair_injective_l M pair' pair
    subst q₁ t₁
    have qq := bound ((((long.order r p).mp rp).2.2).trans_l I pq) qC jr
    exact g.upward q₀ q hq₀ qC ((short.order q₀ q).mpr ⟨(g.proper q₀ hq₀).1,qC,qq⟩)

end YesMetaZFC.SetTheory.Stationary



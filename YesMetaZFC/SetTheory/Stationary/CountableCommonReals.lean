import YesMetaZFC.SetTheory.Stationary.CountableRealCapture

/-! # 有限前缀实数沿实际低塔滤子副本解释 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
open Descriptive
universe u v w
variable {M : Structure.{u}} {E : Structure.{v}} {F : Structure.{w}}

private theorem cc_compose_tables_l (z : M.Models ZF) {B Q D C T L : M.Domain}
    (prod : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP z)) D B Q) :
    ∃ A, ∀ b q, Rd_entry_d b q A ↔ M.mem b B ∧ M.mem q Q ∧
      ∃ p, M.mem p C ∧ Rd_entry_d b p T ∧ Rd_entry_d p q L := by
  let σ : Env M 3 := ⟨fun i => [C,T,L].get i,fun _ => C⟩
  let φ : BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2) (.conj
      (rd_entry0_m (.bound 2) .newest (.bound 4)) (rd_entry0_m .newest (.bound 1) (.bound 5))) }
  have sat b q : φ.denote σ b q ↔ ∃ p, M.mem p C ∧ Rd_entry_d b p T ∧ Rd_entry_d p q L := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l z.1]
    rfl
  obtain_dep ⟨A,sep⟩ := ZF.separation_exists_d z
    (UnarySchema.relationMember kpair_convention_l φ) σ D
  let I := kp_pair_l (ZF.modelsKP z)
  have read d := Formula.satisfies_relationMember_iff I φ σ d
  refine ⟨A,fun b q => ⟨?_,?_⟩⟩
  · rintro ⟨d,pair,hd⟩
    obtain_dep ⟨b',hb,q',hq,code⟩ := (prod d).mp ((sep d).mp hd).1
    obtain_dep ⟨r,s,pair',hφ⟩ := (read d).mp ((sep d).mp hd).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M code pair
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair' pair
    exact ⟨hb,hq,(sat _ _).mp hφ⟩
  · rintro ⟨hb,hq,hφ⟩
    obtain_dep ⟨d,pair⟩ := I.total b q
    exact ⟨d,pair,(sep d).mpr ⟨(prod d).mpr ⟨b,hb,q,hq,pair⟩,
      (read d).mpr ⟨b,q,pair,(sat b q).mpr hφ⟩⟩⟩

variable (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}

/-- 有限前缀滤子属于某个低塔扩张时，原前缀的实数由实际低塔名字逐条边重现。 -/
private theorem cc_prefix_value_l (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
    (z : E.Models ZF) (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {B C S D b n : M.Domain} {H : E.Domain}
    (stage : Fp_stage_d Z ω η n C S b) (pow : M.IsPowerSetOf D C)
    (generic : Gset_d (e C) (e S) (e C) (e D) H)
    (low : ∃ s : Cr_stage_m Z ω η, Ct_subset_at_d Z e G s B H)
    (l : M.Domain → (extension_l M Z C S C (fun p => E.mem (e p) H)).Domain)
    (ground : ∀ a, Gval_d M C S C (fun p => E.mem (e p) H) a (l a))
    {y : (extension_l M Z C S C (fun p => E.mem (e p) H)).Domain}
    (fy : Fn0_d (l ω) (l ω) y) :
    ∃ s : Cr_stage_m Z ω η, ∃ j : M.Domain →
        (extension_l M Z s.conditions s.relation s.conditions (fun p => M.mem p s.conditions ∧ G p)).Domain,
      ∃ v, (∀ a, Gval_d M s.conditions s.relation s.conditions (fun p => M.mem p s.conditions ∧ G p) a (j a)) ∧
        Fn0_d (j ω) (j ω) v ∧ ∀ a b, Rd_entry_d (j a) (j b) v ↔ Rd_entry_d (l a) (l b) y := by
  let g := generic.ground_l Z z.1 e inj full pow
  let O := stage.stage.order_l Z
  obtain_dep ⟨s,_,j₁,H₁,j₁g,hB,trace⟩ := low
  let t := h.low_generic_l hZFC s
  let T := ct_order_l Z s.carrier s.order
  obtain ⟨B₀,base⟩ := ZF.exists_cartesianProduct Z (I) ω ω
  obtain_dep ⟨A,pa⟩ := ZF.exists_cartesianProduct Z (I) B s.conditions
  obtain_dep ⟨A₁,hA₁,flt⟩ := (ct_subset_tables_l Z pa (fun _ hp => hp) T t j₁ j₁g).1 H₁ hB
  have filter p : E.mem (e p) H ↔ M.mem p B ∧ ∃ q, (M.mem q s.conditions ∧ G q) ∧ Rd_entry_d p q A₁ :=
    (trace p).trans (flt p)
  obtain_dep ⟨p,hp⟩ := g.inhabited
  obtain_dep ⟨l₀,lc,lf,li⟩ := check_map_l O Z g hp
  have same : l₀ = l := funext fun v => (gval_check_map_l O Z g hp l₀ lc v (l v)).mp (ground v)
  subst l₀
  have z₀ := preserves_zf_l O Z g
  have pairs₀ := image_product_l (hEN := z₀.1) (hPN := KP.exists_pair (ZF.modelsKP z₀)) l li lf base
  have subY : (extension_l M Z C S C (fun p => E.mem (e p) H)).MemberSubset y (l B₀) := fun v hv => by
    obtain_dep ⟨i,hi,j,hj,pair⟩ := fy.1 v hv
    exact (pairs₀ v).mpr ⟨i,hi,j,hj,pair⟩
  obtain ⟨A₀,p₀⟩ := ZF.exists_cartesianProduct Z (I) B₀ C
  obtain_dep ⟨F₀,_,read₀⟩ := (ct_subset_tables_l Z p₀ (fun _ hp => hp) O g l ground).1 y subY
  obtain ⟨A₂,p₂⟩ := ZF.exists_cartesianProduct Z (I) B₀ s.conditions
  obtain ⟨F₁,composed⟩ := cc_compose_tables_l Z (C := C) (T := F₀) (L := A₁) p₂
  obtain_dep ⟨q,hq⟩ := t.inhabited
  obtain_dep ⟨j,jc,jf,ji⟩ := check_map_l T Z t hq
  have jg d := (gval_check_map_l T Z t hq j jc d (j d)).mpr rfl
  obtain_dep ⟨v,hv,read₁⟩ := (ct_subset_tables_l Z p₂ (fun _ h => h) T t j jg).2 F₁
  have zv := preserves_zf_l T Z t
  have pairs₁ := image_product_l (hEN := zv.1) (hPN := KP.exists_pair (ZF.modelsKP zv)) j ji jf base
  let V := extension_l M Z s.conditions s.relation s.conditions (fun p => M.mem p s.conditions ∧ G p)
  let V₀ := extension_l M Z C S C (fun p => E.mem (e p) H)
  have read d : V.mem (j d) v ↔ V₀.mem (l d) y := by
    apply (read₁ d).trans
    apply Iff.trans _ (read₀ d).symm
    constructor
    · rintro ⟨hd,q,hq,dq⟩
      obtain_dep ⟨_,_,p,_,dp,pq⟩ := (composed d q).mp dq
      obtain_dep ⟨b,pair,hb⟩ := pq
      obtain_dep ⟨p',hp,q',_,code⟩ := (pa b).mp (hA₁ b hb)
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair code
      exact ⟨hd,p,(filter p).mpr ⟨hp,q,hq,b,pair,hb⟩,dp⟩
    · rintro ⟨hd,p,hp,dp⟩
      obtain_dep ⟨_,q,hq,pq⟩ := (filter p).mp hp
      exact ⟨hd,q,hq,(composed d q).mpr ⟨hd,hq.1,p,(g.proper p hp).1,dp,pq⟩⟩
  have edge a b : Rd_entry_d (j a) (j b) v ↔ Rd_entry_d (l a) (l b) y := by
    obtain_dep ⟨d,pair⟩ := (I).total a b
    have jp := image_kpair_l j jf pair
    have lp := image_kpair_l l lf pair
    constructor
    · rintro ⟨c,cp,hc⟩
      have dh := kpair_unique_l V zv.1 cp jp ▸ hc
      exact ⟨l d,lp,(read d).mp dh⟩
    · rintro ⟨c,cp,hc⟩
      have dh := kpair_unique_l V₀ z₀.1 cp lp ▸ hc
      exact ⟨j d,jp,(read d).mpr dh⟩
  have fm : Fn0_d (j ω) (j ω) v := by
    refine ⟨fun t ht => (pairs₁ t).mp (hv t ht),?_,?_⟩
    · intro a ha
      obtain ⟨a₀,ha₀,rfl⟩ := (jf ω a).mp ha
      obtain_dep ⟨b,hb,ab⟩ := fy.2.1 (l a₀) ((image_member_l l li lf).mpr ha₀)
      obtain ⟨b₀,hb₀,rfl⟩ := (lf ω b).mp hb
      exact ⟨j b₀,(image_member_l j ji jf).mpr hb₀,(edge a₀ b₀).mpr ab⟩
    · intro a ha b hb c hc ab ac
      obtain ⟨a₀,ha₀,rfl⟩ := (jf ω a).mp ha
      obtain ⟨b₀,hb₀,rfl⟩ := (jf ω b).mp hb
      obtain ⟨c₀,hc₀,rfl⟩ := (jf ω c).mp hc
      have mem {p : M.Domain} : M.mem p ω → V₀.mem (l p) (l ω) := (image_member_l l li lf).mpr
      exact congrArg j (li (fy.2.2 _ (mem ha₀) _ (mem hb₀) _ (mem hc₀) ((edge a₀ b₀).mp ab) ((edge a₀ c₀).mp ac)))
  exact_pack ⟨s,j,v,jg,fm,edge⟩

/-- 有限前缀滤子属于某个低塔扩张时，原前缀的实数由实际低塔名字逐条边重现。 -/
theorem cc_prefix_real_l (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
    (z : E.Models ZF) (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {B C S D b n τ : M.Domain} {H : E.Domain}
    (stage : Fp_stage_d Z ω η n C S b) (pow : M.IsPowerSetOf D C)
    (generic : Gset_d (e C) (e S) (e C) (e D) H)
    (low : ∃ s : Cr_stage_m Z ω η, Ct_subset_at_d Z e G s B H)
    (k : M.Domain → F.Domain) {x : F.Domain}
    (real : Fn_value_d Z k C S C ω τ (fun p => E.mem (e p) H) x) :
    ∃ s : Cr_stage_m Z ω η, ∃ σ,
      Fn_value_d Z k s.conditions s.relation s.conditions ω σ (fun p => M.mem p s.conditions ∧ G p) x := by
  obtain_dep ⟨l,y,_,ground,fy,yr⟩ := real
  obtain_dep ⟨s,j,v,jg,fm,edge⟩ := cc_prefix_value_l hZFC h z e inj full stage pow generic low l ground fy
  obtain_dep ⟨σ,_,value⟩ := value_name_l v
  exact_pack ⟨s,σ,j,v,value,jg,fm,fun a b => (yr a b).trans
    (exists_congr fun i => exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => (edge i j).symm)⟩

/-- 已接受前缀的实数逐字属于外层中的 A。它的同一函数图先在实际低塔求值，
    再由 SH15 的原坍塌实数取值送到外层。 -/
theorem cr_common_prefix_mem_l (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
    (z : E.Models ZF) (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (lim : M.IsLimitOrdinal m)
    (inc : ∀ i j δ ε, M.SuccessorOf j i → Rd_entry_d i δ η → Rd_entry_d j ε η → M.mem δ ε)
    {A₀ q C₀ S₀ j₀ D f A : E.Domain} (quot : Fe_quotient_d Z (G := G) e W A₀ q C₀ S₀)
    {b μ : (cr_structure_l hZFC h).Domain} (ib : Cr_image_d hZFC h W b)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (cr_models_zfc_l hZFC h)))) μ b)
    (nb : Nonempty {p // (cr_structure_l hZFC h).mem p b}) (model : (rt_model_l b nb).Models ZFC)
    (td : E.TransitiveSet D) (rel : Cr_rank_iso_d hZFC h e q j₀ f D b)
    (nd : Nonempty {x // E.mem x D}) (modelD : (rt_model_l D nd).Models ZFC)
    (readA : ∀ x, E.mem x A ↔ E.mem x D ∧ Fn0_d (e ω) (e ω) x)
    {B T : M.Domain} {S V p : E.Domain} (poset : Cc_poset_d hZFC e G ω η B T S V)
    (hp : E.mem p S) {n C R₀ o τ : M.Domain} {H : E.Domain} (pair : KPair_d E p (e n) H)
    (stage : Fp_stage_d Z ω η n C R₀ o)
    (zF : F.Models KP) (j : E.Domain → F.Domain)
    (jf : ∀ a y, F.mem y (j a) ↔ ∃ x, E.mem x a ∧ j x = y)
    {x : F.Domain} (real : Fn_value_d Z (j ∘ e) C R₀ C ω τ (fun p => E.mem (e p) H) x)
    (xrel : F.IsSetRelation (kp_pair_l zF) x) : F.mem x (j A) := by
  obtain_dep ⟨n',C',R',o',P',H',_,stage',pow,pair',g,low⟩ := (poset.conditions p).mp hp
  obtain ⟨eq,rfl⟩ := kpair_injective_l E pair pair'
  obtain rfl := inj eq
  obtain ⟨rfl,rfl,rfl⟩ := stage.unique_l Z stage'
  obtain_dep ⟨s,σ,l,y,_,ground,fn,read⟩ := cc_prefix_real_l hZFC h z e inj full stage pow g low (j ∘ e) real
  obtain_dep ⟨v,hv,fv,vr⟩ := cr_rank_stage_real_l hZFC h z e inj full lim inc quot ib rank nb model td rel nd modelD
    s l ground fn
  have tr := vr.background_image_l j jf (fun p hp => by
    obtain_dep ⟨a,_,b,_,pair⟩ := fv.1 p hp
    exact ⟨a,b,pair⟩)
  have vrel : F.IsSetRelation (kp_pair_l zF) (j v) := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := (jf v p).mp hp
    obtain_dep ⟨a,_,b,_,pair⟩ := fv.1 q hq
    exact ⟨j a,j b,image_kpair_l j jf pair⟩
  have eq := read.unique_l zF tr xrel vrel
  exact (jf A x).mpr ⟨v,(readA v).mpr ⟨hv,fv⟩,eq.symm⟩

/-- 在同一个共同泛型并 H 上，实际对称实数集与低塔实数并逐图相等。 -/
theorem cr_common_real_union_l (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
    (z : E.Models ZF) (e : M.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {Ht : E.Domain} (hits : ∀ x, E.mem x Ht ↔ ∃ p, G p ∧ e p = x)
    (lim : M.IsLimitOrdinal m)
    (inc : ∀ i j δ ε, M.SuccessorOf j i → Rd_entry_d i δ η → Rd_entry_d j ε η → M.mem δ ε)
    {A₀ q C₀ S₀ j₀ D f A : E.Domain} (quot : Fe_quotient_d Z (G := G) e W A₀ q C₀ S₀)
    {b μ : (cr_structure_l hZFC h).Domain} (ib : Cr_image_d hZFC h W b)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (cr_models_zfc_l hZFC h)))) μ b)
    (nb : Nonempty {p // (cr_structure_l hZFC h).mem p b}) (model : (rt_model_l b nb).Models ZFC)
    (td : E.TransitiveSet D) (rel : Cr_rank_iso_d hZFC h e q j₀ f D b)
    (nd : Nonempty {x // E.mem x D}) (modelD : (rt_model_l D nd).Models ZFC)
    (readA : ∀ x, E.mem x A ↔ E.mem x D ∧ Fn0_d (e ω) (e ω) x)
    {B T σ : M.Domain} (product : Fp_product_d Z ω η B T) (name : Rp_name_d Z ω η B σ)
    {S V : E.Domain} (poset : Cc_poset_d hZFC e G ω η B T S V)
    {g : E.Domain → Prop} (gen : Generic_d E S V S g) :
    let F := extension_l E z S V S g
    ∃ j : E.Domain → F.Domain, Function.Injective j ∧
      (∀ a x, F.mem x (j a) ↔ ∃ y, E.mem y a ∧ j y = x) ∧
      (∀ a, Gval_d E S V S g a (j a)) ∧
      ∃ H, F.MemberSubset H (j (e B)) ∧
        let G₀ : M.Domain → Prop := fun p => F.mem (j (e p)) H
        let N := extension_l M Z B T B G₀
        Generic_d M B T B G₀ ∧
        (∀ a : M.Domain, F.mem (j (e a)) H ↔ ∃ (p h : E.Domain) (n r : M.Domain),
          g p ∧ KPair_d E p (e n) h ∧ E.mem (e r) h ∧ Entry_d M r a T) ∧
        ∃ A_H, Qval_d M B T B G₀ σ A_H ∧ ∃ k : M.Domain → N.Domain,
          Function.Injective k ∧ (∀ a y, N.mem y (k a) ↔ ∃ t, M.mem t a ∧ k t = y) ∧
          (∀ a, Gval_d M B T B G₀ a (k a)) ∧
          (∀ x, F.mem x (j A) ↔ Fn0_d (j (e ω)) (j (e ω)) x ∧
            ∃ y, N.mem y A_H ∧ Fn_read_d (j ∘ e) k y x) ∧
          ∀ y, N.mem y A_H → Fn0_d (k ω) (k ω) y ∧ ∃ x, F.mem x (j A) ∧ Fn_read_d (j ∘ e) k y x := by
  let F := extension_l E z S V S g
  obtain_dep ⟨j,ji,jf,gnd,H,sub,full,union,restrict,accept⟩ := cc_union_generic_l hZFC h z ei ef hits inc product poset gen
  let G₀ : M.Domain → Prop := fun p => F.mem (j (e p)) H
  let N := extension_l M Z B T B G₀
  have zF := preserves_zf_l poset.order z gen
  have zN := preserves_zf_l (product.order_l Z) Z full
  obtain ⟨p₀,hp₀⟩ := full.inhabited
  obtain_dep ⟨k₀,kc,kf,ki⟩ := check_map_l (product.order_l Z) Z full hp₀
  have ground a := (gval_check_map_l (product.order_l Z) Z full hp₀ k₀ kc a (k₀ a)).mpr rfl
  obtain_dep ⟨A_H,vH,real⟩ := name.value_l Z h.omega h.heights product full
  have above : M.mem ω m := by
    obtain_dep ⟨o,_,ho⟩ := h.omega.1.1
    obtain_dep ⟨δ,_,d⟩ := h.heights.2.2 o ho
    obtain_dep ⟨w,_,hw,wd,_,_,_,_⟩ := h.woodin o δ d
    have eq := Z.1.eq_of_same_members w ω (fun x => ⟨hw.2 ω h.omega.1 x,h.omega.2 w hw.1 x⟩)
    exact lim.1.transitive ρ h.below ω ((v_ordinal_l I h.boundRank).transitive δ (h.bound o δ d) ω (eq ▸ wd))
  have front {q J : E.Domain} {n C R₀ b : M.Domain} (gq : g q) (pair : KPair_d E q (e n) J)
      (stage : Fp_stage_d Z ω η n C R₀ b) :
      (fun p => M.mem p C ∧ G₀ p) = (fun p => E.mem (e p) J) := by
    obtain_dep ⟨n',C',R',b',_,J',_,stage',_,pair',gJ,_⟩ := (poset.conditions q).mp (gen.proper q gq).1
    obtain ⟨he,rfl⟩ := kpair_injective_l E pair' pair
    have en : n' = n := ei he
    subst n'
    obtain ⟨rfl,rfl,rfl⟩ := stage'.unique_l Z stage
    have em {a b : E.Domain} : F.mem (j a) (j b) ↔ E.mem a b := image_member_l j ji jf
    funext p
    apply propext
    constructor
    · rintro ⟨hc,hp⟩
      exact em.mp ((restrict _ _ _ _ _ _ gq pair stage _ (em.mpr ((image_member_l e ei ef).mpr hc))).mp hp)
    · intro hp
      have ty := (gJ.proper (e p) hp).1
      exact ⟨(image_member_l e ei ef).mp ty,(restrict _ _ _ _ _ _ gq pair stage _ (em.mpr ty)).mpr (em.mpr hp)⟩
  have upper y (hy : N.mem y A_H) : Fn0_d (k₀ ω) (k₀ ω) y ∧
      ∃ x, F.mem x (j A) ∧ Fn_read_d (j ∘ e) k₀ y x := by
    obtain_dep ⟨n,C,R',b',hn,stage,k,base,τ,y₀,τ₀,τy,fy⟩ := (real y).mp hy
    obtain_dep ⟨p,H₀,C',R₀,b₀,gp,pair,stage'⟩ := accept n hn
    obtain_dep ⟨ec,er,eb⟩ := stage'.unique_l Z stage
    subst C' R₀ b₀
    obtain_dep ⟨n₀,C',R₀,b₀,D₀,H₁,_,stage',pow,pair',gen₀,low⟩ := (poset.conditions p).mp (gen.proper p gp).1
    obtain_dep ⟨en,eh⟩ := kpair_injective_l E pair' pair
    have en' := ei en
    subst n₀ H₁
    obtain_dep ⟨ec,er,eb⟩ := stage'.unique_l Z stage
    subst C' R₀ b₀
    have same := front gp pair stage
    have readPrefix := cc_prefix_value_l hZFC h z e ei ef stage pow gen₀ low
    rw [← same] at readPrefix
    obtain_dep ⟨s,l,r,base',fr,edge⟩ := readPrefix k base fy
    obtain_dep ⟨v,vD,vfn,get⟩ := cr_rank_stage_real_l hZFC h z e ei ef lim inc quot ib rank nb model td rel
      nd modelD s l base' fr
    obtain_dep ⟨g₀,u,ui,uf,keep,gval⟩ := stage.stage.extension_l Z product h.omega hn h.heights full
    have Z₀ := preserves_zf_l (stage.stage.order_l Z) Z g₀
    have yu : u y₀ = y := qval_unique_l (keep y₀ τ τ₀) τy
    have read : Fn_read_d e k y₀ v := fun x y => (get x y).trans
      (exists_congr fun a => exists_congr fun b => and_congr_right fun _ => and_congr_right fun _ => edge a b)
    have moved := (read.image_l (KP.exists_pair (ZF.modelsKP Z₀)) zN.1 u ui uf).background_image_l j jf
      (fun t ht => by obtain_dep ⟨a,_,b,_,p⟩ := vfn.1 t ht; exact ⟨a,b,p⟩)
    have eq : u ∘ k = k₀ := funext fun a => (gval a (k a) (base a)).unique_l (product.order_l Z) Z full (ground a)
    have fu := fn0_of_function_l (ZF.modelsKP zN)
      (image_function_l u ui uf (fn0_function_l (ZF.modelsKP Z₀) fy))
    rw [← eq]
    exact ⟨yu ▸ fu,j v,(image_member_l j ji jf).mpr ((readA v).mpr ⟨vD,vfn⟩),yu ▸ moved⟩

  refine_pack ⟨j,ji,jf,gnd,H,sub,full,union,A_H,vH,k₀,ki,kf,ground,?_,upper⟩
  have realF {x : E.Domain} (fn : Fn0_d (e ω) (e ω) x) : Fn0_d (j (e ω)) (j (e ω)) (j x) :=
    fn0_of_function_l (ZF.modelsKP zF) (image_function_l j ji jf (fn0_function_l (ZF.modelsKP z) fn))
  intro x
  constructor
  · intro hx
    obtain ⟨v,hv,rfl⟩ := (jf A x).mp hx
    obtain_dep ⟨hvD,fn⟩ := (readA v).mp hv
    obtain_dep ⟨a,copy⟩ := (rel.right v).mp hvD
    have low := cr_rank_real_forward_l hZFC h z e ei ef lim above quot ib (v_transitive_l _ rank) td rel copy fn
    obtain_dep ⟨q,J,n,C,R₀,b,τ,gq,pair,hn,stage,named⟩ := cc_capture_generic_l hZFC h z ei ef hits inc product poset gen fn low
    have same p : E.mem (e p) J ↔ M.mem p C ∧ G₀ p := (Iff.of_eq (congrFun (front gq pair stage) p)).symm
    obtain_dep ⟨large,hlarge⟩ := stage.stage.named_real_l Z product h.omega hn h.heights full same e named
    obtain_dep ⟨k,y,vy,kg,_,read⟩ := large
    have eq : k = k₀ := funext fun a => (kg a).unique_l (product.order_l Z) Z full (ground a)
    subst k
    exact ⟨realF fn,y,(real y).mpr (hlarge y vy),read.background_image_l j jf (fun p hp => by
      obtain_dep ⟨a,_,b,_,pair⟩ := fn.1 p hp
      exact ⟨a,b,pair⟩)⟩
  · rintro ⟨fx,y,hy,read⟩
    obtain_dep ⟨_,v,hv,vread⟩ := upper y hy
    obtain ⟨u,hu,rfl⟩ := (jf A v).mp hv
    have eq := read.unique_l (ZF.modelsKP zF) vread (fn0_function_l (ZF.modelsKP zF) fx).1.1
      (fn0_function_l (ZF.modelsKP zF) (realF ((readA u).mp hu).2)).1.1
    exact eq.symm ▸ hv

end YesMetaZFC.SetTheory.Stationary

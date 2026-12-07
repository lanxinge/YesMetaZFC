import YesMetaZFC.SetTheory.Stationary.CountableSharpCommon
import YesMetaZFC.SetTheory.CumulativeRegularCover

/-! # 共同模型的短正则高度向两份实际模型反射 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {N : Structure.{u}} {F : Structure.{v}}

/-- 捕获 δ 的平方内的图足以反射共同模型的正则性。 -/
theorem cs_regular_reflect_l (zN : N.Models ZF) (zF : F.Models ZF)
    (j : N.Domain → F.Domain) (ji : Function.Injective j)
    (jf : ∀ a x, F.mem x (j a) ↔ ∃ b, N.mem b a ∧ j b = x)
    {δ : N.Domain} {T : F.Domain} (tr : F.TransitiveSet T) (δT : F.mem (j δ) T)
    {nt : Nonempty {x // F.mem x T}} (zt : (rt_model_l T nt).Models ZF)
    (reg : (rt_model_l T nt).IsRegularCardinal (kp_pair_l (ZF.modelsKP zt)) ⟨j δ,δT⟩)
    (capture : ∀ f : N.Domain, (∀ p, N.mem p f → ∃ a b, N.mem a δ ∧ N.mem b δ ∧ KPair_d N p a b) → F.mem (j f) T) :
    N.IsRegularCardinal (kp_pair_l (ZF.modelsKP zN)) δ := by
  let n := ZF.modelsKP zN
  let f := ZF.modelsKP zF
  let t := ZF.modelsKP zt
  let I := kp_pair_l n
  let J := kp_pair_l f
  let T₀ := rt_model_l T nt
  let d : T₀.Domain := ⟨j δ,δT⟩
  have pairT (a b : F.Domain) (ha : F.mem a T) (hb : F.mem b T) :
      ∃ p, F.mem p T ∧ Pair_d F p a b := by
    obtain_dep ⟨p,hp⟩ := KP.exists_pair t ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨p.val,p.property,fun x => ⟨?_,?_⟩⟩
    · intro hx
      rcases (hp ⟨x,tr p.val p.property x hx⟩).mp hx with eq | eq
      · exact Or.inl (congrArg Subtype.val eq)
      · exact Or.inr (congrArg Subtype.val eq)
    · rintro (eq | eq)
      · have hm : F.mem a p.val := (hp ⟨a,ha⟩).mpr (Or.inl rfl)
        exact eq.symm ▸ hm
      · have hm : F.mem b p.val := (hp ⟨b,hb⟩).mpr (Or.inr rfl)
        exact eq.symm ▸ hm
  have mem {a b : N.Domain} : F.mem (j a) (j b) ↔ N.mem a b := image_member_l j ji jf
  have ent := image_entry_iff_l j ji jf (KP.exists_pair n) zF.1
  have limitF := (rt_limit_l tr nt f d).mp reg.isLimitOrdinal
  have limit : N.IsLimitOrdinal δ := by
    refine ⟨image_ordinal_reflect_l j ji jf zF.1 limitF.1,?_,?_⟩
    · obtain_dep ⟨x,hx⟩ := limitF.2.1
      obtain_dep ⟨a,ha,_⟩ := (jf δ x).mp hx
      exact ⟨a,ha⟩
    · intro x hx
      obtain_dep ⟨y,hy,hxy⟩ := limitF.2.2 (j x) (mem.mpr hx)
      obtain ⟨a,ha,rfl⟩ := (jf δ y).mp hy
      exact ⟨a,ha,mem.mp hxy⟩
  have graph {μ g : N.Domain} (hμ : N.mem μ δ) (fn : N.IsSetFunctionFromTo I g μ δ) : F.mem (j g) T := by
    apply capture
    intro p hp
    obtain_dep ⟨x,y,pair⟩ := fn.1.1 p hp
    let xy : Rd_entry_d x y g := ⟨p,pair,hp⟩
    exact ⟨x,y,limit.1.transitive μ hμ x (fn.input_mem_of_pairMember xy),fn.output_mem_of_pairMember xy,pair⟩
  have imageFn {μ g} (fn : N.IsSetFunctionFromTo I g μ δ) : F.IsSetFunctionFromTo J (j g) (j μ) (j δ) :=
    image_function_l (hEN := zF.1) (hPN := KP.exists_pair f) j ji jf fn
  have forbid (μ : N.Domain) (hμ : N.mem μ δ) (g : N.Domain) (cofinal : N.IsCofinalOrdinalSequence I g μ δ) : False := by
    let a : T₀.Domain := ⟨j μ,tr _ δT _ (mem.mpr hμ)⟩
    let c : T₀.Domain := ⟨j g,graph hμ cofinal.isSetFunctionFromTo⟩
    have fn := imageFn cofinal.isSetFunctionFromTo
    let vals : F.IsOrdinalValuedSequence J (j g) (j μ) :=
      ⟨⟨image_ordinal_l j ji jf zN.1 (fun _ => KP.mem_minimal_exists_d f) cofinal.2.1.1.1.1,fn.1,fn.2.1⟩,
        fun _ _ _ hx => limitF.1.mem (fn.output_mem_of_pairMember hx)⟩
    obtain_dep ⟨Q,range,union⟩ := cofinal.2.2.1.2.2
    have rangeF : F.IsRangeOf J (j Q) (j g) := by
      intro y
      constructor
      · intro hy
        obtain ⟨v,hv,rfl⟩ := (jf Q y).mp hy
        obtain_dep ⟨x,hx⟩ := (range v).mp hv
        exact ⟨j x,(ent x v g).mp hx⟩
      · rintro ⟨x,xy⟩
        obtain_dep ⟨u,v,uv,_,rfl⟩ := (image_entries_l j jf cofinal.isSetFunctionFromTo.1.1 x y).mp xy
        exact mem.mpr ((range v).mpr ⟨u,uv⟩)
    have cof := image_cofinal_subset_l j ji jf zN.1 (fun _ => KP.mem_minimal_exists_d f) (cofinal.range_isCofinalSubset zN.1 range)
    have cf : F.IsCofinalOrdinalSequence J (j g) (j μ) (j δ) := by
      refine ⟨limitF,⟨vals,?_⟩,⟨limitF.1,vals,j Q,rangeF,cof.2.2⟩,fun _ _ _ hx => fn.output_mem_of_pairMember hx⟩
      intro i hi i' hi' ii y y' iy iy'
      obtain ⟨i,hi₀,rfl⟩ := (jf μ i).mp hi
      obtain ⟨i',hi₁,rfl⟩ := (jf μ i').mp hi'
      obtain ⟨y,_,rfl⟩ := (jf δ y).mp (fn.output_mem_of_pairMember iy)
      obtain ⟨y',_,rfl⟩ := (jf δ y').mp (fn.output_mem_of_pairMember iy')
      exact mem.mpr (cofinal.2.1.2 i hi₀ i' hi₁ (mem.mp ii) y y' ((ent _ _ _).mpr iy) ((ent _ _ _).mpr iy'))
    have ft := (rt_function_from_l tr nt zF.1 (KP.exists_pair f) pairT c a d).mpr fn
    obtain_dep ⟨Y,yr⟩ := ZF.exists_range_of_setFunction zt (kp_pair_l t) ft.1 ft.2.1
    have yrF := (rt_range_l tr nt zF.1 (KP.exists_pair f) pairT Y c).mp yr
    have cfT := rt_cofinal_down_l tr nt zF.1 (KP.exists_pair f) pairT c a d Y yrF cf
    rcases reg.2.2 a ⟨c,cfT⟩ with eq | less
    · have eqF : j μ = j δ := congrArg Subtype.val eq.symm
      have h : F.mem (j μ) (j δ) := mem.mpr hμ
      rw [eqF] at h
      exact KP.mem_irrefl_d f (j δ) h
    · exact KP.mem_irrefl_d f (j μ)
        ((limitF.1.mem (mem.mpr hμ)).transitive (j δ) less (j μ) (mem.mpr hμ))
  refine ⟨⟨limit.1,?_⟩,limit.hasCofinalOrdinalSequence_self zN I,?_⟩
  · rintro μ hμ ⟨g,bj⟩
    let a : T₀.Domain := ⟨j μ,tr _ δT _ (mem.mpr hμ)⟩
    let c : T₀.Domain := ⟨j g,graph hμ bj.1.1⟩
    have fn := imageFn bj.1.1
    have inj : F.IsSetInjectionFromTo J (j g) (j μ) (j δ) := ⟨fn,by
      intro x y z xz yz
      obtain ⟨x,hx,rfl⟩ := (jf μ x).mp (fn.input_mem_of_pairMember xz)
      obtain ⟨y,hy,rfl⟩ := (jf μ y).mp (fn.input_mem_of_pairMember yz)
      obtain ⟨z,hz,rfl⟩ := (jf δ z).mp (fn.output_mem_of_pairMember xz)
      exact congrArg j (bj.1.2 _ _ _ ((ent _ _ _).mpr xz) ((ent _ _ _).mpr yz))⟩
    have bh : F.IsSetBijectionFromTo J (j g) (j μ) (j δ) := ⟨inj,by
      intro y hy
      obtain ⟨y,hy₀,rfl⟩ := (jf δ y).mp hy
      obtain_dep ⟨x,hx,xy⟩ := bj.2 y hy₀
      exact ⟨j x,mem.mpr hx,(ent _ _ _).mp xy⟩⟩
    exact reg.1.2 a (mem.mpr hμ) ⟨c,(rt_bijection_l tr nt zF.1 (KP.exists_pair f) pairT c a d).mpr bh⟩
  · rintro μ ⟨g,hg⟩
    rcases limit.1.trichotomy zN.1 hg.2.1.1.1.1 (KP.difference_exists_d n) (KP.intersection_exists_d n δ μ) with eq | mul | lmu
    · exact Or.inl (zN.1.eq_of_same_members _ _ eq)
    · exact Or.inr mul
    · exact (forbid μ lmu g hg).elim

/-- 同一个 ZFC 模型可选严格高于两张序数大小界的正则高度。 -/
theorem cs_height_above_l (z : N.Models ZFC) {ω a b : N.Domain} (hw : N.IsOmega ω)
    (oa : N.IsOrdinal a) (ob : N.IsOrdinal b) :
    let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))
    ∃ d, N.IsRegularCardinal I d ∧ N.mem ω d ∧ N.mem a d ∧ N.mem b d := by
  let zf := ZFC.models_zf_l z
  let kp := ZF.modelsKP zf
  let I := kp_pair_l kp
  have bound x (ox : N.IsOrdinal x) : ∃ d, N.IsRegularCardinal I d ∧ N.mem ω d ∧ N.mem x d := by
    obtain_dep ⟨d,V,reg,above,rank,hx⟩ := ZFC.v_regular_cover_l I z hw x
    exact ⟨d,reg,above,ZF.v_ordinal_height_l zf rank ox hx⟩
  rcases oa.trichotomy zf.1 ob (KP.difference_exists_d kp) (KP.intersection_exists_d kp a b) with eq | lt | gt
  · have eq := zf.1.eq_of_same_members _ _ eq
    obtain_dep ⟨d,reg,above,bd⟩ := bound b ob
    exact ⟨d,reg,above,eq.symm ▸ bd,bd⟩
  · obtain_dep ⟨d,reg,above,bd⟩ := bound b ob
    exact ⟨d,reg,above,reg.1.1.transitive b bd a lt,bd⟩
  · obtain_dep ⟨d,reg,above,ad⟩ := bound a oa
    exact ⟨d,reg,above,ad,reg.1.1.transitive a ad b gt⟩

universe u₁
variable {M : Structure.{u₁}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 真实名字支撑给它的所有取值一个统一的检查基数界。 -/
theorem cs_support_value_bound_l {B R b σ S μ : M.Domain}
    (supp : Supp_d M B S) (tS : M.mem σ S) (acc : Acc M.mem S)
    (small : M.CardinalLessOrEqual I S μ) (O : Cond_order_d M B R b) {G : M.Domain → Prop}
    (g : Generic_d M B R b G) (k : M.Domain → (extension_l M Z B R b G).Domain)
    (ki : Function.Injective k) (kf : ∀ a x, (extension_l M Z B R b G).mem x (k a) ↔ ∃ b, M.mem b a ∧ k b = x)
    (kg : ∀ a, Gval_d M B R b G a (k a)) {A : (extension_l M Z B R b G).Domain} (value : Qval_d M B R b G σ A) :
    let zN := preserves_zf_l O Z g
    (extension_l M Z B R b G).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP zN)) A (k μ) := by
  let N := extension_l M Z B R b G
  let zN := preserves_zf_l O Z g
  let J := kp_pair_l (ZF.modelsKP zN)
  obtain_dep ⟨i,inj⟩ := small
  obtain_dep ⟨H,hit,code⟩ := g.value_set_l Z O k kg
  have hH : N.MemberSubset H (k B) := fun p hp => ((code B).proper p hp).1
  have hits p : G p ↔ N.mem (k p) H :=
    ((hit (k p)).trans ⟨fun ⟨q,gq,eq⟩ => (ki eq) ▸ gq,fun hp => ⟨p,hp,rfl⟩⟩).symm
  obtain_dep ⟨R',Y,F,edges,eval⟩ := nv_eval_exists_l zN H (k S)
  have read {s : M.Domain} (hs : M.mem s S) {x : N.Domain} (sx : Qval_d M B R b G s x) : Rd_entry_d (k s) x F := by
    exact nv_eval_generic_l Z zN O g k ki kf id (fun a y => ⟨fun hy => ⟨y,hy,rfl⟩,fun ⟨v,hv,eq⟩ => eq ▸ hv⟩)
      supp hs hits hH edges eval (acc.inv hs) sx
  have sub : N.MemberSubset A Y := by
    intro x hx
    obtain_dep ⟨t,p,tp,_,tx⟩ := (qval_mem_l O Z g value).mp hx
    exact (eval.function.bound_l (read ((supp_entry_l M supp tS tp).1) tx)).2
  have size := ZFC.surjection_bound_l J (preserves_zfc_l O hZFC g)
    (fn0_function_l (ZF.modelsKP zN) eval.function) (fun x hx => eval.onto x hx)
  obtain_dep ⟨a,aa⟩ := ZF.exists_inclusionInjection zN J sub
  obtain_dep ⟨u,uu⟩ := size
  obtain_dep ⟨v,vv⟩ := ZF.exists_compositionInjection zN J aa uu
  exact ZF.exists_compositionInjection zN J vv (image_injection_l k ki kf inj)

/-- 用实际低秩名字的支撑给原扩张的指定集合统一估计大小。 -/
theorem cs_low_name_bound_l {ω m W B R b τ : M.Domain} (hw : M.IsOmega ω) (above : M.mem ω m)
    (reg : M.IsRegularCardinal I m) (strong : M.IsStrongLimitCardinal I m)
    (rank : V_d I m W) (tW : M.mem τ W) (acc : Acc M.mem W)
    (O : Cond_order_d M B R b) {G : M.Domain → Prop} (g : Generic_d M B R b G)
    (k : M.Domain → (extension_l M Z B R b G).Domain)
    (ki : Function.Injective k) (kf : ∀ a x, (extension_l M Z B R b G).mem x (k a) ↔ ∃ b, M.mem b a ∧ k b = x)
    (kg : ∀ a, Gval_d M B R b G a (k a)) {A : (extension_l M Z B R b G).Domain} (value : Qval_d M B R b G τ A) :
    let N := extension_l M Z B R b G
    let J := kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))
    ∃ μ, M.mem μ m ∧ N.CardinalLessOrEqual J A (k μ) := by
  obtain_dep ⟨S,sW,tS,supp⟩ := np_small_support_l Z rank reg.isLimitOrdinal tW (qval_name_l value)
  obtain_dep ⟨μ,μm,small⟩ := ZFC.inaccessible_member_small_l hZFC hw above reg strong rank sW
  exact ⟨μ,μm,cs_support_value_bound_l hZFC supp tS (acc.inv sW) small O g k ki kf kg value⟩

/-- 原小强迫的两个序数坐标有旧平方为界，故右侧正则性可由 T 反射。 -/
theorem cs_product_height_l (zF : F.Models ZF) {m W B R b δ c S : M.Domain}
    (rank : V_d I m W) (lim : M.IsLimitOrdinal m) (src : Smem_d I c W S)
    (native : (smdl_structure_l I (R := S) src.1.2.1).Models ZF) (bW : M.mem B W) (acc : Acc M.mem W)
    (O : Cond_order_d M B R b) {G : M.Domain → Prop} (gen : Generic_d M B R b G)
    (e : M.Domain → F.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, F.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    (k : M.Domain → (extension_l M Z B R b G).Domain)
    (ki : Function.Injective k) (kf : ∀ a x, (extension_l M Z B R b G).mem x (k a) ↔ ∃ b, M.mem b a ∧ k b = x)
    (kg : ∀ a, Gval_d M B R b G a (k a))
    (l : (extension_l M Z B R b G).Domain → F.Domain) (li : Function.Injective l)
    (lf : ∀ a x, F.mem x (l a) ↔ ∃ y, (extension_l M Z B R b G).mem y a ∧ l y = x)
    {H T : F.Domain} (hH : F.MemberSubset H (e B)) (hits : ∀ p, G p ↔ F.mem (e p) H)
    (tr : F.TransitiveSet T) (hT : F.mem H T) (fixed : ∀ a, M.mem a W → F.mem (e a) T)
    (hδ : M.mem δ m) (eq : l (k δ) = e δ) {nt : Nonempty {x // F.mem x T}} (zt : (rt_model_l T nt).Models ZF)
    (reg : (rt_model_l T nt).IsRegularCardinal (kp_pair_l (ZF.modelsKP zt)) ⟨e δ,fixed δ (ZF.v_ordinal_mem_l I Z rank hδ)⟩) :
    (extension_l M Z B R b G).IsRegularCardinal (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z gen))) (k δ) := by
  let N := extension_l M Z B R b G
  let zN := preserves_zf_l O Z gen
  have dW := ZF.v_ordinal_mem_l I Z rank hδ
  have dT : F.mem (l (k δ)) T := eq.symm ▸ fixed δ dW
  have dc : (⟨l (k δ),dT⟩ : (rt_model_l T nt).Domain) = ⟨e δ,fixed δ dW⟩ := Subtype.ext eq
  apply cs_regular_reflect_l zN zF l li lf tr dT zt (dc.symm ▸ reg)
  intro f bounded
  obtain_dep ⟨Q,prod⟩ := ZF.exists_cartesianProduct Z I δ δ
  have qW := ZF.v_product_mem_l I Z rank lim dW dW prod
  have pr := image_product_l (hEN := zN.1) (hPN := KP.exists_pair (ZF.modelsKP zN)) k ki kf prod
  have sub : N.MemberSubset f (k Q) := fun p hp => by
    obtain_dep ⟨a,b,ha,hb,pair⟩ := bounded p hp
    exact (pr p).mpr ⟨a,ha,b,hb,pair⟩
  obtain_dep ⟨_,_,_,result⟩ := cr_capture_bounded_value_l Z zF rank lim src native bW qW acc O gen k kg e ei ef l lf
    hH hits tr hT fixed zt sub
  exact result

universe u₂
variable {E : Structure.{u₂}} {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local_alias "N₁" => cr_structure_l hZFC h
local_alias "NZ" => ZFC.models_zf_l (cr_models_zfc_l hZFC h)
local_alias "J" => kp_pair_l (ZF.modelsKP NZ)

/-- 左侧全部有界序数图落在原秩段，从同一个 T 反射正则性。 -/
theorem cs_tower_height_l (zF : F.Models ZF)
    {e : M.Domain → E.Domain} {q j f D : E.Domain} {b t δ : (N₁).Domain}
    (rel : Cr_rank_iso_d hZFC h e q j f D b) (trD : E.TransitiveSet D)
    (rank : V_d J t b) (lim : (N₁).IsLimitOrdinal t) {nb : Nonempty {x // (N₁).mem x b}}
    (zb : (rt_model_l b nb).Models ZF) {y : E.Domain} (dy : Cr_rank_copy_d hZFC h e q j f δ y)
    (j₀ : E.Domain → F.Domain) (ji : Function.Injective j₀)
    (jf : ∀ a x, F.mem x (j₀ a) ↔ ∃ b, E.mem b a ∧ j₀ b = x)
    {T : F.Domain} (tr : F.TransitiveSet T) (dT : F.MemberSubset (j₀ D) T) {nt : Nonempty {x // F.mem x T}}
    (zt : (rt_model_l T nt).Models ZF) (yT : F.mem (j₀ y) T)
    (reg : (rt_model_l T nt).IsRegularCardinal (kp_pair_l (ZF.modelsKP zt)) ⟨j₀ y,yT⟩) :
    (N₁).mem δ t ∧ (N₁).IsRegularCardinal J δ := by
  classical
  let B := rt_model_l b nb
  let trb := v_transitive_l J rank
  have db := (rel.left δ).mpr ⟨y,dy⟩
  let l (p : B.Domain) : E.Domain := Classical.choose ((rel.left p.val).mp p.property)
  have cv (p : B.Domain) : Cr_rank_copy_d hZFC h e q j f p.val (l p) :=
    Classical.choose_spec ((rel.left p.val).mp p.property)
  have li : Function.Injective l := fun a b eq => Subtype.ext ((rel.compare _ _ _ _ (cv a) (cv b)).1.mpr eq)
  have lf (a : B.Domain) x : E.mem x (l a) ↔ ∃ b, B.mem b a ∧ l b = x := by
    constructor
    · intro hx
      obtain_dep ⟨p,px⟩ := (rel.right x).mp (trD _ ((rel.right _).mpr ⟨a.val,cv a⟩) x hx)
      let p₀ : B.Domain := ⟨p,(rel.left p).mpr ⟨x,px⟩⟩
      exact ⟨p₀,(rel.compare _ _ _ _ px (cv a)).2.mpr hx,(rel.compare _ _ _ _ (cv p₀) px).1.mp rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact (rel.compare _ _ _ _ (cv p) (cv a)).2.mp hp
  let k := j₀ ∘ l
  have kf (a : B.Domain) x : F.mem x (k a) ↔ ∃ b, B.mem b a ∧ k b = x := by
    constructor
    · intro hx
      obtain ⟨v,hv,rfl⟩ := (jf (l a) x).mp hx
      obtain ⟨b,hb,rfl⟩ := (lf a v).mp hv
      exact ⟨b,hb,rfl⟩
    · rintro ⟨b,hb,rfl⟩
      exact (jf _ _).mpr ⟨l b,(lf a _).mpr ⟨b,hb,rfl⟩,rfl⟩
  have covered (p : B.Domain) : F.mem (k p) T :=
    dT _ ((image_member_l j₀ ji jf).mpr ((rel.right _).mpr ⟨p.val,cv p⟩))
  let d : B.Domain := ⟨δ,db⟩
  have same : k d = j₀ y := congrArg j₀ ((rel.compare δ δ (l d) y (cv d) dy).1.mp rfl)
  have eq : (⟨k d,covered d⟩ : (rt_model_l T nt).Domain) = ⟨j₀ y,yT⟩ := Subtype.ext same
  have regB := cs_regular_reflect_l zb zF k (ji.comp li) kf tr (covered d) zt (eq.symm ▸ reg) (fun f _ => covered f)
  have rn := cs_regular_reflect_l NZ NZ (id : (N₁).Domain → (N₁).Domain) Function.injective_id
    (fun a x => ⟨fun hx => ⟨x,hx,rfl⟩,fun ⟨w,hw,eq⟩ => eq ▸ hw⟩) trb db zb regB (by
      intro F bound
      obtain_dep ⟨Q,prod⟩ := ZF.exists_cartesianProduct NZ J δ δ
      exact v_subset_mem_l J rank (ZF.v_product_mem_l J NZ rank lim db db prod) (fun p hp => by
        obtain_dep ⟨a,b,ha,hb,ab⟩ := bound p hp
        exact (prod p).mpr ⟨a,ha,b,hb,ab⟩))
  exact ⟨ZF.v_ordinal_height_l NZ rank rn.1.1 db,rn⟩

end YesMetaZFC.SetTheory.Stationary

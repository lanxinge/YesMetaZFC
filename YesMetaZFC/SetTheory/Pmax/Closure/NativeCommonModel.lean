import YesMetaZFC.SetTheory.Pmax.Closure.NativeRowIdeal
import YesMetaZFC.SetTheory.Pmax.Closure.CommonNextTable
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceModelKP

/-! # 工作条件内的实际共同商及同一传递坍塌 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal FilterZF Ideal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {W : Structure.{v}}

/-- 原行同时含有定义域和所取常值。它构造的常值图也在载体并中。 -/
private theorem cl_row_constant_native_l (K : M.Models KP) {ω z δ a E F N J X x : M.Domain}
    (rows : Cl_countable_rows_native_d K ω z δ a E F N J X)
    (theory : ∀ i Y L, Rd_entry_d i Y N → Rd_entry_d i L J → Cl_ideal_row_d K δ Y L)
    (xX : M.mem x X) : ∃ f, M.mem f X ∧ Fn0_d δ X f ∧ ∀ i y, Rd_entry_d i y f ↔ M.mem i δ ∧ y = x := by
  obtain_dep ⟨_,_,_,_,_,jd,_,_,union⟩ := rows.1
  obtain_dep ⟨i,iw,Y,iy,xY⟩ := (union x).mp xX
  obtain_dep ⟨L,il⟩ := (jd i).mp iw
  obtain_dep ⟨c,R,tr,src,k,d,_,eq,_,_,_⟩ := theory i Y L iy il
  obtain_dep ⟨f,fY,fn,read⟩ := cl_constant_row_l K src tr k (eq ▸ d.property) xY
  have sub : M.MemberSubset Y X := fun y hy => (union y).mpr ⟨i,iw,Y,iy,hy⟩
  exact ⟨f,sub f fY,fn.mono_target_l sub,read⟩

/-- 全部原行代表及规范商在工作模型内形成实际集合，并保留临界点的常值类。 -/
theorem cl_common_raw_native_l (K : M.Models KP) {ω z δ a E F N J X U : M.Domain}
    (hw : M.IsOmega ω) (rows : Cl_countable_rows_native_d K ω z δ a E F N J X)
    (theory : ∀ i Y L, Rd_entry_d i Y N → Rd_entry_d i L J → Cl_ideal_row_d K δ Y L)
    (base : Base_d δ U) :
    ∃ R G c p C T f b, Rd_fun_d .mem X X X R ∧ (∀ h, M.mem h G ↔ M.mem h X ∧ Fn0_d δ X h) ∧
      Rp_model_d (kp_pair_l K) δ X U R c G p C T ∧ Rd_entry_d f b p ∧
      (∀ i x, Rd_entry_d i x f ↔ M.mem i δ ∧ x = δ) := by
  obtain_dep ⟨_,_,_,nd,_,_,_,_,union⟩ := rows.1
  obtain_dep ⟨i,_,iw⟩ := hw.1.1
  obtain_dep ⟨Y,iy⟩ := (nd i).mp iw
  obtain_dep ⟨_,_,_,_,δY,_⟩ := rows.root_fields_l K iy
  obtain_dep ⟨f,fX,fn,constant⟩ := cl_row_constant_native_l K rows theory ((union δ).mpr ⟨i,iw,Y,iy,δY⟩)
  obtain ⟨R₀,rel⟩ := rd_fun_exists_l K .mem X X X
  obtain_dep ⟨G,pool⟩ := rp_family_exists_l K δ X X
  have fG := (pool f).mpr ⟨fX,fn⟩
  obtain_dep ⟨c,p,C,T,model⟩ := rp_model_kp_l K (R := R₀) base (fun h hG => ((pool h).mp hG).2) ⟨f,fG⟩
  obtain_dep ⟨b,_,fb⟩ := model.map.projection.2.2 f fG
  exact_pack ⟨R₀,G,c,p,C,T,f,b,rel,pool,model,fb,constant⟩

/-- 相对超滤只读既有载体的子集，故成员满嵌入保留全部决定和按行的向上封闭。 -/
private theorem cl_ultra_image_l (e : W.Domain → M.Domain) (ei : Function.Injective e)
    (full : ∀ a x, M.mem x (e a) ↔ ∃ b, W.mem b a ∧ e b = x)
    {X δ U : W.Domain} (u : Sf_ultra_d X δ U) : Sf_ultra_d (e X) (e δ) (e U) := by
  have m {x y : W.Domain} := image_member_l e ei full (a := x) (b := y)
  have s {x y : W.Domain} := image_subset_iff_l e ei full (a := x) (b := y)
  refine ⟨⟨?_,m.mpr u.base.top,?_⟩,?_,?_,?_⟩
  · intro A aU
    obtain ⟨a,ha,rfl⟩ := (full U A).mp aU
    exact s.mpr (u.base.bounds a ha)
  · intro A B aU bU
    obtain ⟨a,ha,rfl⟩ := (full U A).mp aU
    obtain ⟨b,hb,rfl⟩ := (full U B).mp bU
    obtain_dep ⟨c,hc,ca,cb⟩ := u.base.meet a b ha hb
    exact ⟨e c,m.mpr hc,s.mpr ca,s.mpr cb⟩
  · intro A aU
    obtain ⟨a,ha,rfl⟩ := (full U A).mp aU
    obtain_dep ⟨b,ba⟩ := u.proper a ha
    exact ⟨e b,m.mpr ba⟩
  · intro A B aU bX bδ ab
    obtain ⟨a,ha,rfl⟩ := (full U A).mp aU
    obtain ⟨b,hb,rfl⟩ := (full X B).mp bX
    exact m.mpr (u.upward a b ha hb (s.mp bδ) (s.mp ab))
  · intro A B aX aδ bX comp
    obtain ⟨a,ha,rfl⟩ := (full X A).mp aX
    obtain ⟨b,hb,rfl⟩ := (full X B).mp bX
    exact (u.decides a b ha (s.mp aδ) hb (fun x => m.symm.trans
      ((comp (e x)).trans (and_congr m (not_congr m))))).imp m.mpr m.mpr

private theorem cl_normal_image_l (K : M.Models KP) (k : W.Models KP)
    (e : W.Domain → M.Domain) (ei : Function.Injective e)
    (full : ∀ a x, M.mem x (e a) ↔ ∃ b, W.mem b a ∧ e b = x)
    {X δ U : W.Domain} (h : Cl_normal_d X δ U) : Cl_normal_d (e X) (e δ) (e U) := by
  intro A f aU fX fn reg
  obtain ⟨a,ha,rfl⟩ := (full U A).mp aU
  obtain ⟨r,hr,rfl⟩ := (full X f).mp fX
  have m {x y : W.Domain} := image_member_l e ei full (a := x) (b := y)
  have d {x y r : W.Domain} := image_entry_iff_l e ei full (KP.exists_pair k) K.1 x y r
  let ρ : Env W 3 := ⟨fun i => [a,δ,r].get i,fun _ => a⟩
  have fr : Fn0_d a δ r := (fn0_sat_l k.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
    ((delta0_image_l e ei full (fn0_delta_l ..) ρ).mpr
      ((fn0_sat_l K.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)).mpr fn))
  obtain_dep ⟨n,nδ,B,bU,ba,hit⟩ := h a r ha hr fr (fun i n ir => m.mp (reg (e i) (e n) (d.mp ir)))
  refine_pack ⟨e n,m.mpr nδ,e B,m.mpr bU,(image_subset_iff_l e ei full).mpr ba,?_⟩
  intro x hx
  obtain ⟨i,ib,rfl⟩ := (full B x).mp hx
  exact d.mp (hit i ib)

/-- 从外部已验证的良基关系回读最小元判据，在工作模型内作原 Mostowski 坍塌。 -/
theorem cl_collapse_pull_l (Z : M.Models ZF) (k : W.Models KP) (sep : Sep_schema_d W)
    (e : W.Domain → M.Domain) (ei : Function.Injective e)
    (full : ∀ a x, M.mem x (e a) ↔ ∃ b, W.mem b a ∧ e b = x)
    {C T : W.Domain} {D F : M.Domain} (h : Wc_iso_d (e C) (e T) D F) :
    ∃ V p, Wc_iso_d C T V p ∧ e V = D ∧ e p = F := by
  let K := ZF.modelsKP Z
  have least := h.well_founded_l K
  have wf : Wf_rel_d C T := by
    rintro A sub ⟨x,hx⟩
    obtain_dep ⟨v,vA,min⟩ := least (e A) ((image_subset_iff_l e ei full).mpr sub)
      ⟨e x,(image_member_l e ei full).mpr hx⟩
    obtain ⟨a,aA,rfl⟩ := (full A v).mp vA
    exact ⟨a,aA,fun b bA ba => min (e b) ((image_member_l e ei full).mpr bA)
      ((image_entry_iff_l e ei full (KP.exists_pair k) Z.1 b a T).mp ba)⟩
  let ρ : Env W 2 := ⟨Fin.cases C (fun _ => T),fun _ => C⟩
  have ext : Wc_ext_d C T := (wc_ext_sat_l k.1 ρ (.bound 0) (.bound 1)).mp
    ((delta0_image_l e ei full (wc_ext_delta_l ..) ρ).mpr
      ((wc_ext_sat_l Z.1 (image_env_l e ρ) (.bound 0) (.bound 1)).mpr (h.extensional_l Z.1)))
  obtain_dep ⟨V,p,iso⟩ := wc_iso_exists_l k sep wf ext
  let η : Env W 4 := ⟨fun i => [C,T,V,p].get i,fun _ => C⟩
  have im : Wc_iso_d (e C) (e T) (e V) (e p) :=
    (wc_iso_sat_l Z.1 (image_env_l e η) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
      ((delta0_image_l e ei full (wc_iso_delta_l ..) η).mp
        ((wc_iso_sat_l k.1 η (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr iso))
  exact ⟨V,p,iso,im.unique_l Z h,im.graph_unique_l Z h⟩

/-- 后继载体列和理想列都是共同箭头与原列的实际有界复合。 -/
theorem cl_common_row_columns_l (K : M.Models KP) {ω z δ a E F N J X V j : M.Domain}
    (hw : M.IsOmega ω) (rows : Cl_countable_rows_native_d K ω z δ a E F N J X)
    (theory : ∀ i Y L, Rd_entry_d i Y N → Rd_entry_d i L J → Cl_ideal_row_d K δ Y L)
    (arrow : Fn0_d X V j) :
    ∃ N' J' a', Fn0_d ω V N' ∧ Fn0_d ω V J' ∧ Rd_entry_d a a' j ∧
      (∀ i A, Rd_entry_d i A N' ↔ ∃ Y, Rd_entry_d i Y N ∧ Rd_entry_d Y A j) ∧
      (∀ i A, Rd_entry_d i A J' ↔ ∃ L, Rd_entry_d i L J ∧ Rd_entry_d L A j) := by
  obtain_dep ⟨_,_,nf,nd,jf,jd,_,link,union⟩ := rows.1
  have ny i Y (iy : Rd_entry_d i Y N) : M.mem Y X := by
    have iw := (nd i).mpr ⟨Y,iy⟩
    obtain_dep ⟨l,s,lw⟩ := hw.1.2 i iw
    obtain_dep ⟨L,iL⟩ := (jd i).mp iw
    obtain_dep ⟨A,lA⟩ := (nd l).mp lw
    obtain_dep ⟨U,lU⟩ := (jd l).mp lw
    exact (union Y).mpr ⟨l,lw,A,lA,(link i l Y A L U s.predecessor_mem iy iL lA lU).1⟩
  have nj i L (il : Rd_entry_d i L J) : M.mem L X := by
    have iw := (jd i).mpr ⟨L,il⟩
    obtain_dep ⟨Y,iy⟩ := (nd i).mp iw
    obtain_dep ⟨_,_,_,_,_,_,L₀,_,eq,_,_⟩ := theory i Y L iy il
    exact (union L).mpr ⟨i,iw,Y,iy,eq ▸ L₀.property⟩
  have fnN := fn0_of_function_l K (show M.IsSetFunctionFromTo (kp_pair_l K) N ω X from
    ⟨nf,nd,fun i hi => ((nd i).mp hi).imp fun Y iy => ⟨ny i Y iy,iy⟩⟩)
  have fnJ := fn0_of_function_l K (show M.IsSetFunctionFromTo (kp_pair_l K) J ω X from
    ⟨jf,jd,fun i hi => ((jd i).mp hi).imp fun L il => ⟨nj i L il,il⟩⟩)
  obtain_dep ⟨N',cn⟩ := cp0_exists_l K fnN arrow
  obtain_dep ⟨J',cj⟩ := cp0_exists_l K fnJ arrow
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  obtain_dep ⟨Y,oy⟩ := (nd o).mp ow
  obtain_dep ⟨_,_,_,_,_,aY⟩ := rows.root_fields_l K oy
  obtain_dep ⟨a',_,aa⟩ := arrow.2.1 a ((union a).mpr ⟨o,ow,Y,oy,aY⟩)
  refine_pack ⟨N',J',a',cn.1,cj.1,aa,fun i A => ⟨?_,?_⟩,fun i A => ⟨?_,?_⟩⟩
  · intro h
    obtain_dep ⟨Y,_,iy⟩ := fnN.2.1 i (cn.1.bound_l h).1
    exact ⟨Y,iy,(cn.value_l fnN arrow iy).mp h⟩
  · rintro ⟨Y,iy,ya⟩
    exact (cn.value_l fnN arrow iy).mpr ya
  · intro h
    obtain_dep ⟨L,_,il⟩ := fnJ.2.1 i (cj.1.bound_l h).1
    exact ⟨L,il,(cj.value_l fnJ arrow il).mp h⟩
  · rintro ⟨L,il,la⟩
    exact (cj.value_l fnJ arrow il).mpr la

/-- 原行可迭代性验证背景中的同一个商。投影、商关系、临界常值类和坍塌在工作模型内实际存在。 -/
theorem cl_common_collapse_native_l (CM : M.Models ZFC) (k : W.Models KP) (sep : Sep_schema_d W)
    (e : W.Domain → M.Domain) (ei : Function.Injective e)
    (full : ∀ a x, M.mem x (e a) ↔ ∃ b, W.mem b a ∧ e b = x)
    {ω z δ a E F N J X U : W.Domain} {Ω : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega (e ω)) (zero : ∀ x, ¬ M.mem x (e z))
    (ho : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) Ω (e ω))
    (ef : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (e E))
    (h : Cl_limit_row_table_d CM (e ω) Ω (e z) (e δ) (e a) (e E) (e F) (e N) (e J) (e X))
    (nw : W.IsOmega ω) (rows : Cl_countable_rows_native_d k ω z δ a E F N J X)
    (sub : W.MemberSubset U X) (ultra : Sf_ultra_d X δ U) (norm : Cl_normal_d X δ U)
    (avoid : ∀ i L A, Rd_entry_d i L J → W.mem A L → ¬ W.mem A U) :
    ∃ R G c p C T f b V q β j, Rd_fun_d .mem X X X R ∧ (∀ g, W.mem g G ↔ W.mem g X ∧ Fn0_d δ X g) ∧
      Rp_model_d (kp_pair_l k) δ X U R c G p C T ∧ Rd_entry_d f b p ∧
      (∀ i x, Rd_entry_d i x f ↔ W.mem i δ ∧ x = δ) ∧ Wc_iso_d C T V q ∧ Rd_entry_d b β q ∧
      W.IsOrdinal β ∧ W.CardinalLessOrEqual (kp_pair_l k) β ω ∧ W.CardinalLessOrEqual (kp_pair_l k) V ω ∧
      W.IsSetInjectionFromTo (kp_pair_l k) j X V ∧ Rd_entry_d δ β j ∧ W.mem δ β ∧
      (∀ x y, Rd_entry_d x y j ↔ W.mem x X ∧ ∃ u, Cl_const0_d δ G p x u ∧ Rd_entry_d u y q) ∧
      (∀ n, W.mem n δ → Rd_entry_d n n j) ∧
      (∀ A y, W.MemberSubset A δ → Rd_entry_d A y j → (W.mem δ y ↔ W.mem A U)) ∧
      (∃ H, M.IsUnionOf (e β) H ∧
        (∀ θ, M.mem θ H ↔ ∃ i Y, Rd_entry_d i Y (e N) ∧ ∀ x, M.mem x θ ↔ M.mem x Y ∧ M.IsOrdinal x)) ∧
      ∃ N' J' a' : W.Domain, Fn0_d ω V N' ∧ Fn0_d ω V J' ∧ Rd_entry_d a a' j ∧
        (∀ i A, Rd_entry_d i A N' ↔ ∃ Y, Rd_entry_d i Y N ∧ Rd_entry_d Y A j) ∧
        (∀ i A, Rd_entry_d i A J' ↔ ∃ L, Rd_entry_d i L J ∧ Rd_entry_d L A j) ∧
        ∃ F', Cl_limit_row_table_d CM (e ω) Ω (e z) (e β) (e a') (e E) F' (e N') (e J') (e V) ∧
          (∀ i s, Rd_entry_d i s F' → M.mem s (e V)) ∧
          ∀ i Y A c R d S, Rd_entry_d i Y N → Rd_entry_d i A N' →
            Smem_d (kp_pair_l k) c Y R → Smem_d (kp_pair_l k) d A S → ∃ f : W.Domain,
              Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (e ω) (e c) (e d) (e Y) (e A) (e f) ∧
              ∀ x y, Rd_entry_d x y f ↔ W.mem x Y ∧ Rd_entry_d x y j := by
  let Z := ZFC.models_zf_l CM
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  have mem {x y : W.Domain} := image_member_l e ei full (a := x) (b := y)
  have rd x y g := image_entry_iff_l e ei full (KP.exists_pair k) K.1 x y g
  have theory := h.toCl_row_core_d.ideal_source_l CM k e ei full rows
  obtain_dep ⟨R,G,c,p,C,T,f,b,rel,pool,model,fb,constant⟩ := cl_common_raw_native_l k nw rows theory ultra.base
  have imAvoid i L A (iL : Rd_entry_d i L (e J)) (aL : M.mem A L) (aU : M.mem A (e U)) : False := by
    obtain_dep ⟨_,_,_,_,jf,_,_⟩ := rows.1
    obtain_dep ⟨j,V,jV,rfl,rfl⟩ := (image_entries_l e full jf.1 i L).mp iL
    obtain ⟨a,aV,rfl⟩ := (full V A).mp aL
    exact avoid j V a jV aV (mem.mp aU)
  have imSub := (image_subset_iff_l e ei full).mpr sub
  have imUltra := cl_ultra_image_l e ei full ultra
  have imNorm := cl_normal_image_l K k e ei full norm
  obtain_dep ⟨H,R₀,G₀,c₀,p₀,C₀,T₀,f₀,b₀,B,η,r,D,V,q,heights,rel₀,pool₀,model₀,raw,un,ord,_,ηCount,iso,bη⟩ :=
    h.simultaneous_successor_l CM wf hw zero ho ef imSub imUltra imNorm imAvoid
  let φ : Env W 2 := ⟨Fin.cases X (fun _ => R),fun _ => X⟩
  have imRel : Rd_fun_d .mem (e X) (e X) (e X) (e R) :=
    (rd_graph_sat_l K (image_env_l e φ) .mem (.bound 0) (.bound 0) (.bound 0) (.bound 1)).mp
      ((delta0_image_l e ei full (rd_graph_delta_l .mem ..) φ).mp
        ((rd_graph_sat_l k φ .mem (.bound 0) (.bound 0) (.bound 0) (.bound 1)).mpr rel))
  have rEq := Z.1.eq_of_same_members (e R) R₀ fun x => (imRel x).trans (rel₀ x).symm
  subst R₀
  have fn (g : W.Domain) : Fn0_d δ X g ↔ Fn0_d (e δ) (e X) (e g) := by
    let ρ : Env W 3 := ⟨fun i => [δ,X,g].get i,fun _ => X⟩
    exact (fn0_sat_l k.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((delta0_image_l e ei full (fn0_delta_l ..) ρ).trans (fn0_sat_l K.1 (image_env_l e ρ) ..))
  have pEq : e G = G₀ := Z.1.eq_of_same_members (e G) G₀ fun g => by
    rw [pool₀ g]
    constructor
    · intro h
      obtain ⟨t,tG,rfl⟩ := (full G g).mp h
      obtain_dep ⟨tx,tf⟩ := (pool t).mp tG
      exact ⟨mem.mpr tx,(fn t).mp tf⟩
    · rintro ⟨gx,gf⟩
      obtain ⟨t,tx,rfl⟩ := (full X g).mp gx
      exact mem.mpr ((pool t).mpr ⟨tx,(fn t).mpr gf⟩)
  subst G₀
  let ρ : Env W 9 := ⟨fun i => [δ,X,U,R,c,G,p,C,T].get i,fun _ => X⟩
  let ts : Fin 9 → Term 9 := .bound
  have imModel : Rp_model_d I (e δ) (e X) (e U) (e R) (e c) (e G) (e p) (e C) (e T) :=
    (rp_model0_iff_l K).mp ((rp_model0_sat_l K.1 (image_env_l e ρ) (ts 0) (ts 1) (ts 2) (ts 3)
      (ts 4) (ts 5) (ts 6) (ts 7) (ts 8)).mp
      ((delta0_image_l e ei full (rp_model0_delta_l ..) ρ).mp ((rp_model0_sat_l k.1 ρ (ts 0) (ts 1)
        (ts 2) (ts 3) (ts 4) (ts 5) (ts 6) (ts 7) (ts 8)).mpr ((rp_model0_iff_l k).mpr model))))
  have ce := imModel.unique_l I K.1 model₀
  obtain_dep ⟨ec,et⟩ := I.injective imModel.code.1 (ce.symm ▸ model₀.code.1)
  subst C₀ T₀
  have ep := imModel.map.projection.1.1.eq_of_pairMember_iff K.1 model₀.map.projection.1.1
    (fun f B => (imModel.map.classes f B).trans (model₀.map.classes f B).symm)
  subst p₀
  obtain_dep ⟨i,_,iw⟩ := hw.1.1
  obtain_dep ⟨Y,iy⟩ := (raw.function.2 i).mp iw
  have fb₀ := (raw.critical i Y iy).1
  have efb := (rd f b p).mp fb
  have ff := model.map.functions f (model.map.projection.input_mem_of_pairMember fb)
  have eqf : e f = f₀ := ((fn f).mp ff).ext_l K.1
    (model₀.map.functions f₀ (model₀.map.projection.input_mem_of_pairMember fb₀)) (fun i hi => by
      obtain ⟨j,jδ,rfl⟩ := (full δ i).mp hi
      exact ⟨e δ,(rd j δ f).mp ((constant j δ).mpr ⟨jδ,rfl⟩),(raw.critical_const (e j) (e δ)).mpr ⟨hi,rfl⟩⟩)
  have eb := model₀.map.projection.1.2 f₀ (e b) b₀ (eqf ▸ efb) fb₀
  obtain_dep ⟨D,Q,col,eD,eQ⟩ := cl_collapse_pull_l Z k sep e ei full iso
  have ηD : M.mem η (e D) := eD.symm ▸ (iso.function.bound_l bη).2
  obtain_dep ⟨β,bD,eβ⟩ := (full D η).mp ηD
  have read : Rd_entry_d b β Q := (rd b β Q).mpr (eb.symm ▸ eβ.symm ▸ eQ.symm ▸ bη)
  let ξ : Env W 1 := ⟨fun _ => β,fun _ => β⟩
  have ord' : M.IsOrdinal (e β) := eβ.symm ▸ ord
  have oβ : W.IsOrdinal β := (KP.ord0_sat_l k ξ .newest).mp
    ((delta0_image_l e ei full (KP.ord0_delta_l _) ξ).mpr
      ((KP.ord0_sat_l K (image_env_l e ξ) .newest).mpr ord'))
  obtain_dep ⟨m,inj⟩ := rows.2
  have gCount := co_injection_restrict_l k (fun g hg => ((pool g).mp hg).1) ((co_inj0_iff_l k).mp inj)
  have cCount := co_relation_image_bound_l k (nw.isOrdinal k) gCount (R := p)
    (fun B hB => ((model.map.range B).mp hB).imp fun f fB => ⟨model.map.projection.input_mem_of_pairMember fB,fB⟩)
    (fun _ _ _ _ _ _ => model.map.projection.1.2 _ _ _)
  obtain_dep ⟨g,gCount⟩ := co_relation_image_bound_l k (nw.isOrdinal k) cCount (R := Q) col.onto
    (fun _ _ _ _ _ _ => (fn0_function_l k col.function).1.2 _ _ _)
  have count := co_injection_restrict_l k (col.transitive β bD) gCount
  have classes x (hx : W.mem x X) : ∃ a, Cl_const0_d δ G p x a := by
    obtain_dep ⟨r,rX,rf,rr⟩ := cl_row_constant_native_l k rows theory hx
    have rG := (pool r).mpr ⟨rX,rf⟩
    obtain_dep ⟨a,_,ra⟩ := model.map.projection.2.2 r rG
    exact ⟨a,r,rG,ra,fun i hi => (rr i x).mpr ⟨hi,rfl⟩⟩
  obtain_dep ⟨j,inj,readJ⟩ := cl_constant_map_native_l k classes ultra model.map col
  obtain_dep ⟨o,_,ow⟩ := nw.1.1
  obtain_dep ⟨_,_,_,nd,_,_,_,_,union⟩ := rows.1
  obtain_dep ⟨Y,oy⟩ := (nd o).mp ow
  obtain_dep ⟨_,_,_,_,δY,_⟩ := rows.root_fields_l k oy
  have δX := (union δ).mpr ⟨o,ow,Y,oy,δY⟩
  have crit : Cl_const0_d δ G p δ b := ⟨f,model.map.projection.input_mem_of_pairMember fb,fb,
    fun i hi => (constant i δ).mpr ⟨hi,rfl⟩⟩
  have jβ := (readJ δ β).mpr ⟨δX,b,crit,read⟩
  have imConst {x a} (h : Cl_const0_d δ G p x a) : Cl_const0_d (e δ) (e G) (e p) (e x) (e a) := by
    obtain_dep ⟨f,fG,fa,read⟩ := h
    refine ⟨e f,mem.mpr fG,(rd f a p).mp fa,?_⟩
    intro i hi
    obtain ⟨t,tδ,rfl⟩ := (full δ i).mp hi
    exact (rd t x f).mp (read t tδ)
  obtain_dep ⟨j₀,a₀,F₀,N₀,J₀,H₀,successor,jfn,read₀,_,δβ,fix,aa₀,models,ideals,hd,legs,archives,trace⟩ := h.next_table_l CM wf hw zero ef
    imUltra imSub imNorm imAvoid imRel pool₀ imModel raw iso bη ηCount
  have edge {x y} (xy : Rd_entry_d x y j) : Rd_entry_d (e x) (e y) j₀ := by
    obtain_dep ⟨hx,a,c,ay⟩ := (readJ x y).mp xy
    have ha : Rd_entry_d (e a) (e y) q := eQ ▸ (rd a y Q).mp ay
    exact (read₀ (e x) (e y)).mpr ⟨mem.mpr hx,e a,imConst c,ha⟩
  have fixed n (nδ : W.mem n δ) : Rd_entry_d n n j := by
    obtain_dep ⟨y,_,ny⟩ := inj.1.2.2 n ((union n).mpr ⟨o,ow,Y,oy,
      (rows.root_fields_l k oy).elim fun _ ⟨_,h,_,_,_⟩ => h δ δY n nδ⟩)
    have eq := ei (jfn.1.1.2 (e n) (e y) (e n) (edge ny) (fix (e n) (mem.mpr nδ)))
    exact eq ▸ ny
  have seed A y (hA : W.MemberSubset A δ) (ay : Rd_entry_d A y j) : W.mem δ y ↔ W.mem A U :=
    mem.symm.trans ((trace (e A) (e y) ((image_subset_iff_l e ei full).mpr hA) (edge ay)).trans mem)
  obtain_dep ⟨N',J',a',nf,jf,aa,nRead,jRead⟩ := cl_common_row_columns_l k nw rows theory (fn0_of_function_l k inj.1)
  have align {S : W.Domain} {S₀ : M.Domain} (sf : Fn0_d ω D S) (tf : M.IsSetFunction I S₀)
      (td : M.IsDomainOf I (e ω) S₀) (keep : ∀ i Y, Rd_entry_d i Y S → Rd_entry_d (e i) (e Y) S₀) : e S = S₀ := by
    have rel := (fn0_function_l k sf).1.1
    have lifted := image_function_l (hEN := K.1) (hPN := KP.exists_pair K) e ei full (fn0_function_l k sf)
    apply lifted.1.1.eq_of_pairMember_iff K.1 tf.1
    intro i Y
    refine ⟨fun h => ?_,fun h => ?_⟩
    · obtain_dep ⟨j,y,jy,rfl,rfl⟩ := (image_entries_l e full rel i Y).mp h
      exact keep j y jy
    · obtain ⟨j,jw,rfl⟩ := (full ω i).mp ((td i).mpr ⟨Y,h⟩)
      obtain_dep ⟨y,_,jy⟩ := sf.2.1 j jw
      exact tf.2 (e j) (e y) Y (keep j y jy) h ▸ (rd j y S).mp jy
  have en := align nf successor.models.1 successor.models.2 (fun i A h => by
    obtain_dep ⟨Y,iy,ya⟩ := (nRead i A).mp h
    exact (models (e i) (e A)).mpr ⟨e Y,(rd i Y N).mp iy,edge ya⟩)
  have ej := align jf successor.ideals.1 successor.ideals.2 (fun i A h => by
    obtain_dep ⟨L,il,la⟩ := (jRead i A).mp h
    exact (ideals (e i) (e A)).mpr ⟨e L,(rd i L J).mp il,edge la⟩)
  have ea := jfn.1.1.2 (e a) (e a') a₀ (edge aa) aa₀
  refine_pack ⟨R,G,c,p,C,T,f,b,D,Q,β,j,rel,pool,model,fb,constant,col,read,oβ,count,⟨g,gCount⟩,
    inj,jβ,mem.mp (eβ.symm ▸ δβ),readJ,fixed,seed,⟨H,eβ.symm ▸ un,heights⟩,N',J',a',nf,jf,aa,nRead,jRead,
    F₀,eβ.symm ▸ eD.symm ▸ en.symm ▸ ej.symm ▸ ea.symm ▸ successor,(fun i s h => by
      obtain_dep ⟨r,rs,_⟩ := archives i s h
      exact eD.symm ▸ jfn.1.output_mem_of_pairMember rs),?_⟩
  intro i Y A c R d S iy ia left right
  have iw := (nd i).mpr ⟨Y,iy⟩
  have subY : W.MemberSubset Y X := fun x hx => (union x).mpr ⟨i,iw,Y,iy,hx⟩
  obtain ⟨g₀,ig⟩ := (hd.2 (e i)).mp (mem.mpr iw)
  obtain_dep ⟨map,readg⟩ := legs (e i) (e Y) (e A) g₀ (e c) (e R) (e d) (e S) ((rd i Y N).mp iy)
    (en ▸ (rd i A N').mp ia) ig (image_smem_l e ei full k K left) (image_smem_l e ei full k K right)
  obtain_dep ⟨g,cut⟩ := res0_exists_l k j Y D
  have restriction := res0_restriction_l k (fn0_of_function_l k inj.1) cut
  have fn := restriction.isSetFunctionFromTo inj.1 subY
  have fn' := image_function_l (hEN := K.1) (hPN := KP.exists_pair K) e ei full fn
  have eq : e g = g₀ := fn'.1.1.eq_of_pairMember_iff K.1 map.1.1.1.1 (fun x y => by
    constructor
    · intro xy
      obtain_dep ⟨s,t,st,rfl,rfl⟩ := (image_entries_l e full fn.1.1 x y).mp xy
      have h := (restriction.2 s t).mp st
      exact (readg (e s) (e t)).mpr ⟨mem.mpr h.1,edge h.2⟩
    · intro xy
      obtain ⟨s,sY,rfl⟩ := (full Y x).mp (map.1.1.input_mem_of_pairMember xy)
      obtain_dep ⟨t,_,st⟩ := fn.2.2 s sY
      have st₀ := (readg (e s) (e t)).mpr ⟨mem.mpr sY,edge ((restriction.2 s t).mp st).2⟩
      exact map.1.1.1.2 (e s) (e t) y st₀ xy ▸ (rd s t g).mp st)
  exact ⟨g,eq.symm ▸ map,restriction.2⟩

end YesMetaZFC.SetTheory.Pmax

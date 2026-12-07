import YesMetaZFC.SetTheory.Pmax.Closure.NativeLimitPrefix
import YesMetaZFC.SetTheory.Pmax.Closure.NativeLimitCone

section _merged_0_NativeConditionLimit
/-! # 原递归在非零极限处的实际逐列坍塌 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "W[" src "," R₀ "]" => smdl_structure_l I (R := R₀) (And.left (And.right (And.left src)))

/-- 阶段编号、配对编号和赋值图共用实际序数界。 -/
structure Cl_limit_scale_d {W : Structure.{u}} (k : W.Models KP) (ω κ α ν : W.Domain) : Prop where
  inside : W.MemberSubset α κ
  ordinal : W.IsOrdinal ν
  naturals : W.MemberSubset ω ν
  bound : W.MemberSubset ν κ
  stages : W.CardinalLessOrEqual (kp_pair_l k) α ν
  packing : ∃ A j, W.IsCartesianProduct (kp_pair_l k) A ν ν ∧ W.IsSetInjectionFromTo (kp_pair_l k) j A ν

/-- 真正低于临界点的前段用自然数编号。全长前段使用同一条件内的 κ 配对图。 -/
theorem cl_limit_scale_l {W : Structure.{u}} (hZF : M.Models ZF) (k : W.Models KP)
    (sep : Sep_schema_d W) (e : W.Domain → M.Domain) (ei : Function.Injective e)
    (full : ∀ a y, M.mem y (e a) ↔ ∃ x, W.mem x a ∧ e x = y)
    {ω κ α ν : W.Domain} (hw : W.IsOmega ω) (nw : M.IsOmega (e ω))
    (ht : W.IsHartogsNumber (kp_pair_l k) κ ω) (ord : W.IsOrdinal α)
    (extent : (ν = ω ∧ W.mem α κ) ∨ (ν = κ ∧ α = κ)) :
    Cl_limit_scale_d k ω κ α ν := by
  have wsub := ht.1.transitive ω (cl_omega_below_hartogs_l k hw ht)
  rcases extent with ⟨rfl,ha⟩ | ⟨rfl,rfl⟩
  · obtain_dep ⟨A,j,grid,pack⟩ := co_ad_nat_index_l hZF k sep e ei full hw nw
    exact_pack ⟨ht.1.transitive α ha,hw.isOrdinal k,fun _ h => h,wsub,(ht.2 α ord).mp ha,
      A,j,(oc_grid_read_l k.1 (KP.exists_pair k)).mp grid,pack⟩
  · obtain_dep ⟨A,j,grid,pack⟩ := co_ad_task_index_l hZF k sep e ei full hw nw ht
    obtain_dep ⟨g,gf,read⟩ := fn0_identity_l k α
    exact_pack ⟨fun _ h => h,ht.1,wsub,fun _ h => h,⟨g,fn0_function_l k gf,fun x y z xz yz =>
      ((read x z).mp xz).2.trans ((read y z).mp yz).2.symm⟩,
      A,j,(oc_grid_read_l k.1 (KP.exists_pair k)).mp grid,pack⟩

/-- 从原递归前段取并，对任意列在同一实际条件内构造规范商和坍塌。
    外部可迭代性只用于验证这份商，取值方程与原图的旧坐标同时保留。 -/
theorem Co_pmax_condition_d.tape_limit_columns_l {ω Ω z q : M.Domain} (P : Co_pmax_condition_d Z ω Ω z q)
    {ω₀ z₀ E S F α ν : W[P.src,P.R].Domain}
    (wω : ω₀.val = ω) (zz : z₀.val = z) (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (zero : ∀ x, ¬ M.mem x z) (hΩ : M.IsHartogsNumber I Ω ω) (chain : M.IsSetFunction I E.val)
    (roots : ∀ i p, Rd_entry_d i p E.val → Nonempty (Co_pmax_condition_d Z ω Ω z p))
    (lim : W[P.src,P.R].IsLimitOrdinal α) (scale : Cl_limit_scale_d P.kpD ω₀ P.k α ν)
    (tape : W[P.src,P.R].IsRecursiveSequence (kp_pair_l P.kpD) (Cl_tape_next_d P.kpD ω₀ P.k z₀ E S) F α) :
    ∃ T Qs Gs H As L U, Cl_stage_run_native_d P.kpD ω₀ P.k z₀ E α T Qs Gs H As L U ∧
      M.IsLimitOrdinal α.val ∧ M.mem α.val Ω ∧
      Cl_stage_run_d CM ω₀.val Ω z₀.val α.val T.val Qs.val Gs.val H.val As.val L.val E.val ∧
      (∀ i r s, Rd_entry_d i r F → ∀ (v : Fin 7 → W[P.src,P.R].Domain) (u : Fin 4 → W[P.src,P.R].Domain)
        (w : Fin 6 → W[P.src,P.R].Domain), Cl_tape_slots_d r s v u w →
        Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) T Qs Gs H As L ∧ Rd_entry_d i (u 1) U) ∧
      ∀ i Q G, Rd_entry_d i Q Qs → Rd_entry_d i G Gs →
        ∃ A p H₀ R c r C V X j b D, It_system_d α T Q G A p H₀ R ∧ Di_limit_d A p H₀ R r C V ∧
          Smdl_d (kp_pair_l P.kpD) c C V ∧ Wc_iso_d C V X j ∧ Cp0_d A C X r j b ∧
          W[P.src,P.R].IsSetFunction (kp_pair_l P.kpD) D ∧ W[P.src,P.R].IsDomainOf (kp_pair_l P.kpD) α D ∧
          (∀ t f, Rd_entry_d t f D ↔ W[P.src,P.R].mem t α ∧ It_project_d b t f) ∧
          W[P.src,P.R].CardinalLessOrEqual (kp_pair_l P.kpD) X ν ∧
          ∃ d B : W[P.src,P.R].Domain, Smem_d (kp_pair_l P.kpD) d X B ∧
            It_cone_d (kp_pair_l P.kpD) ω₀ α Q G d X B D ∧
            It_cone_d I ω₀.val α.val Q.val G.val d.val X.val B.val D.val := by
  let W := W[P.src,P.R]
  let e : W.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I P.src P.transitive
  have eq : ω₀ = P.w := Subtype.ext (wω.trans P.omega_eq.symm)
  have wo : W.IsOmega ω₀ := eq.symm ▸ P.omega
  have ht : W.IsHartogsNumber (kp_pair_l P.kpD) P.k ω₀ := eq.symm ▸ P.height
  have nw : M.IsOmega (e ω₀) := by simpa only [e,wω] using hw
  have hΩ₀ : M.IsHartogsNumber I Ω (e ω₀) := by simpa only [e,wω] using hΩ
  have zz₀ x : ¬ M.mem x (e z₀) := by simpa only [e,zz] using zero x
  have roots₀ : ∀ i p, Rd_entry_d i p (e E) → Nonempty (Co_pmax_condition_d Z (e ω₀) Ω (e z₀) p) :=
    fun i p ip => by simpa only [e,wω,zz] using roots i p ip
  have sep : Sep_schema_d W := Co_zf_core_d.separates_l P.circle.core
  obtain_dep ⟨B,_,power,_⟩ := P.circle.double_power
  have limκ := co_hartogs_omega_limit_l P.kpD wo ht
  have wκ := cl_omega_below_hartogs_l P.kpD wo ht
  have wsub := ht.1.transitive ω₀ wκ
  have uniform : Sc_uniform_schema_d W P.k := co_branch_uniform_l P.kpD limκ P.circle.branch
  obtain_dep ⟨Codes,codes⟩ := co_scode_circle_l Z P.kpD e ei full wo nw ht power sep
  obtain_dep ⟨Square,Pack,square,pack⟩ := scale.packing
  obtain_dep ⟨Sω,Jω,grid,packω⟩ := co_ad_nat_index_l Z P.kpD sep e ei full wo nw
  have squareω := (oc_grid_read_l P.kpD.1 (KP.exists_pair P.kpD)).mp grid
  have mem {a b} : M.mem (e a) (e b) ↔ W.mem a b := image_member_l e ei full
  have ordinal {a : W.Domain} (h : W.IsOrdinal a) : M.IsOrdinal (e a) :=
    image_ordinal_l e ei full P.kpD.1 (fun _ => KP.mem_minimal_exists_d K) h
  have κΩ : M.mem (e P.k) Ω := (hΩ₀.2 _ (ordinal ht.1)).mpr (by
    obtain_dep ⟨f,ff⟩ := P.count
    have ff₀ : M.IsSetInjectionFromTo I f P.D (e ω₀) := by simpa only [e,wω] using ff
    exact co_injection_restrict_l K (P.transitive _ P.k.property) ff₀)
  have upper := hΩ.1.transitive _ κΩ
  have αΩ : M.mem (e α) Ω := (hΩ₀.2 _ (ordinal lim.1)).mpr (by
    obtain_dep ⟨f,ff⟩ := P.count
    have ff₀ : M.IsSetInjectionFromTo I f P.D (e ω₀) := by simpa only [e,wω] using ff
    exact co_injection_restrict_l K (P.transitive _ α.property) ff₀)
  have lim' : M.IsLimitOrdinal (e α) := ⟨ordinal lim.1,
    (by obtain_dep ⟨a,ha⟩ := lim.2.1; exact ⟨e a,mem.mpr ha⟩),by
      intro t ht
      obtain ⟨t,ht₀,rfl⟩ := (full α t).mp ht
      obtain_dep ⟨s,hs,ts⟩ := lim.2.2 t ht₀
      exact ⟨e s,mem.mpr hs,mem.mpr ts⟩⟩
  obtain_dep ⟨T,Qs,Gs,H,As,L,U,run,keep⟩ := cl_tape_prefix_union_l P.kpD wo sep limκ P.circle.branch
    wsub scale.inside tape
  have v := cl_stage_run_native_view_l P.kpD run
  have h := cl_stage_run_image_l CM P.kpD e ei full wf wo nw sep limκ P.circle.branch
    wsub power upper roots₀ run
  obtain_dep ⟨C,⟨_,cd,cones⟩⟩ := h.toCl_stage_columns_d.cones_l CM wf nw zz₀ hΩ₀ lim' (.inr αΩ)
    h.linear h.heights.1 h.heights.2 h.small h.strict chain
  refine_pack ⟨T,Qs,Gs,H,As,L,U,run,lim',αΩ,h,keep,?_⟩
  intro i Q G iq ig
  have rd x y F := image_entry_iff_l e ei full (KP.exists_pair P.kpD) K.1 x y F
  have iq' := (rd i Q Qs).mp iq
  have ig' := (rd i G Gs).mp ig
  have d := v.diagram i Q G iq ig
  have d' := h.diagram (e i) (e Q) (e G) iq' ig'
  have chartCount (t c Y R : W.Domain) (tc : Rd_entry_d t c Q) (sm : Smdl_d (kp_pair_l P.kpD) c Y R) :=
    cl_native_chart_count_l P.kpD v iq ig tc sm
  obtain_dep ⟨A,p,H₀,R,c,r,C₀,V,s,l,m⟩ := cl_native_limit_raw_l Z P.kpD sep e ei full
    nw limκ P.circle.branch lim.2.1 d v.linear d'
  obtain_dep ⟨b,ib⟩ := (cd (e i)).mp ((h.models.2 (e i)).mpr ⟨e Q,iq'⟩)
  obtain_dep ⟨w,_,tr,sm,cone⟩ := cones (e i) b (e Q) (e G) ib iq' ig'
  obtain_dep ⟨X,j,col,eX,law⟩ := cl_native_limit_collapse_l Z P.kpD sep e ei full nw d' s l m tr sm cone
  obtain_dep ⟨b,comp⟩ := cp0_exists_l P.kpD l.projection col.function
  obtain_dep ⟨D,df,dd,project⟩ := cl_native_limit_projects_l P.kpD d s comp.1 scale.inside uniform
  change X.val = w 1 at eX
  have cone' : It_cone_d I ω₀.val α.val Q.val G.val (w 0) X.val (w 2) (w 3) := eX.symm ▸ cone
  have sm' : Smem_d I (w 0) X.val (w 2) := eX.symm ▸ sm
  have eD := cl_limit_projects_identify_l Z P.kpD e ei full d s.tags l.projection col.function comp cone' law df dd project
  have cone'' : It_cone_d I ω₀.val α.val Q.val G.val (w 0) X.val (w 2) D.val :=
    (show D.val = w 3 from eD).symm ▸ cone'
  obtain_dep ⟨V₀,trA,aV⟩ := cl_branch_transitive_cover_l P.kpD limκ P.circle.branch A
  obtain_dep ⟨_,qfn⟩ := d.family_kp_l P.kpD
  have size := cl_native_limit_count_l P.kpD scale.inside uniform scale.stages scale.naturals
    square pack trA aV s.tags qfn (fun t c tc => by
      obtain_dep ⟨Y,S,src⟩ := d.models t c tc
      exact ⟨Y,S,src.1,chartCount t c Y S tc src⟩)
  have xc := co_relation_image_bound_l P.kpD scale.ordinal size (R := b) (by
    intro y hy
    obtain_dep ⟨z,_,zy⟩ := col.onto y hy
    obtain_dep ⟨x,xz⟩ := (l.range z).mp (col.function.bound_l zy).1
    exact ⟨x,(l.projection.bound_l xz).1,(comp.entry_l l.projection col.function).mpr ⟨z,xz,zy⟩⟩)
    (fun x y z _ _ _ xy xz => (fn0_function_l P.kpD comp.1).1.2 x y z xy xz)
  obtain ⟨E₀,space⟩ := cl_indexed_space_l P.kpD square pack xc scale.naturals scale.bound power
  obtain_dep ⟨d₀,R₀,sm₀,ed,er,inside⟩ := cl_native_limit_cone_l Z P.kpD sep e ei full wf wo nw limκ
    P.circle.branch wsub codes (fun t c Y R tc ms =>
      cl_countable_space_l P.kpD squareω packω (chartCount t c Y R tc ms) wsub power) space sm' cone'' df dd
  have ambient : It_cone_d I ω₀.val α.val Q.val G.val d₀.val X.val R₀.val D.val := by
    change It_cone_d I (e ω₀) (e α) (e Q) (e G) (e d₀) (e X) (e R₀) (e D)
    rw [ed,er]
    exact cone''
  exact_pack ⟨A,p,H₀,R,c,r,C₀,V,X,j,b,D,s,l,m,col,comp,df,dd,project,xc,d₀,R₀,sm₀,inside,ambient⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_NativeConditionLimit

section _merged_1_NativeLimitTable
/-! # 条件内同时收集全部可数传递极限 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
private set_predicate Cl_native_cone_code_d / cl_native_cone_code_m (ω α Qs Gs ν i r) in M using K, K.1, (kp_pair_l K) :=
  ⟪∃ Q G, ∃ v : 4, rd_entry0_sat_l(i,Q,Qs) ∧ rd_entry0_sat_l(i,G,Gs) ∧
    rt_tuple_sat_l(v,r) ∧ Formula.satisfies_isTransitive_iff(v[1] ) ∧ Smem_d(v[0] ,v[1] ,v[2] ) ∧
    it_cone_kp_sat_l(ω,α,Q,G,v[0] ,v[1] ,v[2] ,v[3] ) ∧ ∃ f, co_inj0_sat_l(v[1] ,ν,f)⟫

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "W[" src "," R₀ "]" => smdl_structure_l I (R := R₀) (And.left (And.right (And.left src)))

/-- 把原递归的全部可数传递极限、完整初等腿和计数图收进同一工作条件内的一张实际表。 -/
theorem Co_pmax_condition_d.tape_limit_cones_l {ω Ω z q : M.Domain} (P : Co_pmax_condition_d Z ω Ω z q)
    {ω₀ z₀ E S F α ν : W[P.src,P.R].Domain}
    (wω : ω₀.val = ω) (zz : z₀.val = z) (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (zero : ∀ x, ¬ M.mem x z) (hΩ : M.IsHartogsNumber I Ω ω) (chain : M.IsSetFunction I E.val)
    (roots : ∀ i p, Rd_entry_d i p E.val → Nonempty (Co_pmax_condition_d Z ω Ω z p))
    (lim : W[P.src,P.R].IsLimitOrdinal α) (scale : Cl_limit_scale_d P.kpD ω₀ P.k α ν)
    (tape : W[P.src,P.R].IsRecursiveSequence (kp_pair_l P.kpD) (Cl_tape_next_d P.kpD ω₀ P.k z₀ E S) F α) :
    ∃ T Qs Gs H As L U C, Cl_stage_run_native_d P.kpD ω₀ P.k z₀ E α T Qs Gs H As L U ∧
      M.IsLimitOrdinal α.val ∧ M.mem α.val Ω ∧
      Cl_stage_run_d CM ω₀.val Ω z₀.val α.val T.val Qs.val Gs.val H.val As.val L.val E.val ∧
      (∀ i r s, Rd_entry_d i r F → ∀ (v : Fin 7 → W[P.src,P.R].Domain) (u : Fin 4 → W[P.src,P.R].Domain)
        (w : Fin 6 → W[P.src,P.R].Domain), Cl_tape_slots_d r s v u w →
        Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) T Qs Gs H As L ∧ Rd_entry_d i (u 1) U) ∧
      Cl_limit_cones_d P.kpD ω₀ α Qs Gs C ∧ Cl_limit_cones_d K ω₀.val α.val Qs.val Gs.val C.val ∧
      ∀ i r (v : Fin 4 → W[P.src,P.R].Domain), Rd_entry_d i r C → Rt_tuple_d v r →
        W[P.src,P.R].CardinalLessOrEqual (kp_pair_l P.kpD) (v 1) ν := by
  let W := W[P.src,P.R]
  let k := P.kpD
  let e : W.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I P.src P.transitive
  obtain_dep ⟨T,Qs,Gs,H,As,L,U,run,lim',αΩ,ambient,keep,columns⟩ :=
    P.tape_limit_columns_l CM wω zz wf hw zero hΩ chain roots lim scale tape
  have eq : ω₀ = P.w := Subtype.ext (wω.trans P.omega_eq.symm)
  have wo : W.IsOmega ω₀ := eq.symm ▸ P.omega
  have ht : W.IsHartogsNumber (kp_pair_l k) P.k ω₀ := eq.symm ▸ P.height
  have limκ := co_hartogs_omega_limit_l k wo ht
  have wκ := cl_omega_below_hartogs_l k wo ht
  have wsub := ht.1.transitive ω₀ wκ
  have nw : M.IsOmega (e ω₀) := by simpa only [e,wω] using hw
  have sep : Sep_schema_d W := Co_zf_core_d.separates_l P.circle.core
  obtain_dep ⟨B,_,power,_⟩ := P.circle.double_power
  obtain_dep ⟨A,j,grid,pack⟩ := co_ad_nat_index_l Z k sep e ei full wo nw
  have square := (oc_grid_read_l k.1 (KP.exists_pair k)).mp grid
  obtain_dep ⟨D,j₀,squareν,packν⟩ := scale.packing
  have view := cl_stage_run_native_view_l k run
  let φ : BinarySchema 5 := {
    code := closedₛ cl_native_cone_code_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest }
  let ρ : Env W 5 := ⟨fun i => [ω₀,α,Qs,Gs,ν].get i,fun _ => ω₀⟩
  have sat i r : φ.denote ρ i r ↔ Cl_native_cone_code_d k ω₀ α Qs Gs ν i r :=
    readₛ cl_native_cone_code_sat_l k ..
  obtain_dep ⟨C,_,cf,read⟩ := co_branch_uniform_l k limκ P.circle.branch φ ρ ω₀ (ht.1.transitive ω₀ wκ) (by
    intro i iw
    obtain_dep ⟨Q,iq⟩ := (view.models.2 i).mp iw
    obtain_dep ⟨G,ig⟩ := (view.arrows.2 i).mp iw
    obtain_dep ⟨_,_,_,_,_,_,_,_,X,_,_,D,_,_,_,col,_,_,_,_,⟨f,ff⟩,d,R,sm,cone,_⟩ := columns i Q G iq ig
    let v : Fin 4 → W.Domain := fun j => [d,X,R,D].get j
    obtain_dep ⟨r,tag⟩ := rt_tuple_exists_l k v
    exact ⟨r,(sat i r).mpr ⟨Q,G,v,iq,ig,tag,col.transitive,sm,cone,f,(co_inj0_iff_l k).mpr ff⟩⟩)
  have fn := fn0_function_l k cf
  have rows i r Q G (ir : Rd_entry_d i r C) (iq : Rd_entry_d i Q Qs) (ig : Rd_entry_d i G Gs) :
      ∃ v : Fin 4 → W.Domain, Rt_tuple_d v r ∧ W.TransitiveSet (v 1) ∧
        Smem_d (kp_pair_l k) (v 0) (v 1) (v 2) ∧
        It_cone_d (kp_pair_l k) ω₀ α Q G (v 0) (v 1) (v 2) (v 3) ∧
        W.CardinalLessOrEqual (kp_pair_l k) (v 1) ν := by
    obtain_dep ⟨Q₀,G₀,v,iq₀,ig₀,tag,tr,sm,cone,f,inj⟩ := (sat i r).mp (read i r ir)
    have eqQ := view.models.1.2 i Q₀ Q iq₀ iq
    have eqG := view.arrows.1.2 i G₀ G ig₀ ig
    exact_pack ⟨v,tag,tr,sm,eqQ ▸ eqG ▸ cone,f,(co_inj0_iff_l k).mp inj⟩
  have f := cl_fn_domain_image_l K k e ei full fn.1 fn.2.1
  refine_pack ⟨T,Qs,Gs,H,As,L,U,C,run,lim',αΩ,ambient,keep,⟨fn.1,fn.2.1,?_⟩,⟨f.1,f.2,?_⟩,?_⟩
  · intro i r Q G ir iq ig
    obtain_dep ⟨v,tag,tr,sm,cone,_⟩ := rows i r Q G ir iq ig
    exact ⟨v,tag,tr,sm,cone⟩
  · change ∀ i r Q G, Rd_entry_d i r (e C) → Rd_entry_d i Q (e Qs) → Rd_entry_d i G (e Gs) → _
    intro i r Q G ir iq ig
    obtain_dep ⟨i,r,ir₀,rfl,rfl⟩ := cl_image_entry_pull_l K k e ei full ir
    obtain_dep ⟨i',Q,iq₀,eqQ,rfl⟩ := cl_image_entry_pull_l K k e ei full iq
    obtain_dep ⟨i'',G,ig₀,eqG,rfl⟩ := cl_image_entry_pull_l K k e ei full ig
    have iq₀ : Rd_entry_d i Q Qs := ei eqQ ▸ iq₀
    have ig₀ : Rd_entry_d i G Gs := ei eqG ▸ ig₀
    obtain_dep ⟨v,tag,tr,sm,cone,count⟩ := rows i r Q G ir₀ iq₀ ig₀
    obtain_dep ⟨D,space⟩ := cl_indexed_space_l k squareν packν count scale.naturals scale.bound power
    have lift := cl_limit_cone_image_l Z k sep e ei full wf wo nw limκ P.circle.branch wsub
      (view.diagram i Q G iq₀ ig₀) (fun t c Y R tc ms =>
        cl_countable_space_l k square pack (cl_native_chart_count_l k view iq₀ ig₀ tc ms) wsub power) space cone
    exact ⟨fun j => e (v j),(cl_tuple_image_l K.1 k.1 e ei full).mp tag,
      image_transitive_l e full tr,image_smem_l e ei full k K sm,lift⟩
  · intro i r v ir tag
    obtain_dep ⟨Q,G,w,_,_,tw,_,_,_,f,inj⟩ := (sat i r).mp (read i r ir)
    exact (rt_tuple_inj_l tw tag) ▸ ⟨f,(co_inj0_iff_l k).mp inj⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_NativeLimitTable

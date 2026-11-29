import YesMetaZFC.SetTheory.Pmax.Closure.NativeLimitPrefix
import YesMetaZFC.SetTheory.Pmax.Closure.NativeLimitCone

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
  · obtain ⟨A,j,grid,pack⟩ := co_ad_nat_index_l hZF k sep e ei full hw nw
    exact ⟨ht.1.transitive α ha,hw.isOrdinal k,fun _ h => h,wsub,(ht.2 α ord).mp ha,
      A,j,(oc_grid_read_l k.1 (KP.exists_pair k)).mp grid,pack⟩
  · obtain ⟨A,j,grid,pack⟩ := co_ad_task_index_l hZF k sep e ei full hw nw ht
    obtain ⟨g,gf,read⟩ := fn0_identity_l k α
    exact ⟨fun _ h => h,ht.1,wsub,fun _ h => h,⟨g,fn0_function_l k gf,fun x y z xz yz =>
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
  obtain ⟨B,_,power,_⟩ := P.circle.double_power
  have limκ := co_hartogs_omega_limit_l P.kpD wo ht
  have wκ := cl_omega_below_hartogs_l P.kpD wo ht
  have wsub := ht.1.transitive ω₀ wκ
  have uniform : Sc_uniform_schema_d W P.k := co_branch_uniform_l P.kpD limκ P.circle.branch
  obtain ⟨Codes,codes⟩ := co_scode_circle_l Z P.kpD e ei full wo nw ht power sep
  obtain ⟨Square,Pack,square,pack⟩ := scale.packing
  obtain ⟨Sω,Jω,grid,packω⟩ := co_ad_nat_index_l Z P.kpD sep e ei full wo nw
  have squareω := (oc_grid_read_l P.kpD.1 (KP.exists_pair P.kpD)).mp grid
  have mem {a b} : M.mem (e a) (e b) ↔ W.mem a b := image_member_l e ei full
  have ordinal {a : W.Domain} (h : W.IsOrdinal a) : M.IsOrdinal (e a) :=
    image_ordinal_l e ei full P.kpD.1 (fun _ => KP.mem_minimal_exists_d K) h
  have κΩ : M.mem (e P.k) Ω := (hΩ₀.2 _ (ordinal ht.1)).mpr (by
    obtain ⟨f,ff⟩ := P.count
    have ff₀ : M.IsSetInjectionFromTo I f P.D (e ω₀) := by simpa only [e,wω] using ff
    exact co_injection_restrict_l K (P.transitive _ P.k.property) ff₀)
  have upper := hΩ.1.transitive _ κΩ
  have αΩ : M.mem (e α) Ω := (hΩ₀.2 _ (ordinal lim.1)).mpr (by
    obtain ⟨f,ff⟩ := P.count
    have ff₀ : M.IsSetInjectionFromTo I f P.D (e ω₀) := by simpa only [e,wω] using ff
    exact co_injection_restrict_l K (P.transitive _ α.property) ff₀)
  have lim' : M.IsLimitOrdinal (e α) := ⟨ordinal lim.1,
    (by obtain ⟨a,ha⟩ := lim.2.1; exact ⟨e a,mem.mpr ha⟩),by
      intro t ht
      obtain ⟨t,ht₀,rfl⟩ := (full α t).mp ht
      obtain ⟨s,hs,ts⟩ := lim.2.2 t ht₀
      exact ⟨e s,mem.mpr hs,mem.mpr ts⟩⟩
  obtain ⟨T,Qs,Gs,H,As,L,U,run,keep⟩ := cl_tape_prefix_union_l P.kpD wo sep limκ P.circle.branch
    wsub scale.inside tape
  have v := cl_stage_run_native_view_l P.kpD run
  have h := cl_stage_run_image_l CM P.kpD e ei full wf wo nw sep limκ P.circle.branch
    wsub power upper roots₀ run
  obtain ⟨C,⟨_,cd,cones⟩⟩ := h.toCl_stage_columns_d.cones_l CM wf nw zz₀ hΩ₀ lim' (.inr αΩ)
    h.linear h.heights.1 h.heights.2 h.small h.strict chain
  refine ⟨T,Qs,Gs,H,As,L,U,run,lim',αΩ,h,keep,?_⟩
  intro i Q G iq ig
  have rd x y F := image_entry_iff_l e ei full (KP.exists_pair P.kpD) K.1 x y F
  have iq' := (rd i Q Qs).mp iq
  have ig' := (rd i G Gs).mp ig
  have d := v.diagram i Q G iq ig
  have d' := h.diagram (e i) (e Q) (e G) iq' ig'
  have chartCount (t c Y R : W.Domain) (tc : Rd_entry_d t c Q) (sm : Smdl_d (kp_pair_l P.kpD) c Y R) :=
    cl_native_chart_count_l P.kpD v iq ig tc sm
  obtain ⟨A,p,H₀,R,c,r,C₀,V,s,l,m⟩ := cl_native_limit_raw_l Z P.kpD sep e ei full
    nw limκ P.circle.branch lim.2.1 d v.linear d'
  obtain ⟨b,ib⟩ := (cd (e i)).mp ((h.models.2 (e i)).mpr ⟨e Q,iq'⟩)
  obtain ⟨w,_,tr,sm,cone⟩ := cones (e i) b (e Q) (e G) ib iq' ig'
  obtain ⟨X,j,col,eX,law⟩ := cl_native_limit_collapse_l Z P.kpD sep e ei full nw d' s l m tr sm cone
  obtain ⟨b,comp⟩ := cp0_exists_l P.kpD l.projection col.function
  obtain ⟨D,df,dd,project⟩ := cl_native_limit_projects_l P.kpD d s comp.1 scale.inside uniform
  change X.val = w 1 at eX
  have cone' : It_cone_d I ω₀.val α.val Q.val G.val (w 0) X.val (w 2) (w 3) := eX.symm ▸ cone
  have sm' : Smem_d I (w 0) X.val (w 2) := eX.symm ▸ sm
  have eD := cl_limit_projects_identify_l Z P.kpD e ei full d s.tags l.projection col.function comp cone' law df dd project
  have cone'' : It_cone_d I ω₀.val α.val Q.val G.val (w 0) X.val (w 2) D.val :=
    (show D.val = w 3 from eD).symm ▸ cone'
  obtain ⟨V₀,trA,aV⟩ := cl_branch_transitive_cover_l P.kpD limκ P.circle.branch A
  obtain ⟨_,qfn⟩ := d.family_kp_l P.kpD
  have size := cl_native_limit_count_l P.kpD scale.inside uniform scale.stages scale.naturals
    square pack trA aV s.tags qfn (fun t c tc => by
      obtain ⟨Y,S,src⟩ := d.models t c tc
      exact ⟨Y,S,src.1,chartCount t c Y S tc src⟩)
  have xc := co_relation_image_bound_l P.kpD scale.ordinal size (R := b) (by
    intro y hy
    obtain ⟨z,_,zy⟩ := col.onto y hy
    obtain ⟨x,xz⟩ := (l.range z).mp (col.function.bound_l zy).1
    exact ⟨x,(l.projection.bound_l xz).1,(comp.entry_l l.projection col.function).mpr ⟨z,xz,zy⟩⟩)
    (fun x y z _ _ _ xy xz => (fn0_function_l P.kpD comp.1).1.2 x y z xy xz)
  obtain ⟨E₀,space⟩ := cl_indexed_space_l P.kpD square pack xc scale.naturals scale.bound power
  obtain ⟨d₀,R₀,sm₀,ed,er,inside⟩ := cl_native_limit_cone_l Z P.kpD sep e ei full wf wo nw limκ
    P.circle.branch wsub codes (fun t c Y R tc ms =>
      cl_countable_space_l P.kpD squareω packω (chartCount t c Y R tc ms) wsub power) space sm' cone'' df dd
  have ambient : It_cone_d I ω₀.val α.val Q.val G.val d₀.val X.val R₀.val D.val := by
    change It_cone_d I (e ω₀) (e α) (e Q) (e G) (e d₀) (e X) (e R₀) (e D)
    rw [ed,er]
    exact cone''
  exact ⟨A,p,H₀,R,c,r,C₀,V,X,j,b,D,s,l,m,col,comp,df,dd,project,xc,d₀,R₀,sm₀,inside,ambient⟩

end YesMetaZFC.SetTheory.Pmax

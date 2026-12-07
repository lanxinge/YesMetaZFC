import YesMetaZFC.SetTheory.Pmax.Closure.ArchiveEndpoint
import YesMetaZFC.SetTheory.Pmax.Closure.ConstantSection

/-! # 搬运到实际同时后继行中的旧迭代档案 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 沿常值图搬运实际档案及其前段计数。严格早期各行均可坍塌，末载体恰为较早商行。 -/
theorem Cl_limit_row_table_d.successor_archive_l
    {ω Ω z δ a E F N J X U R G c P C T D k b B i j Y W L V Y' W' : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (ef : M.IsSetFunction I E) (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (u : Sf_ultra_d X δ U) (rel : Rd_fun_d .mem X X X R)
    (inSource : M.MemberSubset U X) (norm : Cl_normal_d X δ U)
    (avoid : ∀ A, M.mem A V → ¬ M.mem A U)
    (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f) (model : Rp_model_d I δ X U R c G P C T)
    (raw : Cl_raw_row_table_d CM ω δ N C T P G D k b B)
    (well : WellFounded (fun x y : {x // M.mem x B} => Rd_entry_d x.val y.val T))
    (ij : M.mem i j) (iy : Rd_entry_d i Y N) (il : Rd_entry_d i L J)
    (jw : Rd_entry_d j W N) (jv : Rd_entry_d j V J) (iy' : Rd_entry_d i Y' D) (jw' : Rd_entry_d j W' D) :
    let S := smdl_structure_l I (R := T) (show ∃ x, M.mem x W' from ⟨b,(raw.critical j W' jw').2.1⟩)
    ∃ p r, ∃ root : Co_pmax_condition_d Z ω Ω z p, ∃ v : Fin 19 → M.Domain, ∃ w : Fin 19 → S.Domain,
      Rd_entry_d i p E ∧ Kh_counted_in_d W ω p ∧ M.mem r W ∧ Rt_tuple_d v r ∧ Cl_limit_record_d ω z δ a p v ∧
      (∀ l, ∃ f, M.mem f G ∧ Rd_entry_d f (w l).val P ∧
        ∀ n y, Rd_entry_d n y f ↔ M.mem n δ ∧ y = v l) ∧
      S.Models KP ∧ Co_strength_check0_d w ∧ (w 10).val = b ∧ S.mem (w 6) (w 10) ∧ S.IsLimitOrdinal (w 10) ∧
      (∀ x, M.mem x Y' ↔ M.mem x W' ∧ Rd_entry_d x (w 12).val T) ∧
      (∃ A Q, Co_member0_d (w 9) A Q ∧
        ∃ D₀ e, (∀ x, M.mem x D₀ ↔ M.mem x W' ∧ Rd_entry_d x A.val T) ∧ Wc_iso_d D₀ T root.D e ∧
          Rd_entry_d (w 7).val root.k.val e ∧ Rd_entry_d (w 8).val root.J.val e ∧
          ∀ x y, Rd_entry_d x y e ↔ M.mem x D₀ ∧ M.mem y root.D ∧
            ∃ f, Rd_entry_d f x P ∧ ∀ s, M.mem s δ → Rd_entry_d s y f) ∧
      ∃ wω : S.Domain, S.IsOmega wω ∧ Co_history_counted0_d (w 0) (w 3) wω (w 10) ∧
        ∃ H H₀ ε, Cl_hc_core_d Z ⟨b,(raw.critical j W' jw').2.1⟩ wω H H₀ ε ∧
        (∃ D₀ V e, Cl_prefix_scope_d Z (B := B) ⟨b,(raw.critical j W' jw').2.1⟩ w D₀ V e ∧
          Rd_entry_d (w 6).val z e ∧ Rd_entry_d (w 9).val root.c e ∧
          Rd_entry_d (w 7).val root.k.val e ∧ Rd_entry_d (w 8).val root.J.val e ∧
          Cl_first_step_d Z ⟨b,(raw.critical j W' jw').2.1⟩ w e ω root.c root.D root.R root.k.val root.J.val ∧
          Cl_terminal_cover_d Z ⟨b,(raw.critical j W' jw').2.1⟩ w e Y') ∧
        ∀ t, S.mem t (w 10) → ∃ q A Q, Rd_entry_d t q (w 3) ∧ Co_member0_d q A Q ∧
          ∃ D₀ Z₀ e, (∀ x, M.mem x D₀ ↔ M.mem x W' ∧ Rd_entry_d x A.val T) ∧
            Cl_initial_d D₀ W' T ∧ Wc_iso_d D₀ T Z₀ e ∧
            ∀ x y, Rd_entry_d x y e → Rd_entry_d x y ε := by
  obtain_dep ⟨_,_,_,p,r,v,ip,hc,rW,tuple,cert,vy,_⟩ := h.link ij iy il jw jv
  obtain_dep ⟨p',root,_,_,ip',_,_,_,_,_⟩ := h.row i Y L iy il
  have eq := ef.2 i p' p ip' ip
  subst p'
  obtain_dep ⟨d,A,Q,work,sep,ωW,nw,height⟩ := h.theory j W V jw jv
  obtain_dep ⟨g,y,gy,yW',gc,carrier⟩ := raw.member_row i j Y Y' W' ij iy iy' jw'
  obtain_dep ⟨kb,bW',bInit,bRead⟩ := raw.critical j W' jw'
  let ne : ∃ x, M.mem x W' := ⟨b,bW'⟩
  let S := smdl_structure_l I (R := T) ne
  let M₀ := smdl_structure_l I (R := A) work.model.1.2.1
  have jω := (h.models.2 j).mpr ⟨W,jw⟩
  obtain_dep ⟨l,s,lω⟩ := hw.1.2 j jω
  obtain_dep ⟨H,lh⟩ := (h.models.2 l).mp lω
  obtain ⟨K₁,lk⟩ := (h.ideals.2 l).mp lω
  have wX := (h.union W).mpr ⟨l,lω,H,lh,(h.link s.predecessor_mem jw jv lh lk).1⟩
  have dX := (h.union δ).mpr ⟨j,jω,W,jw,work.kappa_mem⟩
  have cover := cl_work_cover_chain_l CM hw h
  obtain_dep ⟨initial,row⟩ := raw.read j W W' jw jw'
  have owned := Rt_tuple_d.members_l tuple work.transitive rW
  let a : Fin 19 → M₀.Domain := fun i => ⟨v i,owned i⟩
  obtain_dep ⟨f,classes⟩ := Classical.axiomOfChoice (fun i =>
    cl_common_constant_class_l Z hw cover wX dX (a i).property pool model.map)
  obtain_dep ⟨t,images⟩ := Classical.axiomOfChoice classes
  let w : Fin 19 → S.Domain := fun i => ⟨t i,(row (t i)).mpr ⟨f i,(images i).1,(images i).2.1,(images i).2.2.1⟩⟩
  let ρ : Env M₀ 19 := ⟨a,fun _ => a 0⟩
  let η : Env S 19 := ⟨w,fun _ => w 0⟩
  let ζ : Fin 19 → Term 19 := .bound
  obtain_dep ⟨kp',wω,⟨g₀,g₀G,g₀w,g₀c⟩,nω,collapse⟩ := h.successor_hc_l CM wf hw u rel pool model raw well jw jw'
  have read : Formula.satisfies (image_env_l (Subtype.val : M₀.Domain → M.Domain) ρ) (co_strength_check0_m ζ) ↔
      Co_strength_check0_d v := co_strength_check0_sat_l K ..
  have source := read.mpr cert.1
  have native := (smem_delta_image_l I work.model work.transitive (co_strength_check0_delta_l ζ) ρ).mpr source
  have move (φ : Formula 1 19) (cl : φ.FreeClosed) :=
    cl_common_constant_truth_l Z hw cover work.model work.transitive wX dX u rel pool model row ne φ cl ρ η f
    (fun i => (images i).1) (fun i => (images i).2.1) (fun i => (images i).2.2.1)
    (fun i n nd => ((images i).2.2.2 n (v i)).mpr ⟨nd,rfl⟩)
  have moved := (move (co_strength_check0_m ζ) (co_strength_check0_m_freeClosed _ (fun _ => rfl))).mp native
  have hv : v 10 = δ := cert.2.2.1
  have compare {g s a : M.Domain} {i : Fin 19} (eq : v i = a) (gs : Rd_entry_d g s P)
      (gc : ∀ n y, Rd_entry_d n y g ↔ M.mem n δ ∧ y = a) : (w i).val = s := by
    have gf := model.map.functions g (model.map.projection.input_mem_of_pairMember gs)
    have ff := model.map.functions (f i) (images i).1
    have e := rs_const_unique_l Z.1 ff gf
      (fun n nd => ((images i).2.2.2 n a).mpr ⟨nd,eq.symm⟩) (fun n nd => (gc n a).mpr ⟨nd,rfl⟩)
    exact model.map.projection.1.2 _ _ _ (images i).2.2.1 (e.symm ▸ gs)
  have wδ := compare hv kb raw.critical_const
  have wt := compare vy gy gc
  have zd := work.limit.1.empty_mem_of_nonempty K work.limit.2.1 zero
  have zδ : M.mem (v 6) (v 10) := (cert.2.1 : v 6 = z).symm ▸ hv.symm ▸ zd
  have start : S.mem (w 6) (w 10) :=
    (Formula.satisfies_mem_iff ..).mp ((move (.mem (.bound 6) (.bound 10)) ⟨rfl,rfl⟩).mp
      ((Formula.satisfies_mem_iff ..).mpr ((smem_member_l I work.model.1 work.model.2 (a 6) (a 10)).mpr zδ)))
  have empty : ∀ t, ¬ S.mem t (w 6) :=
    (Formula.satisfies_isEmpty_iff η (.bound 6)).mp
      ((move (Formula.isEmpty (.bound 6)) (Formula.isEmpty_freeClosed _ rfl)).mp
        ((Formula.satisfies_isEmpty_iff ρ (.bound 6)).mpr fun t h =>
          zero t.val ((cert.2.1 : v 6 = z) ▸ (smem_member_l I work.model.1 work.model.2 t (a 6)).mp h)))
  have lim : S.IsLimitOrdinal (w 10) := by
    have v10 : a 10 = ⟨δ,work.kappa_mem⟩ := Subtype.ext hv
    have h₀ : M₀.IsLimitOrdinal (a 10) := v10.symm ▸ co_hartogs_omega_limit_l work.kp nw height
    exact (KP.limit0_sat_l kp' η (.bound 10)).mp
      ((move (KP.limit0_m (.bound 10)) (KP.limit0_m_freeClosed _ rfl)).mp ((KP.limit0_sat_l work.kp ρ (.bound 10)).mpr h₀))
  have checked := (co_strength_check0_sat_l kp' η ζ).mp moved
  obtain_dep ⟨H,H₀,ε,core⟩ := cl_hc_core_l Z ne kp'.1 wω collapse
  have g₀W : Fn0_d δ W g₀ :=
    (model.map.functions g₀ g₀G).retarget_l (fun n y ny => ((g₀c n y).mp ny).2.symm ▸ ωW)
  obtain_dep ⟨_,counts⟩ := cl_archive_early_count_l Z wf hw zero root cert work owned hc work.kappa_mem ωW sep nw height
  let ρc : Env M₀ 4 := ⟨fun i => [a 0,a 3,⟨ω,ωW⟩,a 10].get i,fun _ => a 0⟩
  let ηc : Env S 4 := ⟨fun i => [w 0,w 3,wω,w 10].get i,fun _ => w 0⟩
  let m : Fin 4 → M.Domain := fun i => [f 0,f 3,g₀,f 10].get i
  have readAt l n (nd : M.mem n δ) : Rd_entry_d n (ρc.bound l).val (m l) :=
    Fin.cases ((images 0).2.2.2 n _ |>.mpr ⟨nd,rfl⟩)
      (Fin.cases ((images 3).2.2.2 n _ |>.mpr ⟨nd,rfl⟩)
        (Fin.cases ((g₀c n ω).mpr ⟨nd,rfl⟩)
          (Fin.cases ((images 10).2.2.2 n _ |>.mpr ⟨nd,rfl⟩) (fun i => i.elim0)))) l
  let φ := co_history_counted0_m (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)
  have nativeCount : Co_history_counted0_d (a 0) (a 3) ⟨ω,ωW⟩ (a 10) := by
    have eqδ : a 10 = ⟨δ,work.kappa_mem⟩ := Subtype.ext hv
    exact eqδ.symm ▸ counts
  have movedCount := (cl_common_constant_truth_l Z hw cover work.model work.transitive wX dX u rel pool model row ne
    φ (co_history_counted0_m_freeClosed _ _ _ _ rfl rfl rfl rfl) ρc ηc m
    (Fin.cases (images 0).1 (Fin.cases (images 3).1 (Fin.cases g₀G (Fin.cases (images 10).1 (fun i => i.elim0)))))
    (Fin.cases (images 0).2.1 (Fin.cases (images 3).2.1 (Fin.cases g₀W (Fin.cases (images 10).2.1 (fun i => i.elim0)))))
    (Fin.cases (images 0).2.2.1 (Fin.cases (images 3).2.2.1 (Fin.cases g₀w (Fin.cases (images 10).2.2.1 (fun i => i.elim0)))))
    readAt).mp ((co_history_counted0_sat_l work.kp.1 ρc (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr nativeCount)
  have counted : Co_history_counted0_d (w 0) (w 3) wω (w 10) :=
    (co_history_counted0_sat_l kp'.1 ηc (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp movedCount
  have scope := cl_prefix_scope_l Z ne w kp' wω core checked counted bInit
    (cl_wf_rel_of_well_l well) (fun t => ⟨fun ht => (bRead t.val).mpr ⟨t.property,wδ ▸ ht⟩,
      fun ht => show Rd_entry_d t.val (w 10).val T from wδ.symm ▸ ((bRead t.val).mp ht).2⟩)
  have rootSection : ∃ A Q, Co_member0_d (w 9) A Q ∧
      ∃ D₀ e, (∀ x, M.mem x D₀ ↔ M.mem x W' ∧ Rd_entry_d x A.val T) ∧ Wc_iso_d D₀ T root.D e ∧
        Rd_entry_d (w 7).val root.k.val e ∧ Rd_entry_d (w 8).val root.J.val e ∧
        ∀ x y, Rd_entry_d x y e ↔ M.mem x D₀ ∧ M.mem y root.D ∧
          ∃ f, Rd_entry_d f x P ∧ ∀ s, M.mem s δ → Rd_entry_d s y f := by
    obtain_dep ⟨_,_,_,_,_,Xr,Sr,code,chart,ht⟩ := cert
    have slots := rt_tuple_inj_l code root.code
    have car : Xr = root.D := congrFun slots 0
    have hJ : v 8 = root.J.val := congrFun slots 1
    obtain_dep ⟨_,src⟩ := (co_member0_iff_l K).mp chart
    have eq9 : v 9 = root.c := (smem_unique_l I Z.1 (car ▸ src) root.src).1
    have hk : v 7 = root.k.val := cl_upper_height_unique_l Z (car ▸ ht) (cl_condition_height_l Z root)
    have crW : M.mem root.c W := eq9 ▸ owned 9
    obtain_dep ⟨xW,rW⟩ := root.src.1.1.mem_l M work.transitive crW
    obtain_dep ⟨gx,x,gxG,gxW,gxp,gxc⟩ := cl_common_constant_class_l Z hw cover wX dX xW pool model.map
    obtain_dep ⟨gr,r,grG,grW,grp,grc⟩ := cl_common_constant_class_l Z hw cover wX dX rW pool model.map
    let X₀ : S.Domain := ⟨x,(row x).mpr ⟨gx,gxG,gxW,gxp⟩⟩
    let R₀ : S.Domain := ⟨r,(row r).mpr ⟨gr,grG,grW,grp⟩⟩
    let ρr : Env M₀ 3 := ⟨fun i => [a 9,⟨root.D,xW⟩,⟨root.R,rW⟩].get i,fun _ => a 9⟩
    let ηr : Env S 3 := ⟨fun i => [w 9,X₀,R₀].get i,fun _ => w 9⟩
    let m : Fin 3 → M.Domain := fun i => [f 9,gx,gr].get i
    let φ := co_member0_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
    have cert₀ : Co_member0_d (v 9) root.D root.R :=
      (co_member0_iff_l K).mpr ⟨root.transitive,eq9.symm ▸ root.src⟩
    have ambient : Formula.satisfies (image_env_l (Subtype.val : M₀.Domain → M.Domain) ρr) φ :=
      (co_member0_sat_l K.1 _ (.bound 0) (.bound 1) (.bound 2)).mpr cert₀
    have native := (smem_delta_image_l I work.model work.transitive (co_member0_delta_l ..) ρr).mpr ambient
    have ct l s (sd : M.mem s δ) : Rd_entry_d s (ρr.bound l).val (m l) := Fin.cases
      (((images 9).2.2.2 s _).mpr ⟨sd,rfl⟩) (Fin.cases ((gxc s _).mpr ⟨sd,rfl⟩)
        (Fin.cases ((grc s _).mpr ⟨sd,rfl⟩) (fun i => i.elim0))) l
    have moved := (cl_common_constant_truth_l Z hw cover work.model work.transitive wX dX u rel pool model row ne
      φ (co_member0_m_freeClosed _ _ _ rfl rfl rfl) ρr ηr m
      (Fin.cases (images 9).1 (Fin.cases gxG (Fin.cases grG (fun i => i.elim0))))
      (Fin.cases (images 9).2.1 (Fin.cases gxW (Fin.cases grW (fun i => i.elim0))))
      (Fin.cases (images 9).2.2.1 (Fin.cases gxp (Fin.cases grp (fun i => i.elim0))))
      ct).mp native
    have sub : M.MemberSubset W X := fun t ht => (h.union t).mpr ⟨j,jω,W,jw,ht⟩
    obtain ⟨ωδ,tail⟩ := cl_work_omega_tail_l Z hw work ωW nw height sub u avoid
    obtain_dep ⟨e,eW,count⟩ := co_hc_root_count_l Z root work.model work.transitive work.kp ωW hc
    obtain_dep ⟨D₀,E₀,rd,iso,ce⟩ := cl_constant_section_l Z hw cover u.base u.proper inSource norm tail
      work.limit.1 ωδ rel dX (sub root.D xW) (sub e eW) count root.transitive pool model gxp gxc
    have values {l : Fin 19} {y : M.Domain} (eq : v l = y) (hy : M.mem y root.D) : Rd_entry_d (w l).val y E₀ := by
      obtain_dep ⟨p,_,py⟩ := iso.onto y hy
      obtain_dep ⟨_,_,g,gp,constant⟩ := (ce p y).mp py
      have s := (rp_kernel_l I Z.1 u.base model.map (images l).2.2.1 gp).mpr
        ⟨δ,u.base.top,fun n nd =>
          ⟨y,sub y (work.transitive root.D xW y hy),((images l).2.2.2 n y).mpr ⟨nd,eq.symm⟩,constant n nd⟩⟩
      exact (show Rd_entry_d (t l) y E₀ from s.symm ▸ py)
    refine_pack ⟨X₀,R₀,(co_member0_sat_l kp'.1 ηr (.bound 0) (.bound 1) (.bound 2)).mp moved,D₀,E₀,?_,iso,
      values hk root.k.property,values hJ root.J.property,ce⟩
    intro y
    apply (rd y).trans
    constructor
    · rintro ⟨yc,yx⟩
      have yW' := initial.2 x X₀.property y yc yx
      exact ⟨yW',yx⟩
    · rintro ⟨yw,yx⟩
      exact ⟨initial.1 y yw,yx⟩
  have decoded : ∃ D₀ V e, Cl_prefix_scope_d Z (B := B) ne w D₀ V e ∧
      Rd_entry_d (w 6).val z e ∧ Rd_entry_d (w 9).val root.c e ∧
      Rd_entry_d (w 7).val root.k.val e ∧ Rd_entry_d (w 8).val root.J.val e ∧
      Cl_first_step_d Z ne w e ω root.c root.D root.R root.k.val root.J.val ∧
      Cl_terminal_cover_d Z ne w e Y' := by
    obtain_dep ⟨A,Q,chart,D₀,e₀,rd,old,ke,Je,_⟩ := rootSection
    obtain_dep ⟨F,V,e,scope⟩ := scope
    have first : Rd_entry_d (w 6) (w 9) (w 3) := checked.2.2.1
    have init : Cl_initial_d D₀ W' T := ⟨fun x hx => ((rd x).mp hx).1,fun x hx y yw yx => by
      obtain_dep ⟨xW,xa⟩ := (rd x).mp hx
      exact (rd y).mpr ⟨yw,chart.2.1 ⟨x,xW⟩ xa ⟨y,yw⟩ yx⟩⟩
    have aF := (scope.chart (w 6) (w 9) A Q start first chart).2.1
    obtain_dep ⟨aE,keep⟩ := cl_collapse_section_l Z ne scope.initial scope.iso init old A aF rd
    obtain_dep ⟨d,A',R',de,ae,_,_,sm,_⟩ := scope.chart_read_l Z kp' start first chart
    have eq := (fn0_function_l K scope.iso.function).1.2 A.val A' root.D ae aE
    have ec := (smem_unique_l I Z.1 (eq ▸ sm) root.src).1
    have zB := (bRead (w 6).val).mpr ⟨(w 6).property,wδ ▸ start⟩
    obtain_dep ⟨z',_,ze⟩ := scope.iso.function.2.1 (w 6).val (scope.critical _ zB)
    have eqz : z' = z := Z.1.eq_of_same_members z' z (fun y => iff_of_false (fun hy => by
      obtain_dep ⟨t,ht,_⟩ := (cl_collapse_members_l Z ne scope.initial scope.iso ze y).mp hy
      exact empty t ht) (zero y))
    obtain_dep ⟨_,oldRow⟩ := root.row_l Z wf hw
    have ce : Rd_entry_d (w 9).val root.c e := ec ▸ de
    have ke' := keep _ _ ke
    have je' := keep _ _ Je
    exact_pack ⟨F,V,e,scope,eqz ▸ ze,ce,ke',je',scope.first_l Z kp' hw checked start lim oldRow chart ce ke' je',
      scope.terminal_cover_l Z kp' checked lim (wt.symm ▸ carrier)⟩
  refine_pack ⟨p,r,root,v,w,ip,hc,rW,tuple,cert,fun l => ⟨f l,(images l).1,(images l).2.2.1,(images l).2.2.2⟩,
    kp',checked,wδ,start,lim,wt.symm ▸ carrier,rootSection,wω,nω,counted,H,H₀,ε,core,decoded,?_⟩
  intro t ht
  have hs := checked.2.1
  have fn := checked.1.1.2.1
  have ta := (hs t).mpr (.inl ht)
  obtain_dep ⟨q,qB,tq⟩ := fn.2.1 t ta
  obtain_dep ⟨A,_,Q,_,chart,_⟩ := checked.1.2.1 t ta q qB tq
  obtain_dep ⟨tr,sm⟩ := (co_member0_iff_l kp').mp chart
  obtain_dep ⟨f,hf⟩ := counted.read_l kp' fn ht tq sm.1.1
  obtain_dep ⟨D₀,Z₀,e,rd,initial,iso⟩ := collapse A tr ⟨f,hf⟩
  have sub : M.MemberSubset D₀ H := fun x hx => by
    obtain_dep ⟨xW',xa⟩ := (rd x).mp hx
    exact (core.read x).mpr ⟨xW',A,xa,tr,f,hf⟩
  exact_pack ⟨q,A,Q,tq,chart,D₀,Z₀,e,rd,initial,iso,core.keeps D₀ Z₀ e initial sub iso⟩

end YesMetaZFC.SetTheory.Pmax

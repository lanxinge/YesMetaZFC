import YesMetaZFC.SetTheory.Pmax.Closure.NativeLimitLegs
import YesMetaZFC.SetTheory.Pmax.Closure.NativeNextArchive
import YesMetaZFC.SetTheory.Pmax.Closure.InitialRowNative
import YesMetaZFC.SetTheory.Pmax.Closure.NativeSuccessorLegs
import YesMetaZFC.SetTheory.Pmax.Closure.CountableUnion

/-! # 从同一张共同腿图恢复条件内的完整极限行表 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "W[" src "," R₀ "]" => smdl_structure_l I (R := R₀) (And.left (And.right (And.left src)))

/-- 同一共同入腿在旧行表上的定义域与逐列理想运输。 -/
noncomputable def Cl_native_limit_move_d {M : Structure.{u}} (k : M.Models KP)
    (ω z E Qs H As J' V D : M.Domain) : Prop :=
  ∀ t j δ a F N J X, Rd_entry_d t j D → Cl_countable_rows_native_d k ω z δ a E F N J X →
    Rd_entry_d t δ H → Rd_entry_d t a As →
    (∀ i Q, Rd_entry_d i Q Qs → ∃ c Y R, Rd_entry_d i Y N ∧ Rd_entry_d t c Q ∧ Smem_d (kp_pair_l k) c Y R) →
    Fn0_d X V j ∧ ∀ i U U', Rd_entry_d i U J → Rd_entry_d i U' J' → Rd_entry_d U U' j

/-- 用同一批实际极限列和共同入腿恢复参数、临界点、模型及理想列。
    普通档案逐行取自晚行。自然数编号时另外返回可数行表。 -/
theorem Co_pmax_condition_d.tape_limit_rows_l {ω Ω z q : M.Domain} (P : Co_pmax_condition_d Z ω Ω z q)
    {ω₀ z₀ E S F α ν : W[P.src,P.R].Domain}
    (wω : ω₀.val = ω) (zz : z₀.val = z) (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (zero : ∀ x, ¬ M.mem x z) (hΩ : M.IsHartogsNumber I Ω ω) (chain : M.IsSetFunction I E.val)
    (roots : ∀ i p, Rd_entry_d i p E.val → Nonempty (Co_pmax_condition_d Z ω Ω z p))
    (lim : W[P.src,P.R].IsLimitOrdinal α) (scale : Cl_limit_scale_d P.kpD ω₀ P.k α ν)
    (tape : W[P.src,P.R].IsRecursiveSequence (kp_pair_l P.kpD) (Cl_tape_next_d P.kpD ω₀ P.k z₀ E S) F α) :
    ∃ T Qs Gs H As L U C D β b F' N' J' V,
      Cl_stage_run_native_d P.kpD ω₀ P.k z₀ E α T Qs Gs H As L U ∧
      (∀ i r s, Rd_entry_d i r F → ∀ (v : Fin 7 → W[P.src,P.R].Domain) (u : Fin 4 → W[P.src,P.R].Domain)
        (w : Fin 6 → W[P.src,P.R].Domain), Cl_tape_slots_d r s v u w →
        Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) T Qs Gs H As L ∧ Rd_entry_d i (u 1) U) ∧
      Cl_stage_run_d CM ω₀.val Ω z₀.val α.val T.val Qs.val Gs.val H.val As.val L.val E.val ∧
      Cl_limit_cones_d P.kpD ω₀ α Qs Gs C ∧
      Cl_limit_cones_d K ω₀.val α.val Qs.val Gs.val C.val ∧ Cl_limit_legs_d K α.val C.val D.val ∧
      Cl_row_core_d CM ω₀.val Ω z₀.val β.val b.val E.val F'.val N'.val J'.val V.val ∧
      (ν = ω₀ → Cl_countable_rows_native_d P.kpD ω₀ z₀ β b E F' N' J' V ∧ W[P.src,P.R].mem β P.k) ∧
      (∀ t δ, Rd_entry_d t δ H → W[P.src,P.R].mem δ β) ∧
      (∀ x, W[P.src,P.R].mem x β ↔ ∃ t δ, Rd_entry_d t δ H ∧ W[P.src,P.R].mem x δ) ∧
      (∀ x, W[P.src,P.R].mem x b ↔ ∃ t a, Rd_entry_d t a As ∧ W[P.src,P.R].mem x a) ∧
      Cl_native_incoming_d P.kpD ω₀ α Qs Gs H As β b N' C D ∧
      Cl_native_limit_move_d P.kpD ω₀ z₀ E Qs H As J' V D ∧
      (∀ t, M.mem t α.val → ∀ δ a F N J X, Cl_limit_row_table_d CM ω₀.val Ω z₀.val δ a E.val F N J X →
        Rd_entry_d t δ H.val → Rd_entry_d t a As.val →
        (∀ i Q, Rd_entry_d i Q Qs.val → ∃ c Y R, Rd_entry_d i Y N ∧ Rd_entry_d t c Q ∧ Smem_d I c Y R) →
        Cl_archive_prefix_d ω₀.val z₀.val δ a β.val b.val E.val) ∧
      ∀ t s g j k X Y, Rd_entry_d t j D → Rd_entry_d s k D → Rd_entry_d t s T → It_map_d L t s g →
        Fn0_d X Y g → Fn0_d X V j → Fn0_d Y V k → It_comp_d g k j := by
  let W := W[P.src,P.R]
  let k := P.kpD
  let e : W.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I P.src P.transitive
  have eq : ω₀ = P.w := Subtype.ext (wω.trans P.omega_eq.symm)
  have wo : W.IsOmega ω₀ := eq.symm ▸ P.omega
  have ht : W.IsHartogsNumber (kp_pair_l k) P.k ω₀ := eq.symm ▸ P.height
  have limκ := co_hartogs_omega_limit_l k wo ht
  have wκ := cl_omega_below_hartogs_l k wo ht
  have sep : Sep_schema_d W := Co_zf_core_d.separates_l P.circle.core
  have uniform : Sc_uniform_schema_d W P.k := co_branch_uniform_l k limκ P.circle.branch
  have uω : Sc_uniform_schema_d W ω₀ := fun φ ρ A sub all =>
    uniform φ ρ A (fun x hx => ht.1.transitive ω₀ wκ x (sub x hx)) all
  have nw : M.IsOmega (e ω₀) := by simpa only [e,wω] using hw
  have hΩ₀ : M.IsHartogsNumber I Ω (e ω₀) := by simpa only [e,wω] using hΩ
  have zz₀ x : ¬ M.mem x (e z₀) := by simpa only [e,zz] using zero x
  have roots₀ : ∀ i p, Rd_entry_d i p (e E) → Nonempty (Co_pmax_condition_d Z (e ω₀) Ω (e z₀) p) :=
    fun i p ip => by simpa only [e,wω,zz] using roots i p ip
  have mem {a b : W.Domain} : M.mem (e a) (e b) ↔ W.mem a b := image_member_l e ei full
  have rd a b F := image_entry_iff_l e ei full (KP.exists_pair k) K.1 a b F
  have pull {F : W.Domain} {x y : M.Domain} (xy : Rd_entry_d x y (e F)) :=
    cl_image_entry_pull_l K k e ei full xy
  have fnImage {A B f : W.Domain} (fn : Fn0_d A B f) := image_fn0_weak_l k K.1 e ei full fn
  obtain_dep ⟨T,Qs,Gs,H,As,L,U,C,run,lim',_,h,keep,ctab,ambient,count⟩ :=
    P.tape_limit_cones_l CM wω zz wf hw zero hΩ chain roots lim scale tape
  obtain_dep ⟨B,tr,cB⟩ := cl_branch_transitive_cover_l k limκ P.circle.branch C
  obtain_dep ⟨D,legs⟩ := cl_limit_legs_collect_l k sep scale.inside uniform tr cB
  have legImage := cl_limit_legs_image_l K k e ei full legs
  obtain_dep ⟨β₁,b₁,F₁,N₁,J₁,V₁,core,ob,_,_,sup,higher,params,fans,moves,comp,cover⟩ :=
    h.toCl_stage_columns_d.simultaneous_limit_l CM wf nw zz₀ hΩ₀ lim' h.linear
      h.heights.1 h.heights.2 h.common_keys.1 h.small h.strict chain ambient legImage
  obtain_dep ⟨V,range⟩ := cl_limit_leg_range_l k (D := D)
  have eV : e V = V₁ := Z.1.eq_of_same_members _ _ fun y => by
    constructor
    · intro hy
      obtain ⟨y,hy₀,rfl⟩ := (full V y).mp hy
      obtain_dep ⟨t,j,x,tj,xy⟩ := (range y).mp hy₀
      exact (cover (e y)).mpr ⟨e t,e j,e x,(rd t j D).mp tj,(rd x y j).mp xy⟩
    · intro hy
      obtain_dep ⟨t,j,x,tj,xy⟩ := (cover y).mp hy
      obtain_dep ⟨t,j,tj₀,rfl,rfl⟩ := pull tj
      obtain_dep ⟨x,y,xy₀,rfl,rfl⟩ := pull xy
      exact mem.mpr ((range y).mpr ⟨t,j,x,tj₀,xy₀⟩)
  have oldImage {δ a F₀ N J X : W.Domain} (rows : Cl_countable_rows_native_d k ω₀ z₀ δ a E F₀ N J X) :=
    (cl_countable_rows_iff_l CM wf nw roots₀).mp (cl_countable_rows_image_l K k e ei full rows)
  have view := cl_stage_run_native_view_l k run
  obtain ⟨t,ht₀⟩ := lim.2.1
  obtain_dep ⟨δ,a,F₀,N,J,X,rows,tδ,ta,charts⟩ := view.stage t ht₀
  have chartImage {t N : W.Domain}
      (charts : ∀ i Q, Rd_entry_d i Q Qs → ∃ c Y R, Rd_entry_d i Y N ∧
        Rd_entry_d t c Q ∧ Smem_d (kp_pair_l k) c Y R)
      {i Q : M.Domain} (iq : Rd_entry_d i Q (e Qs)) :
      ∃ c Y R, Rd_entry_d i Y (e N) ∧ Rd_entry_d (e t) c Q ∧ Smem_d I c Y R := by
    obtain_dep ⟨i,Q,iq₀,rfl,rfl⟩ := pull iq
    obtain_dep ⟨c,Y,R,iy,tc,sm⟩ := charts i Q iq₀
    exact_pack ⟨e c,e Y,e R,(rd i Y N).mp iy,(rd t c Q).mp tc,image_smem_l e ei full k K sm⟩
  obtain_dep ⟨j,tj⟩ := (legs.domain t).mp ht₀
  obtain_dep ⟨jf,jβ,jb,_,ideals,_,models⟩ := moves (e t) (e j) ((rd t j D).mp tj) (e δ) (e a) (e F₀)
    (e N) (e J) (e X) (oldImage rows) ((rd t δ H).mp tδ) ((rd t a As).mp ta) (fun _ _ => chartImage charts)
  obtain_dep ⟨δ₀,β,δβ,ed,eβ⟩ := pull jβ
  have δβ : Rd_entry_d δ β j := ei ed ▸ δβ
  have jfn : Fn0_d X V j := (image_fn0_weak_iff_l k K.1 e ei full).mpr
    (fn0_of_function_l K (eV.symm ▸ jf.1))
  obtain_dep ⟨N',J',b,nf,jId,ab,nRead,jRead⟩ := cl_common_row_columns_l k wo rows
    ((oldImage rows).toCl_row_core_d.ideal_source_l CM k e ei full rows) jfn
  have eb : e b = b₁ := jf.1.1.2 (e a) (e b) b₁ ((rd a b j).mp ab) jb
  have matchFn {A : W.Domain} {A' : M.Domain} (af : Fn0_d ω₀ V A)
      (target : M.IsSetFunction I A' ∧ M.IsDomainOf I (e ω₀) A')
      (matchAt : ∀ i y, Rd_entry_d i y A → Rd_entry_d (e i) (e y) A') : e A = A' := by
    apply (fn0_function_l K (fnImage af)).1.1.eq_of_pairMember_iff Z.1 target.1.1
    intro i y
    constructor
    · intro iy
      obtain_dep ⟨i,y,iy₀,rfl,rfl⟩ := pull iy
      exact matchAt i y iy₀
    · intro iy
      obtain ⟨i,iw,rfl⟩ := (full ω₀ i).mp ((target.2 i).mpr ⟨y,iy⟩)
      obtain_dep ⟨x,_,ix⟩ := af.2.1 i iw
      exact target.1.2 (e i) (e x) y (matchAt i x ix) iy ▸ (rd i x A).mp ix
  have eN : e N' = N₁ := matchFn nf core.models (by
    intro i Y iy
    obtain_dep ⟨X,ix,xy⟩ := (nRead i Y).mp iy
    obtain_dep ⟨A,ia⟩ := (core.models.2 (e i)).mp (mem.mpr (nf.bound_l iy).1)
    exact jf.1.1.2 (e X) A (e Y) (models (e i) (e X) A ((rd i X N).mp ix) ia).1 ((rd X Y j).mp xy) ▸ ia)
  have eJ : e J' = J₁ := matchFn jId core.ideals (by
    intro i B ib
    obtain_dep ⟨A,ia,ab⟩ := (jRead i B).mp ib
    obtain_dep ⟨C,ic⟩ := (core.ideals.2 (e i)).mp (mem.mpr (jId.bound_l ib).1)
    exact jf.1.1.2 (e A) C (e B) (ideals (e i) (e A) C ((rd i A J).mp ia) ic) ((rd A B j).mp ab) ▸ ic)
  have bound : Cl_row_core_d CM (e ω₀) Ω (e z₀) (e β) (e b) (e E) F₁ (e N') (e J') (e V) := by
    rw [eβ,eb,eN,eJ,eV]
    exact core
  obtain_dep ⟨F',_,new⟩ := cl_archives_native_l CM k e ei full uω nf jId chain nw bound
  have union x : W.mem x V ↔ ∃ i Y, Rd_entry_d i Y N' ∧ W.mem x Y := by
    constructor
    · intro hx
      obtain_dep ⟨i,_,Y,iy,xy⟩ := (new.union (e x)).mp (mem.mpr hx)
      obtain_dep ⟨i,Y,iy₀,rfl,rfl⟩ := pull iy
      exact ⟨i,Y,iy₀,mem.mp xy⟩
    · rintro ⟨i,Y,iy,xy⟩
      exact mem.mp ((new.union (e x)).mpr ⟨e i,mem.mpr (nf.bound_l iy).1,e Y,(rd i Y N').mp iy,mem.mpr xy⟩)
  have nativeFan {i r Q G Y : W.Domain} (ir : Rd_entry_d i r C) (iq : Rd_entry_d i Q Qs)
      (ig : Rd_entry_d i G Gs) (iy : Rd_entry_d i Y N') :
      ∃ v : Fin 4 → W.Domain, Rt_tuple_d v r ∧ v 1 = Y ∧ Smem_d (kp_pair_l k) (v 0) Y (v 2) ∧
        It_cone_d (kp_pair_l k) ω₀ α Q G (v 0) Y (v 2) (v 3) := by
    obtain_dep ⟨v,vt,_,sm,cone⟩ := ctab.row i r Q G ir iq ig
    obtain_dep ⟨w,wt,wy,_,_,_⟩ := fans (e i) (e r) (e Q) (e G) (e Y)
      ((rd i r C).mp ir) ((rd i Q Qs).mp iq) ((rd i G Gs).mp ig) (eN ▸ (rd i Y N').mp iy)
    have eq := ei ((congrFun (rt_tuple_inj_l ((cl_tuple_image_l K.1 k.1 e ei full).mp vt) wt) 1).trans wy)
    exact ⟨v,vt,eq,eq ▸ sm,eq ▸ cone⟩
  have next (eq : ν = ω₀) : Cl_countable_rows_native_d k ω₀ z₀ β b E F' N' J' V ∧ W.mem β P.k := by
    have rowCount i Y (iy : Rd_entry_d i Y N') : W.CardinalLessOrEqual (kp_pair_l k) Y ω₀ := by
      have iw := (nf.bound_l iy).1
      obtain_dep ⟨r,ir⟩ := (ctab.domain i).mp iw
      obtain_dep ⟨Q,iq⟩ := (view.models.2 i).mp iw
      obtain_dep ⟨G,ig⟩ := (view.arrows.2 i).mp iw
      obtain_dep ⟨v,tag,hy,_,_⟩ := nativeFan ir iq ig iy
      exact hy ▸ eq ▸ count i r v ir tag
    obtain_dep ⟨A,g,square,pack⟩ := eq ▸ scale.packing
    have βV := (jfn.bound_l δβ).2
    obtain_dep ⟨f,ff,onto⟩ := cl_countable_family_surjection_l k P.circle.choice nf rowCount union square pack βV
    obtain_dep ⟨id,ifn,idRead⟩ := fn0_identity_l k ω₀
    have wc : W.CardinalLessOrEqual (kp_pair_l k) ω₀ ω₀ :=
      ⟨id,fn0_function_l k ifn,fun x y z xz yz => ((idRead x z).mp xz).2.trans ((idRead y z).mp yz).2.symm⟩
    obtain_dep ⟨m,mi⟩ := co_relation_image_bound_l k (wo.isOrdinal k) wc (R := f)
      (fun y hy => by obtain_dep ⟨x,hx,xy⟩ := onto y hy; exact ⟨x,hx,xy⟩)
      (fun x y z _ _ _ xy xz => (fn0_function_l k ff).1.2 x y z xy xz)
    have βo : W.IsOrdinal β := image_ordinal_reflect_l e ei full Z.1 (eβ.symm ▸ ob.1)
    have βVSub : W.MemberSubset β V := fun x hx => mem.mp (new.transitive (e β) (mem.mpr βV) (e x) (mem.mpr hx))
    exact ⟨cl_countable_rows_source_l CM P.src P.transitive k new
      (image_injection_l (hEN := K.1) (hPN := KP.exists_pair K) e ei full mi),
      (ht.2 β βo).mpr (co_injection_restrict_l k βVSub mi)⟩
  have pullUnion {A u : W.Domain}
      (spec : ∀ x, M.mem x (e u) ↔ ∃ t δ, Rd_entry_d t δ (e A) ∧ M.mem x δ) :
      ∀ x, W.mem x u ↔ ∃ t δ, Rd_entry_d t δ A ∧ W.mem x δ := by
    intro x
    constructor
    · intro hx
      obtain_dep ⟨t,δ,tδ,xd⟩ := (spec (e x)).mp (mem.mpr hx)
      obtain_dep ⟨t,δ,tδ₀,rfl,rfl⟩ := pull tδ
      exact ⟨t,δ,tδ₀,mem.mp xd⟩
    · rintro ⟨t,δ,tδ,xd⟩
      exact mem.mp ((spec (e x)).mpr ⟨e t,e δ,(rd t δ A).mp tδ,mem.mpr xd⟩)
  refine_pack ⟨T,Qs,Gs,H,As,L,U,C,D,β,b,F',N',J',V,run,keep,h,ctab,ambient,legImage,new,next,
    (fun t δ tδ => mem.mp (eβ.symm ▸ higher (e t) (e δ) ((rd t δ H).mp tδ))),
    pullUnion (eβ.symm ▸ sup),pullUnion (eb.symm ▸ params),⟨ctab.domain,⟨legs.function,legs.domain⟩,?_,?_,?_⟩,?_,?_,?_⟩
  · intro i Q G r Y iq ig ir iy
    obtain_dep ⟨v,tag,eq,sm,cone⟩ := nativeFan ir iq ig iy
    exact ⟨v,tag,eq,sm,cone.toIt_embedding_d⟩
  · intro t j i Q G r Y c X R v tj iq ig ir iy tag tc sm
    have ht := (legs.domain t).mpr ⟨j,tj⟩
    obtain_dep ⟨δ,a,F,N,J,U,old,tδ,ta,charts⟩ := h.stage (e t) (mem.mpr ht)
    obtain_dep ⟨cs,X₀,R₀,ix,ts,src⟩ := charts (e i) (e Q) ((rd i Q Qs).mp iq)
    have d := h.diagram (e i) (e Q) (e G) ((rd i Q Qs).mp iq) ((rd i G Gs).mp ig)
    have eqc := d.model_function.2 (e t) cs (e c) ts ((rd t c Q).mp tc)
    have eqX := (smdl_unique_l I (eqc ▸ src.1) (image_smdl_l e ei full k K sm)).1
    obtain_dep ⟨_,_,_,_,_,_,cols⟩ := moves (e t) (e j) ((rd t j D).mp tj) δ a F N J U old tδ ta charts
    obtain_dep ⟨image,Q₀,G₀,r₀,f₀,b₀,S₀,w,iq₀,ig₀,ir₀,tag₀,tf₀,tc₀,ms,wy,_,_,rest⟩ :=
      cols (e i) X₀ (e Y) ix (eN ▸ (rd i Y N').mp iy)
    have er := ambient.function.2 (e i) r₀ (e r) ir₀ ((rd i r C).mp ir)
    subst r₀
    have ew := rt_tuple_inj_l tag₀ ((cl_tuple_image_l K.1 k.1 e ei full).mp tag)
    subst w
    have ⟨v₀,vt,_,_,cone⟩ := ambient.row (e i) (e r) (e Q) (e G) ((rd i r C).mp ir)
      ((rd i Q Qs).mp iq) ((rd i G Gs).mp ig)
    have ev := rt_tuple_inj_l vt ((cl_tuple_image_l K.1 k.1 e ei full).mp tag)
    subst v₀
    refine ⟨(rd X Y j).mpr (eqX ▸ image),fun f tf x y => ?_⟩
    have ef := cone.function.2 (e t) f₀ (e f) tf₀ ((rd t f (v 3)).mp tf)
    exact (rd x y f).trans ((ef ▸ eqX ▸ rest (e x) (e y)).trans (and_congr mem (rd x y j).symm))
  · intro t j δ a tj tδ ta
    have ht := (legs.domain t).mpr ⟨j,tj⟩
    obtain_dep ⟨δ₀,a₀,F,N,J,U,old,tδ₀,ta₀,charts⟩ := h.stage (e t) (mem.mpr ht)
    have ed := h.heights.1.2 (e t) δ₀ (e δ) tδ₀ ((rd t δ H).mp tδ)
    have ea := h.parameters.1.2 (e t) a₀ (e a) ta₀ ((rd t a As).mp ta)
    obtain_dep ⟨_,jβ,ja,fix,_,_,_⟩ := moves (e t) (e j) ((rd t j D).mp tj) δ₀ a₀ F N J U old tδ₀ ta₀ charts
    exact ⟨(rd δ β j).mpr (ed ▸ eβ.symm ▸ jβ),(rd a b j).mpr (ea ▸ eb.symm ▸ ja),
      fun x hx => (rd x x j).mpr (fix (e x) (ed.symm ▸ mem.mpr hx))⟩
  · intro t j δ a F N J X tj rows tδ ta charts
    obtain_dep ⟨funj,_,_,_,ideal,_,_⟩ := moves (e t) (e j) ((rd t j D).mp tj) (e δ) (e a) (e F)
      (e N) (e J) (e X) (oldImage rows) ((rd t δ H).mp tδ) ((rd t a As).mp ta) (fun _ _ => chartImage charts)
    refine ⟨(image_fn0_weak_iff_l k K.1 e ei full).mpr (fn0_of_function_l K (eV.symm ▸ funj.1)),?_⟩
    intro i U U' iu iu'
    exact (rd U U' j).mpr (ideal (e i) (e U) (e U') ((rd i U J).mp iu) (eJ ▸ (rd i U' J').mp iu'))
  · intro t ht δ a F N J X old td ta charts
    obtain_dep ⟨j,tj⟩ := (legImage.domain t).mp ht
    obtain_dep ⟨_,_,_,_,_,kept,_⟩ := moves t j tj δ a F N J X old td ta charts
    change Cl_archive_prefix_d (e ω₀) (e z₀) δ a (e β) (e b) (e E)
    rw [eβ,eb]
    exact kept
  · intro t s g j l X Y tj sl ts tg gf jf lf
    have triangle := comp (e t) (e s) (e g) (e j) (e l) (e X) (e Y)
      ((rd t j D).mp tj) ((rd s l D).mp sl) ((rd t s T).mp ts)
      ((cl_image_it_map_iff_l K k e ei full).mp tg)
      (fn0_function_l K (fnImage gf)) (eV ▸ fn0_function_l K (fnImage jf)) (eV ▸ fn0_function_l K (fnImage lf))
    refine ⟨(fn0_function_l k jf).1.1,fun x z => ⟨?_,?_⟩⟩
    · intro xz
      obtain_dep ⟨y,xy,yz⟩ := (triangle.2 (e x) (e z)).mp ((rd x z j).mp xz)
      obtain_dep ⟨x',y,xy₀,ex,rfl⟩ := pull xy
      exact ⟨y,ei ex ▸ xy₀,(rd y z l).mpr yz⟩
    · rintro ⟨y,xy,yz⟩
      exact (rd x z j).mpr ((triangle.2 (e x) (e z)).mpr ⟨e y,(rd x y g).mp xy,(rd y z l).mp yz⟩)

end YesMetaZFC.SetTheory.Pmax

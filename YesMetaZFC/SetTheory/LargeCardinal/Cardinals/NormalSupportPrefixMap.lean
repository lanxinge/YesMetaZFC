import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportLimit
import YesMetaZFC.Model.SetTheory.DirectedSystem.ElementaryFactor

/-! # 原有限支撑商之间的序数前缀初等嵌入 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在同一个项空间和原测度上构造任意给定序数前缀的实际商。
它携带自己的有限分量初等图，等同仍由原载体的同一等号图读取。 -/
theorem nm_prefix_realize_l (hZFC : M.Models ZFC)
    {ω κ i ℓ U S G X c R D A Q E q C T : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (oi : M.IsOrdinal i) (le : M.MemberSubset i ℓ)
    (measure : Nm_measure_d κ U) (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X)
    (source : Smem_d I c X R)
    (diag : ∀ x y, Rd_entry_d x y D ↔ M.mem x X ∧ x = y)
    (terms : ∀ t, M.mem t A ↔ Nm_term_d Z ω ℓ G t)
    (edge : ∀ t u, Rd_entry_d t u Q ↔ M.mem t A ∧ M.mem u A ∧ ∃ H, M.mem H U ∧ Nm_edge_d Z H t u)
    (quot : Nm_quotient_d Z A Q E q C T) :
    ∃ A₀ R₀ E₀ q₀ C₀ T₀ c₀, (∀ t, M.mem t A₀ ↔ Nm_term_d Z ω i G t) ∧
      (∀ t u, Rd_entry_d t u R₀ ↔ M.mem t A₀ ∧ M.mem u A₀ ∧ ∃ H, M.mem H U ∧ Nm_edge_d Z H t u) ∧
      (∀ t u, Rd_entry_d t u E₀ ↔ M.mem t A₀ ∧ M.mem u A₀ ∧ Nm_cmp_d Z U D t u) ∧
      Nm_quotient_d Z A₀ R₀ E₀ q₀ C₀ T₀ ∧ Smdl_d I c₀ C₀ T₀ ∧ Nm_finite_elem_d Z ω i q₀ C₀ T₀ := by
  let kp := ZF.modelsKP Z
  let ρ : Env M 3 := ⟨fun j => [ω,i,G].get j,fun _ => i⟩
  let φ : UnarySchema 3 := {code := closedₛ nm_term_m (.bound 1) (.bound 2) (.bound 3) .newest}
  obtain ⟨A₀,sub⟩ := ZF.separation_exists_d Z φ ρ A
  have read t : φ.denote ρ t ↔ Nm_term_d Z ω i G t := readₛ nm_term_sat_l Z Z.1 ..
  have atoms t : M.mem t A₀ ↔ Nm_term_d Z ω i G t := (sub t).trans
    ⟨fun h => (read t).mp h.2,fun h => ⟨(terms t).mpr (nm_term_mono_l Z h le),(read t).mpr h⟩⟩
  let η : Env M 1 := ⟨fun _ => Q,fun _ => Q⟩
  let ψ : BinarySchema 1 := {code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)}
  obtain_dep ⟨R₀,_,pairs⟩ := ZF.exists_setRelationOn_of_denote Z I ψ η A₀
  have readR t u : Rd_entry_d t u R₀ ↔ M.mem t A₀ ∧ M.mem u A₀ ∧ Rd_entry_d t u Q := (pairs t u).trans
    (and_congr_right fun _ => and_congr_right fun _ => readₛ rd_entry0_sat_l Z.1 ..)
  have raw t u : Rd_entry_d t u R₀ ↔ M.mem t A₀ ∧ M.mem u A₀ ∧ ∃ H, M.mem H U ∧ Nm_edge_d Z H t u := by
    refine (readR t u).trans (and_congr_right fun ht => and_congr_right fun hu => ?_)
    exact (edge t u).trans ⟨fun h => h.2.2,fun h => ⟨((sub t).mp ht).1,((sub u).mp hu).1,h⟩⟩
  have wf := (wf_quotient_l Z quot.projection.function (fun x hx => (quot.projection.range x).mp hx) quot.membership).mp quot.wf
  have w₀ : Wf_rel_d A₀ R₀ := fun B subB hB => (wf B (fun t ht => ((sub t).mp (subB t ht)).1) hB).imp
    fun a ha => ⟨ha.1,fun b hb ba => ha.2 b hb ((readR b a).mp ba).2.2⟩
  obtain_dep ⟨D₀,E₀,q₀,C₀,T₀,diag₀,eqv₀,quot₀⟩ := nm_quotient_l Z hw hκ wκ oi measure space funs atoms raw w₀
  have eqv t u : Rd_entry_d t u E₀ ↔ M.mem t A₀ ∧ M.mem u A₀ ∧ Nm_cmp_d Z U D t u := by
    refine (eqv₀ t u).trans (and_congr_right fun _ => and_congr_right fun _ => ?_)
    constructor
    · rintro ⟨B,hB,f,v,g,w,tv,uw,h⟩
      exact_pack ⟨B,hB,f,v,g,w,tv,uw,fun p pl a b x y ex ey => (diag x y).mpr ((diag₀ x y).mp (h p pl a b x y ex ey))⟩
    · rintro ⟨B,hB,f,v,g,w,tv,uw,h⟩
      exact_pack ⟨B,hB,f,v,g,w,tv,uw,fun p pl a b x y ex ey => (diag₀ x y).mpr ((diag x y).mp (h p pl a b x y ex ey))⟩
  obtain_dep ⟨b,hb⟩ := source.1.2.1
  have nonempty : ∃ x, M.mem x C₀ := by
    obtain_dep ⟨z,empty,zω⟩ := hw.1.1
    obtain_dep ⟨f,ff,_⟩ := ZF.exists_constantFunction Z I (source := S) hb
    obtain_dep ⟨t,tf⟩ := (I).total f z
    have term : Nm_term_d Z ω i G t := ⟨f,z,z,tf,(funs f).mpr ff,zω,
      ⟨fun p hp => (empty p hp).elim,fun u hu => (empty u hu).elim,fun u hu => (empty u hu).elim⟩,
      ⟨⟨Structure.IsSequenceOfLength.empty I empty,fun u hu => (empty u hu).elim⟩,fun u hu => (empty u hu).elim⟩⟩
    exact (quot₀.projection.function.2.1 t ((atoms t).mpr term)).imp fun _ h => h.1
  obtain ⟨c₀,code⟩ := (I).total C₀ T₀
  obtain_dep ⟨J,L,B,p,F,V,e,base⟩ := nm_support_finite_limit_l Z hw atoms quot₀
  have ⟨sys,limit,carriers,order,row,move,_⟩ := base
  have elem := nm_support_finite_elementary_l Z hZFC hw hκ wκ oi measure space funs source hb atoms raw diag eqv quot₀
    sys limit carriers order row move
  exact_pack ⟨A₀,R₀,E₀,q₀,C₀,T₀,c₀,atoms,raw,eqv,quot₀,⟨code,nonempty,quot₀.relation⟩,J,L,B,p,F,V,e,base,elem⟩

/-- 序数前缀之间由同一个原项指定的过渡保留全部内部公式。
各有限图在同一支撑上有相同代表，因而两个整体图间的因子就是原过渡。 -/
theorem nm_prefix_elementary_l
    {ω i j G U D A R E q C T A' R' E' q' C' T' c c' : M.Domain}
    (hw : M.IsOmega ω) (le : M.MemberSubset i j)
    (terms : ∀ t, M.mem t A ↔ Nm_term_d Z ω i G t) (terms' : ∀ t, M.mem t A' ↔ Nm_term_d Z ω j G t)
    (edge : ∀ s t, Rd_entry_d s t R ↔ M.mem s A ∧ M.mem t A ∧ ∃ H, M.mem H U ∧ Nm_edge_d Z H s t)
    (edge' : ∀ s t, Rd_entry_d s t R' ↔ M.mem s A' ∧ M.mem t A' ∧ ∃ H, M.mem H U ∧ Nm_edge_d Z H s t)
    (eqv : ∀ s t, Rd_entry_d s t E ↔ M.mem s A ∧ M.mem t A ∧ Nm_cmp_d Z U D s t)
    (eqv' : ∀ s t, Rd_entry_d s t E' ↔ M.mem s A' ∧ M.mem t A' ∧ Nm_cmp_d Z U D s t)
    (old : Nm_quotient_d Z A R E q C T) (new : Nm_quotient_d Z A' R' E' q' C' T')
    (m : Smdl_d I c C T) (m' : Smdl_d I c' C' T')
    (left : Nm_finite_elem_d Z ω i q C T) (right : Nm_finite_elem_d Z ω j q' C' T') :
    ∃ f, Smap_d I ω c c' C C' f ∧ ∀ x y, Rd_entry_d x y f ↔ ∃ t, Rd_entry_d t x q ∧ Rd_entry_d t y q' := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨f,inj,send,table,forward,backward,_⟩ := nm_prefix_transport_l Z le terms terms' edge edge' eqv eqv' old new
  obtain_dep ⟨J,L,B,p,F,V,e,⟨sys,limit,carriers,_,row,move,_⟩,elm⟩ := left
  obtain_dep ⟨J',L',B',p',F',V',e',⟨sys',limit',carriers',_,row',_,_⟩,elm'⟩ := right
  obtain_dep ⟨g,fg,cg⟩ := ZF.exists_compositionFunction Z I (fn0_function_l kp limit.projection) inj.1
  have agree a b x y (ab : Rd_entry_d a b F) (ax : Rd_entry_d a x g) (by₀ : Rd_entry_d b y g) : x = y := by
    obtain_dep ⟨ha,u,au,ux⟩ := (cg a x).mp ax
    obtain_dep ⟨hb,v,bv,vy⟩ := (cg b y).mp by₀
    obtain_dep ⟨r,_,ar⟩ := sys.index.2.1 a ha
    obtain_dep ⟨s,_,bs⟩ := sys.index.2.1 b hb
    exact inj.1.1.2 v x y (((move a b r s u v ar bs au bv).mp ab).2 ▸ ux) vy
  have cone H d X S (stage : Di_stage_d I B p V H d X S) : ∃ h, Smap_d I ω d c' X C' h ∧
      ∀ a x, Rd_entry_d a x h ↔ M.mem a X ∧ Rd_entry_d a x g := by
    obtain_dep ⟨a,ha⟩ := stage.1.2.1
    have ⟨aB,aH⟩ := (stage.2.1 a).mp ha
    have hH := (sys.index.bound_l aH).2
    obtain_dep ⟨A,fin,sub,support⟩ := (carriers H).mp hH
    obtain_dep ⟨K,support'⟩ := nm_support_subset_l Z new (s := A)
    have hK := (carriers' K).mpr ⟨A,fin,fun x hx => le x (sub x hx),support'⟩
    have images x : M.mem x K ↔ ∃ u, M.mem u H ∧ Rd_entry_d u x f := by
      constructor
      · intro hx
        obtain_dep ⟨t,st,tx⟩ := (support' x).mp hx
        obtain_dep ⟨a,s,_,ts,af,hn,fs,si⟩ := (terms' t).mp (new.projection.function.bound_l tx).1
        have cover : ∀ k a, Rd_entry_d k a s → M.mem a A := by
          obtain_dep ⟨g,v,tv,h⟩ := st
          exact fun k a ka => h k a ((kpair_injective_l M ts tv).2 ▸ ka)
        have ti : Nm_term_d Z ω i G t := ⟨a,s,_,ts,af,hn,fs.retarget_l (fun k a ka => sub a (cover k a ka)),si⟩
        obtain_dep ⟨u,_,tu⟩ := old.projection.function.2.1 t ((terms t).mpr ti)
        exact ⟨u,(support u).mpr ⟨t,st,tu⟩,send t u x tu tx⟩
      · rintro ⟨u,hu,ux⟩
        obtain_dep ⟨t,st,tu⟩ := (support u).mp hu
        have tA := (old.projection.function.bound_l tu).1
        obtain_dep ⟨v,_,tv⟩ := new.projection.function.2.1 t ((terms' t).mpr (nm_term_mono_l Z ((terms t).mp tA) le))
        have eq := inj.1.1.2 u v x (send t u v tu tv) ux
        exact (support' x).mpr ⟨t,st,eq ▸ tv⟩
    have reach x : (∃ a, M.mem a X ∧ Rd_entry_d a x g) ↔ M.mem x K := by
      symm
      refine (images x).trans ?_
      constructor
      · rintro ⟨u,hu,ux⟩
        obtain_dep ⟨b,bH,bu⟩ := (row H u).mpr ⟨hH,hu⟩
        exact ⟨b,(stage.2.1 b).mpr ⟨(sys.index.bound_l bH).1,bH⟩,(cg b x).mpr ⟨(sys.index.bound_l bH).1,u,bu,ux⟩⟩
      · rintro ⟨a,ha,ax⟩
        obtain_dep ⟨_,u,au,ux⟩ := (cg a x).mp ax
        exact ⟨u,((row H u).mp ⟨a,((stage.2.1 a).mp ha).2,au⟩).2,ux⟩
    obtain_dep ⟨x,_,ax⟩ := fg.2.2 a aB
    obtain_dep ⟨z,zK,_⟩ := (row' K x).mpr ⟨hK,(reach x).mp ⟨a,ha,ax⟩⟩
    obtain_dep ⟨d',Y,S',stage'⟩ := di_stage_exists_l Z sys' zK
    obtain_dep ⟨k,ek,ck⟩ := di_elementary_limit_l Z hw sys' limit' elm' stage' m'
    have ranges x : (∃ a, M.mem a X ∧ Rd_entry_d a x g) ↔ ∃ z, Rd_entry_d z x k := by
      refine (reach x).trans ?_
      exact (and_iff_right hK).symm.trans ((row' K x).symm.trans (exists_congr fun z =>
        ⟨fun ⟨zK,zx⟩ => (ck z x).mpr ⟨(stage'.2.1 z).mpr ⟨(sys'.index.bound_l zK).1,zK⟩,zx⟩,
          fun zx => ⟨((stage'.2.1 z).mp ((ck z x).mp zx).1).2,((ck z x).mp zx).2⟩⟩))
    let ρ : Env M 2 := ⟨Fin.cases k (fun _ => g),fun _ => k⟩
    let φ : BinarySchema 2 := {
      code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 4)) (rd_entry0_m (.bound 1) .newest (.bound 3)))}
    have sat a b : φ.denote ρ a b ↔ ∃ x, Rd_entry_d a x g ∧ Rd_entry_d b x k := by
      simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
      rfl
    obtain_dep ⟨u,fu,cu⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := X) (target := Y) (by
      intro a ha
      obtain_dep ⟨x,_,ax⟩ := fg.2.2 a ((stage.2.1 a).mp ha).1
      obtain_dep ⟨b,bx⟩ := (ranges x).mp ⟨a,ha,ax⟩
      exact ⟨b,(sat a b).mpr ⟨x,ax,bx⟩⟩) (by
      intro a _ b c ab ac
      obtain_dep ⟨x,ax,bx⟩ := (sat a b).mp ab
      obtain_dep ⟨y,ay,cy⟩ := (sat a c).mp ac
      exact ek.1.2 b c x bx ((fg.1.2 a x y ax ay).symm ▸ cy))
      (fun a b _ h => ek.1.1.input_mem_of_pairMember ((sat a b).mp h).choose_spec.2)
    have bk : M.IsSetBijectionFromTo I u X Y := ⟨⟨fu,fun a b z az bz => by
      obtain_dep ⟨x,ax,zx⟩ := (sat a z).mp ((cu a z).mp az).2
      obtain_dep ⟨y,by₀,zy⟩ := (sat b z).mp ((cu b z).mp bz).2
      obtain_dep ⟨_,a',aa,ax'⟩ := (cg a x).mp ax
      obtain_dep ⟨_,b',bb,by'⟩ := (cg b y).mp by₀
      have eq := ek.1.1.1.2 z x y zx zy
      have ab := inj.2 a' b' x ax' (eq.symm ▸ by')
      obtain_dep ⟨w,aw,bw⟩ := (limit.kernel a b a' a' aa (ab.symm ▸ bb)).mp rfl
      exact sys.injective a b w H ((stage.2.1 a).mp (fu.input_mem_of_pairMember az)).2
        ((stage.2.1 b).mp (fu.input_mem_of_pairMember bz)).2 aw bw⟩,fun b hb => by
      obtain_dep ⟨x,_,bx⟩ := ek.1.1.2.2 b hb
      obtain_dep ⟨a,ha,ax⟩ := (ranges x).mpr ⟨b,bx⟩
      exact ⟨a,ha,(cu a b).mpr ⟨ha,(sat a b).mpr ⟨x,ax,bx⟩⟩⟩⟩
    have element := smap_of_iso_l I Z hw stage.1 stage'.1 bk (fun a b x y ax by₀ => by
      obtain_dep ⟨u,au,xu⟩ := (sat a x).mp ((cu a x).mp ax).2
      obtain_dep ⟨v,bv,yv⟩ := (sat b y).mp ((cu b y).mp by₀).2
      obtain_dep ⟨ha,r,ar,ru⟩ := (cg a u).mp au
      obtain_dep ⟨hb,s,bs,sv⟩ := (cg b v).mp bv
      have left : Rd_entry_d a b S ↔ Rd_entry_d a b V := (stage.2.2 a b).trans
        ⟨fun h => h.2.2,fun h => ⟨fu.input_mem_of_pairMember ax,fu.input_mem_of_pairMember by₀,h⟩⟩
      have point := sys.rel_at_l ((stage.2.1 a).mp (fu.input_mem_of_pairMember ax)).2
        ((stage.2.1 b).mp (fu.input_mem_of_pairMember by₀)).2 (sys.identity a ha) (sys.identity b hb)
      have raw := point.symm.trans (limit.relation a b r s ar bs).symm
      have atom : Rd_entry_d r s T ↔ Rd_entry_d u v T' :=
        ⟨fun rs => forward r s rs u v ru sv,backward r s u v ru sv⟩
      exact left.trans (raw.trans (atom.trans (ek.relation_l I Z hw stage'.1 m' xu yv).symm)))
    obtain_dep ⟨h,eh,ch⟩ := smap_comp_l I Z element ek
    refine ⟨h,eh,fun a x => ⟨?_,?_⟩⟩
    · intro ax
      obtain_dep ⟨ha,b,ab,bx⟩ := (ch a x).mp ax
      obtain_dep ⟨u,au,bu⟩ := (sat a b).mp ((cu a b).mp ab).2
      exact ⟨ha,ek.1.1.1.2 b u x bu bx ▸ au⟩
    · rintro ⟨ha,ax⟩
      obtain_dep ⟨b,_,ab⟩ := fu.2.2 a ha
      obtain_dep ⟨y,ay,by₀⟩ := (sat a b).mp ((cu a b).mp ab).2
      exact (ch a x).mpr ⟨ha,b,ab,fg.1.2 a y x ay ax ▸ by₀⟩
  obtain_dep ⟨g',eg,_,unique⟩ := di_factor_elementary_l Z hw sys limit elm m m' (fn0_of_function_l kp fg) agree cone
  have eq := unique f (fn0_of_function_l kp inj.1) (fun a x y ax ay => by
    obtain_dep ⟨_,z,az,zy⟩ := (cg a y).mp ay
    exact (fn0_function_l kp limit.projection).1.2 a z x az ax ▸ zy)
  exact ⟨f,eq.symm ▸ eg,table⟩

/-- 原有序数标签的极限图上，每个实际箭头都是完整初等的。
各标签的商从原项空间取出，其规范嵌入恰是同一极限图的锥映射。 -/
theorem nm_limit_ordinal_elementary_l (hZFC : M.Models ZFC)
    {ω κ ℓ U X c R L B p F V g Y K : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (lim : M.IsLimitOrdinal ℓ)
    (measure : Nm_measure_d κ U) (source : Smem_d I c X R)
    (frame : Nm_limit_frame_d Z ω κ ℓ U X L B p F V g Y K) : Di_elementary_d I ω L B p F V := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨S,G,A,Q,D,E,q,C,T,f,e,space,funs,terms,edge,diag,eqv,quot,_,bf,high,_,sys,limit,_,_,order,row,_,_,finite⟩ := frame
  have nonempty : ∃ x, M.mem x C := by
    obtain_dep ⟨i,hi⟩ := lim.2.1
    exact (bf.2 i (high i hi)).imp fun _ h => h.1
  obtain_dep ⟨d,dc⟩ := (I).total C T
  have model : Smdl_d I d C T := ⟨dc,nonempty,quot.relation⟩
  have cone i d₀ Y₀ K₀ (stage : Di_stage_d I B p V i d₀ Y₀ K₀) : ∃ k, Smap_d I ω d₀ d Y₀ C k ∧
      ∀ x y, Rd_entry_d x y k ↔ M.mem x Y₀ ∧ Rd_entry_d x y e := by
    obtain_dep ⟨x,hx⟩ := stage.1.2.1
    have hi := (sys.index.bound_l ((stage.2.1 x).mp hx).2).2
    have sub := lim.1.transitive i hi
    obtain_dep ⟨A₀,Q₀,E₀,q₀,C₀,T₀,c₀,terms₀,edge₀,eqv₀,quot₀,code₀,finite₀⟩ :=
      nm_prefix_realize_l Z hZFC hw hκ wκ (lim.1.mem hi) sub measure space funs source diag terms edge quot
    obtain_dep ⟨j,elem,read⟩ := nm_prefix_elementary_l Z hw sub terms₀ terms edge₀ edge eqv₀ eqv quot₀ quot code₀ model finite₀ finite
    obtain_dep ⟨k,ik,spec,atom⟩ := di_projection_l Z sys limit stage
    have ranges y : (∃ a, Rd_entry_d a y j) ↔ ∃ a, Rd_entry_d a y k := by
      have p : (∃ a, Rd_entry_d a y j) ↔ Nm_prefix_d Z ω G q i y := by
        refine ⟨?_,?_⟩
        · rintro ⟨a,ay⟩
          obtain_dep ⟨t,ta,ty⟩ := (read a y).mp ay
          exact ⟨t,(terms₀ t).mp (quot₀.projection.function.bound_l ta).1,ty⟩
        · rintro ⟨t,tt,ty⟩
          obtain_dep ⟨a,_,ta⟩ := quot₀.projection.function.2.1 t ((terms₀ t).mpr tt)
          exact ⟨a,(read a y).mpr ⟨t,ta,ty⟩⟩
      refine p.trans ((and_iff_right hi).symm.trans ((row i y).symm.trans ?_))
      exact exists_congr fun a => ⟨fun ⟨ai,ay⟩ => (spec a y).mpr ⟨(stage.2.1 a).mpr ⟨(sys.index.bound_l ai).1,ai⟩,ay⟩,
        fun ay => ⟨((stage.2.1 a).mp ((spec a y).mp ay).1).2,((spec a y).mp ay).2⟩⟩
    let ρ : Env M 2 := ⟨Fin.cases j (fun _ => k),fun _ => j⟩
    let φ : BinarySchema 2 := {
      code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 4)) (rd_entry0_m (.bound 1) .newest (.bound 3)))}
    have sat a b : φ.denote ρ a b ↔ ∃ z, Rd_entry_d a z k ∧ Rd_entry_d b z j := by
      simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
      rfl
    obtain_dep ⟨u,fu,cu⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := Y₀) (target := C₀) (by
      intro a ha
      obtain_dep ⟨z,_,az⟩ := ik.1.2.2 a ha
      obtain_dep ⟨b,bz⟩ := (ranges z).mpr ⟨a,az⟩
      exact ⟨b,(sat a b).mpr ⟨z,az,bz⟩⟩) (by
      intro a _ b c ab ac
      obtain_dep ⟨u,au,bu⟩ := (sat a b).mp ab
      obtain_dep ⟨v,av,cv⟩ := (sat a c).mp ac
      exact elem.1.2 b c u bu ((ik.1.1.2 a u v au av).symm ▸ cv))
      (fun a b _ h => elem.1.1.input_mem_of_pairMember ((sat a b).mp h).choose_spec.2)
    have readU a b (ab : Rd_entry_d a b u) := (sat a b).mp ((cu a b).mp ab).2
    have bu : M.IsSetBijectionFromTo I u Y₀ C₀ := ⟨⟨fu,fun a b c ac bc => by
      obtain_dep ⟨x,ax,cx⟩ := readU a c ac
      obtain_dep ⟨y,by₀,cy⟩ := readU b c bc
      exact ik.2 a b x ax ((elem.1.1.1.2 c x y cx cy).symm ▸ by₀)⟩,fun b hb => by
      obtain_dep ⟨x,_,bx⟩ := elem.1.1.2.2 b hb
      obtain_dep ⟨a,ax⟩ := (ranges x).mp ⟨b,bx⟩
      have ha := ik.1.input_mem_of_pairMember ax
      exact ⟨a,ha,(cu a b).mpr ⟨ha,(sat a b).mpr ⟨x,ax,bx⟩⟩⟩⟩
    have eu := smap_of_iso_l I Z hw stage.1 code₀ bu (fun a b x y ax by₀ => by
      obtain_dep ⟨r,ar,xr⟩ := readU a x ax
      obtain_dep ⟨s,bs,ys⟩ := readU b y by₀
      exact (atom a b r s ar bs).trans (elem.relation_l I Z hw code₀ model xr ys).symm)
    obtain_dep ⟨h,eh,ch⟩ := smap_comp_l I Z eu elem
    refine ⟨h,eh,fun x y => (ch x y).trans ?_⟩
    constructor
    · rintro ⟨hx,b,xb,by₀⟩
      obtain_dep ⟨z,xz,bz⟩ := readU x b xb
      exact (spec x y).mp (elem.1.1.1.2 b z y bz by₀ ▸ xz)
    · rintro ⟨hx,xy⟩
      obtain_dep ⟨b,_,xb⟩ := fu.2.2 x hx
      obtain_dep ⟨z,xz,bz⟩ := readU x b xb
      exact ⟨hx,b,xb,ik.1.1.2 x z y xz ((spec x y).mpr ⟨hx,xy⟩) ▸ bz⟩
  intro i j c₀ X₀ S₀ c₁ X₁ S₁ a b ij
  obtain_dep ⟨k₀,e₀,r₀⟩ := cone i c₀ X₀ S₀ a
  obtain_dep ⟨k₁,e₁,r₁⟩ := cone j c₁ X₁ S₁ b
  let ρ : Env M 2 := ⟨Fin.cases F (fun _ => X₁),fun _ => F⟩
  let φ : BinarySchema 2 := {code := closedₛ .conj (.mem .newest (.bound 3)) (rd_entry0_m (.bound 1) .newest (.bound 2))}
  have read x y : φ.denote ρ x y ↔ M.mem y X₁ ∧ Rd_entry_d x y F := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨l,fl,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := X₀) (target := X₁) (by
    intro x hx
    obtain_dep ⟨y,yj,xy⟩ := sys.total x i j ((a.2.1 x).mp hx).2 ij
    exact ⟨y,(read x y).mpr ⟨(b.2.1 y).mpr ⟨(sys.index.bound_l yj).1,yj⟩,xy⟩⟩) (by
    intro x _ y z xy xz
    obtain_dep ⟨hy,xy⟩ := (read x y).mp xy
    obtain_dep ⟨hz,xz⟩ := (read x z).mp xz
    exact sys.unique x y z j ((b.2.1 y).mp hy).2 ((b.2.1 z).mp hz).2 xy xz)
    (fun x y _ xy => ((read x y).mp xy).1)
  have table x y := (graph x y).trans (and_congr_right fun _ => read x y)
  refine ⟨l,smap_factor_l I Z e₀ e₁ fl (fun x y z xy yz => ?_),table⟩
  obtain_dep ⟨hx,hy,xy⟩ := (table x y).mp xy
  obtain_dep ⟨w,_,xw⟩ := limit.projection.2.1 x ((a.2.1 x).mp hx).1
  exact (r₀ x z).mpr ⟨hx,limit.commute_l sys xy xw ((r₁ y z).mp yz).2 ▸ xw⟩

end YesMetaZFC.SetTheory.LargeCardinal

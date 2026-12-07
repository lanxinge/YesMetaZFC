import YesMetaZFC.SetTheory.Pmax.Closure.LimitArchive
import YesMetaZFC.SetTheory.Pmax.Closure.CollapsedHistory
import YesMetaZFC.SetTheory.Pmax.Closure.LimitPairRows

/-! # 通过较晚行的原始极限证明较早行的原始直极限良基 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 从实际的双行阶段图和其中一份原档案得到较早行的良基直极限。
    较晚极限先只解码临界初段和 HC，再用原条件可迭代性处理整个较早行。 -/
theorem cl_paired_limit_archive_l
    {ω Ω z α T N G N' G' A F H t δ a E F₀ N₀ J₀ X₀ i l Y L W J d S : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (lim : M.IsLimitOrdinal α) (αΩ : α = Ω ∨ M.mem α Ω)
    (small : It_diagram_d I ω α T N G) (large : It_diagram_d I ω α T N' G')
    (lin : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (pair : Il_pair_rows_d I α N G N' G' A F)
    (hh : M.IsSetFunction I H) (dom : M.IsDomainOf I α H)
    (smallHeight : ∀ i k, Rd_entry_d i k H → M.mem k Ω)
    (strict : ∀ i l k h, M.mem i l → Rd_entry_d i k H → Rd_entry_d l h H → M.mem k h)
    (theory : ∀ i c k, Rd_entry_d i c N' → Rd_entry_d i k H →
      ∃ W S, ∃ src : Smem_d I c W S, M.TransitiveSet W ∧
        ∃ kW : (smdl_structure_l I (R := S) src.1.2.1).Models KP,
          let D := smdl_structure_l I (R := S) src.1.2.1
          Sep_schema_d D ∧ ∃ wW : M.mem ω W, ∃ bW : M.mem k W,
            D.IsOmega ⟨ω,wW⟩ ∧ D.IsHartogsNumber (kp_pair_l kW) ⟨k,bW⟩ ⟨ω,wW⟩)
    (move : ∀ i l g k h, It_map_d G' i l g → Rd_entry_d i k H → Rd_entry_d l h H → Rd_entry_d k h g)
    (fix : ∀ i l g k, It_map_d G' i l g → Rd_entry_d i k H → ∀ x, M.mem x k → Rd_entry_d x x g)
    (stage : Cl_limit_row_table_d CM ω Ω z δ a E F₀ N₀ J₀ X₀) (ef : M.IsSetFunction I E)
    (il : M.mem i l) (iy : Rd_entry_d i Y N₀) (iL : Rd_entry_d i L J₀)
    (lw : Rd_entry_d l W N₀) (lJ : Rd_entry_d l J J₀)
    (tk : Rd_entry_d t δ H) (ty : Rd_entry_d t Y A) (td : Rd_entry_d t d N')
    (sw : Smem_d I d W S) :
    ∃ T₁ A₁ p₁ S₁ R₁ q c X R P, ∃ cone : It_cone_d I ω α N G c X R P,
      It_system_d α T₁ N G A₁ p₁ S₁ R₁ ∧ Di_limit_d A₁ p₁ S₁ R₁ q X R ∧
      WellFounded (smdl_structure_l I (R := R) cone.model.2.1).mem ∧
      ∃ β p, ∃ root : Co_pmax_condition_d Z ω Ω z p, ∃ T₀ N₁ G₁ H₁ Y₁ d₁ U₁ F₁ r,
        (∀ b, M.mem b β ↔ ∃ i k, Rd_entry_d i k H ∧ M.mem b k) ∧
        Rd_entry_d i p E ∧ M.IsLimitOrdinal β ∧
        Co_trans_history_d Z ω z root.c root.k.val root.J.val β T₀ N₁ G₁ H₁ ∧
        It_cone_d I ω β N₁ G₁ d₁ Y₁ U₁ F₁ ∧ M.IsSetBijectionFromTo I r X Y₁ ∧
        ∃ C' e' s α' T' N' G' a' R' P',
          Wc_iso_d X R C' s ∧ It_comp_d r e' s ∧ M.SuccessorOf α' β ∧
          Co_trans_history_d Z ω z root.c root.k.val root.J.val α' T' N' G' H₁ ∧
          Rd_entry_d β a' N' ∧ Smem_d I a' C' R' ∧ It_cone_d I ω β N₁ G₁ a' C' R' P' ∧
          ∃ f a J, It_map_d G' z β f ∧ Rd_entry_d root.k.val β f ∧
            Rd_entry_d root.a.val a f ∧ Rd_entry_d root.J.val J f ∧
            ∃ c' V' P'', Smem_d I c' C' V' ∧ It_cone_d I ω α N G c' C' V' P'' := by
  have branch := cl_linear_branch_l Z.1 small.order lin
  obtain_dep ⟨T₁,A₁,p₁,S₁,R₁,q,c,X,R,_,sys,elem,raw,mdl⟩ := it_branch_data_l Z hw small branch lim.2.1
  obtain_dep ⟨u,ui,ur⟩ := smap_identity_l I Z (c := c) (X := X) hw
  obtain_dep ⟨P,_,cone,_,_,_⟩ := it_limit_cone_l Z hw small branch.subset sys elem raw mdl mdl ui
    (fun x hx => ⟨x,hx,(ur x x).mpr ⟨hx,rfl⟩⟩)
  obtain_dep ⟨_,_,_,_,_,_,e,V,U,P',m,B,β,g,big,_,_,_,_,mark,below,initial,height,ord,crit,names,kp,o,_,oe,_,_,_,core⟩ :=
    cl_simultaneous_limit_hc_l Z wf hw lim large lin dom theory move fix
  obtain_dep ⟨y,C,b,V',r,_,markY,readC,sub,bij,comparison,_⟩ :=
    il_pair_cones_l Z hw small large branch pair cone big
  have tα := (dom t).mpr ⟨δ,tk⟩
  obtain_dep ⟨f,tf⟩ := (big.domain t).mp tα
  have em := big.elementary t f d W S tf td sw.1
  obtain_dep ⟨_,_,_,p,r₀,v,ip,hc,rW,tuple,cert,vy,_⟩ := stage.link il iy iL lw lJ
  obtain_dep ⟨p',root,_,_,ip',_,_,_,_,_⟩ := stage.row i Y L iy iL
  have eq := ef.2 i p' p ip' ip
  subst p'
  obtain_dep ⟨d',S',Q,work,sep,ωW,nw,hδ⟩ := stage.theory l W J lw lJ
  obtain ⟨rfl,rfl⟩ := smem_unique_l I Z.1 work.model sw
  have owned := Rt_tuple_d.members_l tuple work.transitive rW
  have readOrd n u (hn : M.mem n δ) (nu : Rd_entry_d n u f) : Rd_entry_d u n g :=
    (names u n).mpr ⟨t,f,δ,tf,tk,hn,nu⟩
  obtain_dep ⟨w,D₀,V₀,σ,T₀,N₁,G₁,H₁,d₁,U₁,F₁,img,check,βlim,hist,scope,zσ,kσ,Jσ,aσ,kentry,pre,cut,ordinary,legs⟩ :=
    cl_limit_archive_history_l Z wf hw zero root work cert owned hc sep ωW nw hδ big.model em kp
      (mark t δ f tk tf) initial below crit readOrd o oe core (vy.symm ▸ markY t Y f ty tf)
      (fun x => (readC x).trans ⟨fun r => ⟨(big.model.2.2.2 x y r).1,r⟩,And.right⟩)
  obtain_dep ⟨low,top⟩ := cl_limit_height_bounds_l CM hw hΩ lim hh dom smallHeight strict ord height
  have βΩ := αΩ.elim (fun eq => Or.inl (top eq)) (fun aΩ => Or.inr (low aΩ))
  have well := cl_archive_terminal_wf_l Z hw βlim hΩ.1 βΩ root.iterable hist ordinary cut
  let D := smdl_structure_l I (R := R) cone.model.2.1
  have hit (x : D.Domain) := bij.1.1.2.2 x.val x.property
  let emb (x : D.Domain) : {y // M.mem y C} := ⟨Classical.choose (hit x),(Classical.choose_spec (hit x)).1⟩
  have compat {x y : D.Domain} (xy : D.mem x y) : Rd_entry_d (emb x).val (emb y).val U :=
    ((sub.relation (emb x).val (emb y).val).mp
      ((comparison.relation_l I Z hw cone.model sub.target
        (Classical.choose_spec (hit x)).2 (Classical.choose_spec (hit y)).2).mp xy)).2.2
  have wellSmall : WellFounded D.mem := Subrelation.wf (fun h => compat h) (InvImage.wf emb well)
  let M' := smdl_structure_l I (R := U) big.model.2.1
  have wy : (w 12).val = y := em.1.1.1.2 _ _ _ (img 12) (vy.symm ▸ markY t Y f ty tf)
  have chart : Co_member0_d (w 11) (w 12) (w 13) := check.2.2.2.2.1
  have trans := ((co_member0_iff_l kp).mp chart).1
  let inV (x : M.Domain) (xc : M.mem x C) : M'.Domain := ⟨x,sub.subset x xc⟩
  have inside (x : M.Domain) (xc : M.mem x C) : M'.mem (inV x xc) (w 12) :=
    show Rd_entry_d x (w 12).val U from wy.symm ▸ (readC x).mp xc
  have ext : Wc_ext_d C U := by
    intro x xc y yc eq
    refine congrArg Subtype.val (kp.1.eq_of_same_members (inV x xc) (inV y yc) (fun a => ?_))
    exact ⟨fun ax => (eq a.val ((readC a.val).mpr (wy ▸ trans (inV x xc) (inside x xc) a ax))).mp ax,
      fun ay => (eq a.val ((readC a.val).mpr (wy ▸ trans (inV y yc) (inside y yc) a ay))).mpr ay⟩
  obtain_dep ⟨Y',e',collapse⟩ := wc_iso_exists_l K (ZF.separates_l Z) (cl_wf_rel_of_well_l well) ext
  obtain_dep ⟨s,sf,sread⟩ := ZF.exists_compositionFunction Z I bij.1.1 (fn0_function_l K collapse.function)
  have read x a : Rd_entry_d x a s ↔ ∃ u, Rd_entry_d x u r ∧ Rd_entry_d u a e' :=
    (sread x a).trans (and_iff_right_of_imp fun ⟨_,xu,_⟩ => bij.1.1.input_mem_of_pairMember xu)
  have iso : Wc_iso_d X R Y' s := by
    refine ⟨collapse.transitive,fn0_of_function_l K sf,?_,?_,?_⟩
    · intro a aY
      obtain_dep ⟨u,uc,ua⟩ := collapse.onto a aY
      obtain_dep ⟨x,xx,xu⟩ := bij.2 u uc
      exact ⟨x,xx,(read x a).mpr ⟨u,xu,ua⟩⟩
    · intro x _ z _ a _ xa za
      obtain_dep ⟨u,xu,ua⟩ := (read x a).mp xa
      obtain_dep ⟨v,zv,va⟩ := (read z a).mp za
      have uv := (collapse.bijection_l K).1.2 u v a ua va
      exact bij.1.2 x z v (uv ▸ xu) zv
    · intro x _ z _ a _ b _ xa zb
      obtain_dep ⟨u,xu,ua⟩ := (read x a).mp xa
      obtain_dep ⟨v,zv,vb⟩ := (read z b).mp zb
      have ⟨uc,aY⟩ := collapse.function.bound_l ua
      have ⟨vc,bY⟩ := collapse.function.bound_l vb
      exact (comparison.relation_l I Z hw cone.model sub.target xu zv).trans
        ((sub.relation u v).trans ((and_iff_right uc).trans ((and_iff_right vc).trans
          (collapse.member u uc v vc a aY b bY ua vb))))
  obtain_dep ⟨α',T',N',G',a',R',P',len,new,last,sm,lastCone,_,tip⟩ :=
    cl_history_collapse_terminal_l Z hw βlim hist ordinary cut collapse
  have zβ := (hist.diagram.model_domain z).mpr ⟨root.c,hist.first⟩
  obtain_dep ⟨u,zu⟩ := (ordinary.domain z).mp zβ
  obtain_dep ⟨j,c₀,X₁,S₀,f₀,_,_,_,jf,jz,d₀,Y₀,V₁,_,_,_,zd,_,m₀,leg⟩ := legs.read z u zu
  have jw : j = w 6 := Subtype.ext ((scope.iso.bijection_l K).1.2 _ _ _ jz zσ)
  have fEq : f₀ = w 14 := cl_archive_leg_unique_l kp check.1 (jw ▸ jf)
    (show It_map0_d (w 4) (w 6) (w 10) (w 14) from check.2.2.2.2.2.1)
  have dEq := hist.diagram.model_function.2 z d₀ root.c zd hist.first
  have eqY := (smdl_unique_l I (dEq ▸ m₀).1 root.src.1).1
  have edge {x : M.Domain} {b y : M'.Domain} (hx : M.mem x root.D)
      (bx : Rd_entry_d b.val x σ) (by₀ : Rd_entry_d b y (w 14)) : Rd_entry_d x y.val u :=
    (leg.read x y.val).mpr ⟨eqY.symm ▸ hx,y.property,b,bx,fEq.symm ▸ by₀⟩
  have um := edge root.k.property kσ kentry
  have ua := edge root.a.property aσ (show Rd_entry_d (w 16) (w 17) (w 14) from check.2.2.2.2.2.2.2.1)
  have uJ := edge root.J.property Jσ (show Rd_entry_d (w 8) (w 15) (w 14) from check.2.2.2.2.2.2.1)
  have mC := leg.fn.output_mem_of_pairMember um
  have wm : (w 10).val = m := em.1.1.1.2 δ _ _ (cert.2.2.1 ▸ img 10) (mark t δ f tk tf)
  have mid : Cl_initial_d C V U := ⟨sub.subset,fun x xc y yV rel =>
    (readC y).mpr (wy ▸ trans (inV x xc) (inside x xc) ⟨y,yV⟩ rel)⟩
  obtain_dep ⟨me,_⟩ := cl_collapse_section_l Z big.model.2.1 mid collapse initial crit (w 10) mC
    (fun x => (below x).trans (and_congr_right fun _ => wm.symm ▸ Iff.rfl))
  obtain_dep ⟨a,_,ae⟩ := collapse.function.2.1 _ (leg.fn.output_mem_of_pairMember ua)
  obtain_dep ⟨J,_,Je⟩ := collapse.function.2.1 _ (leg.fn.output_mem_of_pairMember uJ)
  obtain_dep ⟨g,zg⟩ := new.leg_l Z len.predecessor_mem (.inr zβ)
  obtain_dep ⟨v,zv,comp⟩ := (tip z g zβ).mp zg
  have veq := ordinary.function.2 z v u zv zu
  subst v
  obtain_dep ⟨c',V',P'',sm',con',_⟩ := cl_cone_collapse_l Z hw small cone iso
  exact_pack ⟨T₁,A₁,p₁,S₁,R₁,q,c,X,R,P,cone,sys,raw,wellSmall,
    β,p,root,T₀,N₁,G₁,H₁,C,d₁,U₁,F₁,r,height,ip,βlim,hist,ordinary,bij,
    Y',e',s,α',T',N',G',a',R',P',iso,⟨sf.1.1,read⟩,len,new,last,sm,lastCone,g,a,J,zg,
    (comp.2 _ _).mpr ⟨_,um,me⟩,(comp.2 _ _).mpr ⟨_,ua,ae⟩,(comp.2 _ _).mpr ⟨_,uJ,Je⟩,c',V',P'',sm',con'⟩

/-- 各阶段的真实行表和两列的共同过渡箭头已给出时，直接取得该行的良基极限和完整普通历史。
    内部计数、源理论和较晚行所存档案均从阶段行表读取。 -/
theorem cl_limit_row_from_tables_l
    {ω Ω z α T N G N' G' J H E i l : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (lim : M.IsLimitOrdinal α) (αΩ : α = Ω ∨ M.mem α Ω)
    (small : It_diagram_d I ω α T N G) (large : It_diagram_d I ω α T N' G')
    (lin : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (common : ∀ t s f g, It_map_d G t s f → It_map_d G' t s g → ∃ j, It_map_d J t s j ∧
      ∀ c X R d Y S, Rd_entry_d t c N → Rd_entry_d t d N' →
        Smdl_d I c X R → Smdl_d I d Y S →
        (∀ x y, Rd_entry_d x y f ↔ M.mem x X ∧ Rd_entry_d x y j) ∧
        (∀ x y, Rd_entry_d x y g ↔ M.mem x Y ∧ Rd_entry_d x y j))
    (images : ∀ t s j c X R d Y S, It_map_d J t s j → Rd_entry_d t c N → Rd_entry_d s d N →
      Smdl_d I c X R → Smdl_d I d Y S → Rd_entry_d X Y j)
    (hh : M.IsSetFunction I H) (dom : M.IsDomainOf I α H)
    (smallHeight : ∀ i k, Rd_entry_d i k H → M.mem k Ω)
    (strict : ∀ i l k h, M.mem i l → Rd_entry_d i k H → Rd_entry_d l h H → M.mem k h)
    (move : ∀ i l g k h, It_map_d G' i l g → Rd_entry_d i k H → Rd_entry_d l h H → Rd_entry_d k h g)
    (fix : ∀ i l g k, It_map_d G' i l g → Rd_entry_d i k H → ∀ x, M.mem x k → Rd_entry_d x x g)
    (ef : M.IsSetFunction I E) (il : M.mem i l)
    (stage : ∀ t, M.mem t α → ∃ δ a F₀ N₀ J₀ X₀, Cl_limit_row_table_d CM ω Ω z δ a E F₀ N₀ J₀ X₀ ∧
      Rd_entry_d t δ H ∧ ∃ Y L W J₀' c R d S, Rd_entry_d i Y N₀ ∧ Rd_entry_d i L J₀ ∧
      Rd_entry_d l W N₀ ∧ Rd_entry_d l J₀' J₀ ∧
      Rd_entry_d t c N ∧ Smem_d I c Y R ∧ Rd_entry_d t d N' ∧ Smem_d I d W S) :
    ∃ T₁ A₁ p₁ S₁ R₁ q c X R P, ∃ cone : It_cone_d I ω α N G c X R P,
      It_system_d α T₁ N G A₁ p₁ S₁ R₁ ∧ Di_limit_d A₁ p₁ S₁ R₁ q X R ∧
      WellFounded (smdl_structure_l I (R := R) cone.model.2.1).mem ∧
      ∃ β p, ∃ root : Co_pmax_condition_d Z ω Ω z p, ∃ C e α' T' N' G' H' a' R',
        (∀ b, M.mem b β ↔ ∃ i k, Rd_entry_d i k H ∧ M.mem b k) ∧
        Rd_entry_d i p E ∧ M.IsLimitOrdinal β ∧ Wc_iso_d X R C e ∧ M.SuccessorOf α' β ∧
        Co_trans_history_d Z ω z root.c root.k.val root.J.val α' T' N' G' H' ∧
        Rd_entry_d β a' N' ∧ Smem_d I a' C R' ∧
        ∃ f a J, It_map_d G' z β f ∧ Rd_entry_d root.k.val β f ∧
          Rd_entry_d root.a.val a f ∧ Rd_entry_d root.J.val J f ∧
          ∃ c' V' P'', Smem_d I c' C V' ∧ It_cone_d I ω α N G c' C V' P'' := by
  have rows t c X R d Y S (tc : Rd_entry_d t c N) (td : Rd_entry_d t d N')
      (mx : Smdl_d I c X R) (my : Smdl_d I d Y S) :
      Smem_d I c X R ∧ Smem_d I d Y S ∧ M.mem X Y ∧ M.MemberSubset X Y := by
    obtain_dep ⟨δ,a,F₀,N₀,J₀,X₀,table,_,V,L,W,J',c₀,R₀,d₀,S₀,iv,iL,lw,lJ,tc₀,sv,td₀,sw⟩ :=
      stage t ((small.model_domain t).mpr ⟨c,tc⟩)
    have ec := small.model_function.2 t c₀ c tc₀ tc
    have ed := large.model_function.2 t d₀ d td₀ td
    subst c₀ d₀
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I sv.1 mx
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I sw.1 my
    exact ⟨sv,sw,(table.link il iv iL lw lJ).1,table.nested_l CM il iv lw⟩
  obtain_dep ⟨A,F,pair,mark,_⟩ := cl_limit_pair_rows_l CM hw small large rows common images
  have theory t c k (tc : Rd_entry_d t c N') (tk : Rd_entry_d t k H) :
      ∃ W S, ∃ src : Smem_d I c W S, M.TransitiveSet W ∧
        ∃ kp : (smdl_structure_l I (R := S) src.1.2.1).Models KP,
          let D := smdl_structure_l I (R := S) src.1.2.1
          Sep_schema_d D ∧ ∃ wW : M.mem ω W, ∃ bW : M.mem k W,
            D.IsOmega ⟨ω,wW⟩ ∧ D.IsHartogsNumber (kp_pair_l kp) ⟨k,bW⟩ ⟨ω,wW⟩ := by
    obtain_dep ⟨δ,a,F₀,N₀,J₀,X₀,table,tδ,Y,L,W,J',_,_,d,S,_,_,lw,lJ,_,_,td,sw⟩ :=
      stage t ((large.model_domain t).mpr ⟨c,tc⟩)
    have ek := hh.2 t δ k tδ tk
    have ed := large.model_function.2 t d c td tc
    subst δ d
    obtain_dep ⟨d,S',Q,work,sep,ωW,nw,height⟩ := table.theory l W J' lw lJ
    obtain ⟨rfl,rfl⟩ := smem_unique_l I Z.1 work.model sw
    exact_pack ⟨W,_,sw,work.transitive,work.kp,sep,ωW,work.kappa_mem,nw,height⟩
  obtain_dep ⟨t,ht⟩ := lim.2.1
  obtain_dep ⟨δ,a,F₀,N₀,J₀,X₀,table,tk,Y,L,W,J',c,R,d,S,iy,iL,lw,lJ,tc,sy,td,sw⟩ := stage t ht
  obtain_dep ⟨T₁,A₁,p₁,S₁,R₁,q,c',X,R',P,cone,sys,raw,well,β,p,root,_,_,_,H',_,_,_,_,_,height,ip,βlim,
    _,_,_,C,_,e,α',T',N',G',a',R'',_,iso,_,len,hist,last,sm,_,params⟩ :=
    cl_paired_limit_archive_l CM wf hw zero hΩ lim αΩ small large lin pair hh dom smallHeight strict theory move fix
      table ef il iy iL lw lJ tk (mark t c Y R tc sy.1) td sw
  exact_pack ⟨T₁,A₁,p₁,S₁,R₁,q,c',X,R',P,cone,sys,raw,well,β,p,root,C,e,α',T',N',G',H',a',R'',
    height,ip,βlim,iso,len,hist,last,sm,params⟩

end YesMetaZFC.SetTheory.Pmax

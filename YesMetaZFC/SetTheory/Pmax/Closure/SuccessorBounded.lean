import YesMetaZFC.SetTheory.Pmax.Closure.BoundedRepresentatives
import YesMetaZFC.SetTheory.Pmax.Iteration.SuccessorIdentityClass
import YesMetaZFC.SetTheory.Ideal.WeakWellFounded
import YesMetaZFC.Model.Forcing.Ground.WeakOrdinals
import YesMetaZFC.Model.Forcing.Ground.WeakNameImage
import YesMetaZFC.SetTheory.Collapse.RelationMap

/-! # 实际后继的临界像以下恰由源内临界长函数表示 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal FilterZF Ideal Model.Forcing Model.SmallGraph
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private theorem cl_identity_family_l {c X R κ t G : M.Domain}
    (src : Smem_d I c X R) (tr : M.TransitiveSet X) (kX : M.mem κ X)
    (kp : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (ft : Fn0_d κ X t)
    (coord : ∀ x y, Rd_entry_d x y t ↔ M.mem x κ ∧ x = y)
    (family : Il_rel_family_d (E := κ) (t := t) Z src.1 kX G) :
    ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d κ X f := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let e : L.Domain → M.Domain := Subtype.val
  let k : L.Domain := ⟨κ,kX⟩
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I src tr
  have entry := image_entry_iff_l e ei full (KP.exists_pair kp) Z.1
  have fn (B f : L.Domain) : Fn0_d k B f ↔ Fn0_d κ B.val f.val := by
    let ρ : Env L 3 := ⟨fun i => [k,B,f].get i,fun _ => f⟩
    exact (fn0_sat_l kp.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((delta0_image_l e ei full (fn0_delta_l (.bound 0 : Term 3) (.bound 1) (.bound 2)) ρ).trans
        (fn0_sat_l Z.1 ..))
  intro g
  constructor
  · intro hg
    obtain_dep ⟨gf,B,f,bf,chart⟩ := (family g).mp hg
    have equal : g = f.val := gf.ext_l Z.1 (((fn B f).mp bf).mono_target_l (tr B.val B.property))
      (fun i iκ => by
        obtain_dep ⟨x,_,ix⟩ := gf.2.1 i iκ
        let i₀ : L.Domain := ⟨i,tr κ kX i iκ⟩
        let x₀ : L.Domain := ⟨x,(gf.bound_l ix).2⟩
        exact ⟨x,ix,(entry i₀ x₀ f).mp
          (((rc_graph_native_l I src.1.2.1 kp.1 ft gf f).mp chart i i₀ x₀
            ((coord i i).mpr ⟨iκ,rfl⟩)).mp ix)⟩)
    exact ⟨equal.symm ▸ f.property,gf⟩
  · rintro ⟨gX,gf⟩
    let g₀ : L.Domain := ⟨g,gX⟩
    obtain_dep ⟨B,range⟩ := rd_fun_exists_l kp .range g₀ g₀ g₀
    let ρ : Env L 2 := ⟨Fin.cases g₀ (fun _ => B),fun _ => g₀⟩
    have ran : Rd_fun_d .range g g g B.val :=
      (rd_graph_sat_l K (image_env_l e ρ) .range (.bound 0) (.bound 0) (.bound 0) (.bound 1)).mp
        ((delta0_image_l e ei full (rd_graph_delta_l .range (.bound 0 : Term 2)
          (.bound 0) (.bound 0) (.bound 1)) ρ).mp ((rd_graph_sat_l kp ρ .range ..).mpr range))
    refine (family g).mpr ⟨gf,B,g₀,(fn B g₀).mpr (gf.retarget_l fun i x ix => ?_),
      (rc_graph_native_l I src.1.2.1 kp.1 ft gf g₀).mpr ?_⟩
    · obtain_dep ⟨p,c,pg⟩ := ix
      exact (ran x).mpr ⟨i,p,c,pg⟩
    · intro i x y ix
      exact ((coord i x.val).mp ix).2 ▸ (entry x y g₀).symm

/-- 原行的 κ 值代表恰好给出真实后继中 j(κ) 以下的全部序数。
    比较只读真实泛型滤子中的大集，值图保留原后继箭头。 -/
theorem cl_successor_ordinal_quotient_l {ω c X R κ J H a Y S j ζ F : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d I c X R) (dst : Smem_d I a Y S)
    (tr : M.TransitiveSet X) (trY : M.TransitiveSet Y) (kX : M.mem κ X)
    (kp : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1))
    (th : Sc_theory_d I ω X R) (unif : Sc_uniform_d I ω X R κ)
    (succ : Il_succ_d I ω c X R κ J H a Y S j) (oκ : M.IsOrdinal κ)
    (ne : ∃ z, M.mem z κ) (kζ : Rd_entry_d κ ζ j)
    (pool : ∀ f, M.mem f F ↔ M.mem f X ∧ Fn0_d κ κ f) :
    M.IsOrdinal ζ ∧ ∃ V, Fn0_d F ζ V ∧
      (∀ v, M.mem v ζ → ∃ f, M.mem f F ∧ Rd_entry_d f v V) ∧
      ∀ f g v w, Rd_entry_d f v V → Rd_entry_d g w V → (M.mem v w ↔
        ∃ B, M.mem B H ∧ ∀ i, M.mem i B → ∃ x y, Rd_entry_d i x f ∧ Rd_entry_d i y g ∧ M.mem x y) := by
  obtain_dep ⟨q,D,t,Q,U,b,G,p,C,T,j₀,ν,cut,coord,gen,power,_,bij,rename,comp⟩ :=
    il_succ_normalize_l Z hw src.1 kX kp th unif succ
  have de : D = κ := Z.1.eq_of_same_members D κ fun i =>
    (cut i).trans ((src.2 i κ).trans ⟨fun h => h.2.2,fun h => ⟨tr κ kX i h,kX,h⟩⟩)
  subst D
  obtain_dep ⟨ft,_,_,ultra,trace,raw⟩ := il_rel_ultra_read_l Z hw src.1 kX kp th unif power
  have family := cl_identity_family_l Z src tr kX kp ft coord raw.family
  have filter (B : M.Domain) : M.mem B U ↔ M.mem B H := by
    have sub {A} (aH : M.mem A H) : M.MemberSubset A κ := by
      have aX := gen.2.1 A aH
      have aQ := (gen.2.2.2.1 A aH).1
      intro i ia
      have iX := tr A aX i ia
      exact ((src.2 i κ).mp (((gen.2.2.1 A aX).mp aQ).1 i iX
        ((src.2 i A).mpr ⟨iX,aX,ia⟩))).2.2
    constructor
    · intro bU
      obtain_dep ⟨A,aH,hit⟩ := (trace B).mp bU
      exact (il_identity_trace_l Z src tr cut coord (gen.2.1 A aH) kX (sub aH) hit).symm ▸ aH
    · intro bH
      refine (trace B).mpr ⟨B,bH,fun i => ⟨?_,?_⟩⟩
      · intro ib
        have ik := sub bH i ib
        exact ⟨ik,i,(coord i i).mpr ⟨ik,rfl⟩,(src.2 i B).mpr
          ⟨tr κ kX i ik,gen.2.1 B bH,ib⟩⟩
      · rintro ⟨_,x,ix,xb⟩
        exact ((coord i x).mp ix).2.symm ▸ ((src.2 x B).mp xb).2.2
  have ζY := (succ.arrow_l Z).2.1.1.output_mem_of_pairMember kζ
  have oz := Smap_d.ordinal_l Z hw tr trY src dst (succ.arrow_l Z).2 kζ oκ
  obtain_dep ⟨r,kj,rζ⟩ := (comp.2 κ ζ).mp kζ
  obtain_dep ⟨_,cst,cG,constant,cr⟩ := (raw.rows κ r).mp kj
  have point {f g : M.Domain} (ff : Fn0_d κ X f) (gf : Fn0_d κ X g) :
      Rp_rel_d I X U R f g ↔
        ∃ B, M.mem B H ∧ ∀ i, M.mem i B → ∃ x y, Rd_entry_d i x f ∧ Rd_entry_d i y g ∧ M.mem x y := by
    constructor
    · rintro ⟨B,bU,lt⟩
      exact ⟨B,(filter B).mp bU,fun i ib => by
        obtain_dep ⟨x,_,y,_,ix,iy,xy⟩ := lt i ib
        exact ⟨x,y,ix,iy,((src.2 x y).mp xy).2.2⟩⟩
    · rintro ⟨B,bH,lt⟩
      refine ⟨B,(filter B).mpr bH,fun i ib => ?_⟩
      obtain_dep ⟨x,y,ix,iy,xy⟩ := lt i ib
      have xX := (ff.bound_l ix).2
      have yX := (gf.bound_l iy).2
      exact_pack ⟨x,xX,y,yX,ix,iy,(src.2 x y).mpr ⟨xX,yX,xy⟩⟩
  have calcRel {f g v w x y} (fx : Rd_entry_d f x p) (gy : Rd_entry_d g y p)
      (xv : Rd_entry_d x v ν) (yw : Rd_entry_d y w ν) :
      M.mem v w ↔ Rp_rel_d I X U R f g := by
    have vY := rename.1.1.output_mem_of_pairMember xv
    have wY := rename.1.1.output_mem_of_pairMember yw
    exact (⟨fun lt => (dst.2 v w).mpr ⟨vY,wY,lt⟩,fun lt => ((dst.2 v w).mp lt).2.2⟩ :
      M.mem v w ↔ Rd_entry_d v w S).trans
      ((rename.relation_l I Z hw raw.model.code dst.1 xv yw).symm.trans
        (raw.model.relation f g x y fx gy))
  have toX (f : M.Domain) (fn : Fn0_d κ κ f) := fn.mono_target_l (tr κ kX)
  have repr f (fF : M.mem f F) : ∃ x v, Rd_entry_d f x p ∧ Rd_entry_d x v ν ∧ M.mem v ζ := by
    obtain_dep ⟨fX,ff⟩ := (pool f).mp fF
    have fG := (family f).mpr ⟨fX,toX f ff⟩
    obtain_dep ⟨x,xC,fx⟩ := raw.model.map.projection.2.2 f fG
    obtain_dep ⟨v,_,xv⟩ := bij.1.1.2.2 x xC
    have lt : Rp_rel_d I X U R f cst := by
      refine ⟨κ,ultra.base.top,fun i ik => ?_⟩
      obtain_dep ⟨z,zκ,iz⟩ := ff.2.1 i ik
      exact_pack ⟨z,tr κ kX z zκ,κ,kX,iz,constant i ik,(src.2 z κ).mpr ⟨tr κ kX z zκ,kX,zκ⟩⟩
    exact ⟨x,v,fx,xv,(calcRel fx cr xv rζ).mpr lt⟩
  -- 比较图的两段均来自规范商投影及其原目标换码。
  let ψ : BinarySchema 4 := {code := closedₛ .conj (.mem .newest (.bound 2)) (Formula.existsMem (.bound 3)
    (.conj (rd_entry0_m (.bound 2) .newest (.bound 5)) (rd_entry0_m .newest (.bound 1) (.bound 6))))}
  let η : Env M 4 := ⟨fun i => [ζ,C,p,ν].get i,fun _ => ν⟩
  have reads f v : ψ.denote η f v ↔ M.mem v ζ ∧ ∃ x, M.mem x C ∧ Rd_entry_d f x p ∧ Rd_entry_d x v ν := by
    simp only [ψ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨V,vf,rows⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ η (source := F) (target := ζ)
    (fun f hf => by
      obtain_dep ⟨x,v,fx,xv,hz⟩ := repr f hf
      exact ⟨v,(reads f v).mpr ⟨hz,x,raw.model.map.projection.output_mem_of_pairMember fx,fx,xv⟩⟩)
    (fun f _ v w ev ew => by
      obtain_dep ⟨_,x,_,fx,xv⟩ := (reads f v).mp ev
      obtain_dep ⟨_,y,_,fy,yw⟩ := (reads f w).mp ew
      exact bij.1.1.1.2 x v w xv ((raw.model.map.projection.1.2 f x y fx fy).symm ▸ yw))
    (fun f v _ h => ((reads f v).mp h).1)
  have tab f v := (rows f v).trans (and_congr_right fun _ => reads f v)
  refine ⟨oz,V,fn0_of_function_l K vf,?_,?_⟩
  · intro v vz
    obtain_dep ⟨x,xC,xv⟩ := bij.2 v (trY ζ ζY v vz)
    obtain_dep ⟨g,gx⟩ := (raw.model.map.range x).mp xC
    obtain_dep ⟨gX,gf⟩ := (family g).mp (raw.model.map.projection.input_mem_of_pairMember gx)
    obtain_dep ⟨B,bU,lt⟩ := (calcRel gx cr xv rζ).mp vz
    obtain ⟨z,zκ⟩ := ne
    have cover : Cl_kp_cover_d Z X := fun _ own => ⟨X,c,R,fun _ h => h,own,tr,src,kp,sep⟩
    obtain_dep ⟨f,fX,ff,agree⟩ := cl_clip_cover_l Z cover kX kX gX zκ gf
    have fF := (pool f).mpr ⟨fX,ff⟩
    have fG := (family f).mpr ⟨fX,toX f ff⟩
    obtain_dep ⟨y,_,fy⟩ := raw.model.map.projection.2.2 f fG
    have same : Rp_eq_d X U g f := by
      refine ⟨B,bU,fun i ib => ?_⟩
      obtain_dep ⟨s,sX,u,_,is,iu,su⟩ := lt i ib
      have uk : u = κ := (fn0_function_l K (raw.model.map.functions cst cG)).1.2 i u κ iu
        (constant i (ultra.base.bounds B bU i ib))
      exact ⟨s,sX,is,agree i s is (uk ▸ ((src.2 s u).mp su).2.2)⟩
    have e := (rp_kernel_l I Z.1 ultra.base raw.model.map gx fy).mpr same
    exact ⟨f,fF,(tab f v).mpr ⟨fF,vz,x,xC,e.symm ▸ fy,xv⟩⟩
  · intro f g v w fv gw
    obtain_dep ⟨fF,_,x,_,fx,xv⟩ := (tab f v).mp fv
    obtain_dep ⟨gF,_,y,_,gy,yw⟩ := (tab g w).mp gw
    exact (calcRel fx gy xv yw).trans (point (toX f ((pool f).mp fF).2) (toX g ((pool g).mp gF).2))

/-- 实际源泛型扩张坍塌同一比较关系。精确序数像是原后继的 j(κ)，由不增序数回到原行。 -/
theorem cl_successor_ordinal_extension_l {ω c X R κ J H a Y S j ζ F : M.Domain}
    (hw : M.IsOmega ω) (wf : _root_.WellFounded M.mem)
    (src : Smem_d I c X R) (dst : Smem_d I a Y S)
    (tr : M.TransitiveSet X) (trY : M.TransitiveSet Y) (kX : M.mem κ X) (jX : M.mem J X)
    (kp : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1))
    (th : Sc_theory_d I ω X R) (unif : Sc_uniform_d I ω X R κ)
    (succ : Il_succ_d I ω c X R κ J H a Y S j) (oκ : M.IsOrdinal κ)
    (ne : ∃ z, M.mem z κ) (kζ : Rd_entry_d κ ζ j) (fX : M.mem F X)
    (pool : ∀ f, M.mem f F ↔ M.mem f X ∧ Fn0_d κ κ f) :
    M.mem ζ X ∧
    let L := smdl_structure_l I (R := R) src.1.2.1
    ∃ (wfL : _root_.WellFounded L.mem) (Q W : L.Domain),
      Cond_order_d L Q W Q ∧ Generic_d L Q W Q (fun p => M.mem p.val H) ∧
      let E := ext_structure_l (il_weak_names_l kp wfL Q) (fun p => M.mem p.val H)
      ∃ (e : L.Domain → E.Domain) (D : E.Domain) (V : M.Domain),
        M.IsOrdinal ζ ∧ Fn0_d F ζ V ∧ (∀ v, M.mem v ζ → ∃ f, M.mem f F ∧ Rd_entry_d f v V) ∧
        (∀ x, (e x).val = ground_map_l L wfL x) ∧
        (∀ x y, E.mem y (e x) ↔ ∃ b, L.mem b x ∧ e b = y) ∧
        (∀ x : E.Domain, E.IsOrdinal x → ∃ α, L.IsOrdinal α ∧ e α = x) ∧
        Wf_rel_d (M := E) (e ⟨F,fX⟩) D ∧
        (∃ θ G : E.Domain, E.IsOrdinal θ ∧ Wc_map_d (e ⟨F,fX⟩) D θ G ∧
          θ.val = ground_map_l M wf ζ) ∧
        ∀ (f g : L.Domain) v w, Rd_entry_d f.val v V → Rd_entry_d g.val w V →
          (Rd_entry_d (M := E) (e f) (e g) D ↔ M.mem v w) := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let k : L.Domain := ⟨κ,kX⟩
  let C : L.Domain := ⟨F,fX⟩
  let l : L.Domain → M.Domain := Subtype.val
  have mem (x y : L.Domain) := smem_member_l I src.1 src.2 x y
  have wfL : _root_.WellFounded L.mem := Subrelation.wf (fun h => (mem _ _).mp h) (InvImage.wf l wf)
  have ent := image_entry_iff_l l (fun _ _ h => Subtype.ext h) (smem_full_l I src tr) (KP.exists_pair kp) Z.1
  obtain_dep ⟨oz,V,vf,onto,comp⟩ := cl_successor_ordinal_quotient_l Z hw src dst tr trY kX kp sep th unif succ oκ ne kζ pool
  obtain_dep ⟨q,_,_,_,_,_,_,_,_,_,_,_,h,_,_,_,_,_⟩ := succ
  obtain_dep ⟨Q,W,_,hX,_,order,gen⟩ := il_pos_generic_read_l Z src.1 kp kX jX h
  have O : Cond_order_d L Q W Q := ⟨fun p hp => (order p p).mpr ⟨hp,hp,fun _ hp => hp⟩,
    fun p q r hp _ hr pq qr => (order p r).mpr
      ⟨hp,hr,fun x hx => ((order q r).mp qr).2.2 x (((order p q).mp pq).2.2 x hx)⟩,
    fun _ _ no => (KP.mem_irrefl_d kp Q ((order _ _).mp no).2.1).elim⟩
  obtain_dep ⟨b,hb⟩ := gen.inhabited
  obtain_dep ⟨T,t⟩ := rd_fun_exists_l kp .mem k k k
  let E := ext_structure_l (il_weak_names_l kp wfL Q) (fun p => M.mem p.val H)
  obtain_dep ⟨e,D,old,full,_,rel⟩ := il_weak_comparison_name_l kp sep wfL (T := T) (C := C) O gen hb
  have compare (f g : L.Domain) v w (fv : Rd_entry_d f.val v V) (gw : Rd_entry_d g.val w V) :
      Rd_entry_d (e f) (e g) D ↔ M.mem v w := by
    have fF := (vf.bound_l fv).1
    have gF := (vf.bound_l gw).1
    refine (rel f g).trans ((and_iff_right ((mem f C).mpr fF)).trans
      ((and_iff_right ((mem g C).mpr gF)).trans (Iff.trans ?_ (comp f.val g.val v w fv gw).symm)))
    constructor
    · rintro ⟨A,aH,lt⟩
      refine ⟨A.val,aH,fun i hi => ?_⟩
      let i₀ : L.Domain := ⟨i,tr A.val A.property i hi⟩
      obtain_dep ⟨y,x,iy,ix,xy⟩ := lt i₀ ((mem i₀ A).mpr hi)
      exact ⟨x.val,y.val,(ent i₀ x f).mp ix,(ent i₀ y g).mp iy,(mem x y).mp ((cl_mem_graph_l kp t).mp xy).2.2⟩
    · rintro ⟨A,aH,lt⟩
      let A₀ : L.Domain := ⟨A,hX A aH⟩
      refine ⟨A₀,aH,fun i hi => ?_⟩
      obtain_dep ⟨x,y,ix,iy,xy⟩ := lt i.val ((mem i A₀).mp hi)
      have xκ := (((pool f.val).mp fF).2.bound_l ix).2
      have yκ := (((pool g.val).mp gF).2.bound_l iy).2
      let x₀ : L.Domain := ⟨x,tr κ kX x xκ⟩
      let y₀ : L.Domain := ⟨y,tr κ kX y yκ⟩
      exact ⟨y₀,x₀,(ent i y₀ g).mpr iy,(ent i x₀ f).mpr ix,
        (cl_mem_graph_l kp t).mpr ⟨(mem x₀ k).mpr xκ,(mem y₀ k).mpr yκ,(mem x₀ y₀).mpr xy⟩⟩
  have empty : ∃ t, Name_d L Q t := by
    obtain_dep ⟨s,hs⟩ := KP.exists_empty kp
    exact ⟨s,name_empty_l L (KP.exists_pair kp) Q s hs⟩
  have reflect (x : E.Domain) (o : E.IsOrdinal x) : ∃ α, L.IsOrdinal α ∧ e α = x := by
    obtain_dep ⟨α,oα,eq⟩ := weak_no_new_ordinals_l kp sep wfL empty (fun p => M.mem p.val H) x o
    exact ⟨α,oα,Subtype.ext ((old α).trans eq)⟩
  have well : Wf_rel_d (e C) D := by
    intro A sub witness
    let good v := ∃ f : L.Domain, E.mem (e f) A ∧ Rd_entry_d f.val v V
    have candidate : ∃ v, good v := by
      obtain_dep ⟨y,hy⟩ := witness
      obtain ⟨f,hf,rfl⟩ := (full C y).mp (sub y hy)
      obtain_dep ⟨v,_,fv⟩ := vf.2.1 f.val ((mem f C).mp hf)
      exact ⟨v,f,hy,fv⟩
    have least v (hv : good v) : ∃ v, good v ∧ ∀ w, M.mem w v → ¬ good w := by
      induction v using wf.induction with
      | h v ih =>
        by_cases h : ∃ w, M.mem w v ∧ good w
        · obtain_dep ⟨w,wv,hw⟩ := h
          exact ih w wv hw
        · exact ⟨v,hv,fun w wv hw => h ⟨w,wv,hw⟩⟩
    obtain_dep ⟨v,hv⟩ := candidate
    obtain_dep ⟨v,⟨f,hf,fv⟩,min⟩ := least v hv
    refine ⟨e f,hf,fun x hx lt => ?_⟩
    obtain ⟨g,hg,rfl⟩ := (full C x).mp (sub x hx)
    obtain_dep ⟨w,_,gw⟩ := vf.2.1 g.val ((mem g C).mp hg)
    exact min w ((compare g f w v gw fv).mp lt) ⟨g,hx,gw⟩
  let U := fun p : L.Domain => M.mem p.val H
  let N := il_weak_names_l kp wfL Q
  have kE : E.Models KP := il_weak_kp_l kp sep wfL O gen
  have sE : Sep_schema_d E := val_separation_l kp sep wfL (ground_setlike_l L) empty O gen
  obtain_dep ⟨θ,G,gf,gr,ran,tθ⟩ := wc_collapse_l kE sE well
  let i := ground_map_l M wf
  have pull (w : SG_set.{u}) {y : E.Domain} (h : w ∈ y.val) :
      ∃ x : E.Domain, E.mem x y ∧ x.val = w := ⟨⟨w,ext_transitive_l N U y.property h⟩,h,rfl⟩
  have pre (v : M.Domain) (vζ : M.mem v ζ) :
      ∃ f : L.Domain, L.mem f C ∧ Rd_entry_d f.val v V := by
    obtain_dep ⟨f,fF,fv⟩ := onto v vζ
    let a : L.Domain := ⟨f,tr F fX f fF⟩
    exact ⟨a,(mem a C).mpr fF,fv⟩
  have same v : ∀ (f : L.Domain) y, Rd_entry_d f.val v V → Rd_entry_d (e f) y G → y.val = i v := by
    induction v using wf.induction with
    | h v ih =>
      intro f y fv fy
      apply SG_set.ext
      intro z
      constructor
      · intro zy
        obtain ⟨w,h,rfl⟩ := pull z zy
        obtain_dep ⟨a,aF,af,aw⟩ := ((gr.2 (e f) y fy).2.2 w).mp h
        obtain ⟨g,gC,rfl⟩ := (full C a).mp aF
        obtain_dep ⟨u,_,gu⟩ := vf.2.1 g.val ((mem g C).mp gC)
        have uv := (compare g f u v gu fv).mp af
        exact (ground_map_full_l M wf v w.val).mpr ⟨u,uv,(ih u uv g w gu aw).symm⟩
      · intro zv
        obtain ⟨u,uv,rfl⟩ := (ground_map_full_l M wf v z).mp zv
        obtain_dep ⟨g,gC,gu⟩ := pre u (oz.transitive v (vf.bound_l fv).2 u uv)
        obtain_dep ⟨w,_,gw⟩ := gf.2.1 (e g) ((full C (e g)).mpr ⟨g,gC,rfl⟩)
        have wy := ((gr.2 (e f) y fy).2.2 w).mpr ⟨e g,(full C (e g)).mpr ⟨g,gC,rfl⟩,
          (compare g f u v gu fv).mpr uv,gw⟩
        change i u ∈ y.val
        change w.val ∈ y.val at wy
        exact (ih u uv g w gu gw) ▸ wy
  have exactθ : θ.val = i ζ := by
    apply SG_set.ext
    intro z
    constructor
    · intro hz
      obtain ⟨y,hy,rfl⟩ := pull z hz
      obtain_dep ⟨a,ay⟩ := (ran y).mp hy
      obtain ⟨f,fC,rfl⟩ := (full C a).mp (gf.bound_l ay).1
      obtain_dep ⟨v,hv,fv⟩ := vf.2.1 f.val ((mem f C).mp fC)
      exact (ground_map_full_l M wf ζ y.val).mpr ⟨v,hv,(same v f y fv ay).symm⟩
    · intro hz
      obtain ⟨v,hv,rfl⟩ := (ground_map_full_l M wf ζ z).mp hz
      obtain_dep ⟨f,fC,fv⟩ := pre v hv
      obtain_dep ⟨y,hy,fy⟩ := gf.2.1 (e f) ((full C (e f)).mpr ⟨f,fC,rfl⟩)
      change i v ∈ θ.val
      change y.val ∈ θ.val at hy
      exact (same v f y fv fy) ▸ hy
  let A := sg_structure.{u}
  let a : E.Domain → A.Domain := Subtype.val
  have afull (y : E.Domain) (z : A.Domain) : A.mem z (a y) ↔ ∃ x, E.mem x y ∧ a x = z := by
    constructor
    · intro h
      exact pull z (y := y) h
    · rintro ⟨x,h,e⟩
      change z ∈ y.val
      exact e ▸ (show a x ∈ y.val from h)
  have θord : E.IsOrdinal θ := by
    have image : A.IsOrdinal (i ζ) := image_ordinal_l (N := A) i (ground_map_injective_l M wf Z.1)
      (ground_map_full_l M wf) Z.1 SG_set.foundation oz
    have now : A.IsOrdinal (a θ) := by
      change A.IsOrdinal θ.val
      rw [exactθ]
      exact image
    let ρ : Env E 1 := ⟨fun _ => θ,fun _ => θ⟩
    have kA := ZF.modelsKP (ZFC.models_zf_l sg_project_zfc)
    exact (KP.ord0_sat_l kE ρ .newest).mp ((delta0_image_l a (fun _ _ h => Subtype.ext h) afull
      (KP.ord0_delta_l (.newest : Term 1)) ρ).mpr ((KP.ord0_sat_l kA (image_env_l a ρ) .newest).mpr now))
  obtain_dep ⟨α,_,eα⟩ := reflect θ θord
  have ground : ground_map_l L wfL α = i α.val :=
    weak_ground_value_image_l wfL wf l (smem_full_l I src tr) α
  have eq : α.val = ζ := ground_map_injective_l M wf Z.1
    (ground.symm.trans ((old α).symm.trans ((congrArg (fun x : E.Domain => x.val) eα).trans exactθ)))
  have collapse : Wc_map_d (e C) D θ G := ⟨tθ,gf,fun y hy => ((ran y).mp hy).imp
    fun x h => ⟨(gf.bound_l h).1,h⟩,fun x _ y _ xy z _ => (gr.2 x y xy).2.2 z⟩
  exact_pack ⟨eq ▸ α.property,wfL,Q,W,O,gen,e,D,V,oz,vf,onto,old,full,reflect,well,⟨θ,G,θord,collapse,exactθ⟩,compare⟩

end YesMetaZFC.SetTheory.Pmax

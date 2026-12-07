import YesMetaZFC.SetTheory.Pmax.Closure.ArchiveScope

/-! # 共同商内严格前段的实际有界档案 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 由原检查在同一模型内切出任意严格前段，并在缩小后的量词界上验证完整有界证书。 -/
theorem cl_archive_cut_l (K : M.Models KP) {β B α T N G H z κ J : M.Domain}
    (cert : Co_history_eval0_d B α T N G H z κ J) (βα : M.mem β α) :
    ∃ b t n g h, Cl_archive_cut_d β B T N G H b t n g h ∧ Co_history_eval0_d b β t n g h z κ J := by
  obtain_dep ⟨t,ct⟩ := res0_exists_l K T β β
  obtain_dep ⟨n,cn⟩ := res0_exists_l K N β B
  obtain_dep ⟨g,cg⟩ := res0_exists_l K G t B
  obtain_dep ⟨h,ch⟩ := res0_exists_l K H β B
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ cl_restrict_bound0_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest
    delta0 := deltaₛ cl_restrict_bound0_delta_l .. }
  let ρ : Env M 6 := ⟨fun i => [β,B,t,N,G,H].get i,fun _ => B⟩
  obtain_dep ⟨b,cb⟩ := KP.separation_exists_d K φ ρ B
  have bound x : M.mem x b ↔ M.mem x B ∧ Cl_restrict_bound0_d β B t N G H x :=
    (cb x).trans (and_congr_right fun _ => readₛ cl_restrict_bound0_sat_l K.1 ..)
  have oβ := cert.1.1.1.mem βα
  have inside := cert.1.1.1.transitive β βα
  have nt {i c} : Rd_entry_d i c n ↔ M.mem i β ∧ Rd_entry_d i c N :=
    (cl_restrict_entry_l cn).trans (and_congr_right fun _ =>
      ⟨And.right,fun ic => ⟨(cert.1.2.1.bound_l ic).2,ic⟩⟩)
  have ht {i U} : Rd_entry_d i U h ↔ M.mem i β ∧ Rd_entry_d i U H := by
    refine (cl_restrict_entry_l ch).trans (and_congr_right fun _ => ⟨And.right,?_⟩)
    rintro ⟨p,tag,pH⟩
    obtain_dep ⟨j,_,V,vB,tag',_⟩ := cert.2.2.2.1.1 p pH
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    exact ⟨vB,p,tag,pH⟩
  have tt {i j} : Rd_entry_d i j t ↔ M.mem j β ∧ Rd_entry_d i j T := by
    refine (cl_restrict_entry_l ct).trans ⟨fun ⟨_,jβ,ij⟩ => ⟨jβ,ij⟩,?_⟩
    rintro ⟨jβ,ij⟩
    have iα := ((il_linear0_iff_l K.1).mp cert.1.1).1.bound i j ij |>.1
    have lin := (cert.1.1.2.2 i iα j (inside j jβ)).mp ij
    exact ⟨lin.elim (fun eq => eq.symm ▸ jβ) (oβ.transitive j jβ i),jβ,ij⟩
  have gt {i j f} : It_map0_d g i j f ↔ M.mem j β ∧ It_map0_d G i j f := by
    constructor
    · intro h
      obtain_dep ⟨p,tag,pf⟩ := it_map0_iff_l.mp h
      obtain_dep ⟨pt,_,pg⟩ := (cl_restrict_entry_l cg).mp pf
      exact ⟨(tt.mp ⟨p,tag,pt⟩).1,it_map0_iff_l.mpr ⟨p,tag,pg⟩⟩
    · rintro ⟨jβ,m⟩
      obtain_dep ⟨p,tag,pf⟩ := it_map0_iff_l.mp m
      obtain_dep ⟨q,qtag,qt⟩ := tt.mpr ⟨jβ,p,tag,(cert.1.2.2.1.bound_l pf).1⟩
      have pt := kpair_unique_l M K.1 qtag tag ▸ qt
      exact it_map0_iff_l.mpr ⟨p,tag,(cl_restrict_entry_l cg).mpr ⟨pt,(cert.1.2.2.1.bound_l pf).2,pf⟩⟩
  have charts {i c A R} (iβ : M.mem i β) (ic : Rd_entry_d i c N) (sm : Co_member0_d c A R) :
      M.mem c b ∧ M.mem A b ∧ M.mem R b ∧ M.MemberSubset A b := by
    obtain_dep ⟨_,cc,ab,rb,sub⟩ := cl_archive_chart_l K cert ic sm
    have keep x (xB : M.mem x B) (hx : x = c ∨ x = A ∨ x = R ∨ M.mem x A) : M.mem x b :=
      (bound x).mpr ⟨xB,.inl ⟨i,iβ,c,cc,A,ab,R,rb,ic,sm,hx⟩⟩
    exact ⟨keep c cc (.inl rfl),keep A ab (.inr (.inl rfl)),keep R rb (.inr (.inr (.inl rfl))),
      fun x hx => keep x (sub x hx) (.inr (.inr (.inr hx)))⟩
  have keep_model {i c} (iβ : M.mem i β) (ic : Rd_entry_d i c N) : M.mem c b := by
    obtain_dep ⟨A,_,R,_,sm,_⟩ := cert.2.1 i (inside i iβ) c (cert.1.2.1.bound_l ic).2 ic
    exact (charts iβ ic sm).1
  have keep_arrow {p f} (pt : M.mem p t) (pf : Rd_entry_d p f G) : M.mem f b :=
    (bound f).mpr ⟨(cert.1.2.2.1.bound_l pf).2,.inr (.inl ⟨p,pt,pf⟩)⟩
  have keep_leg {i j f} (jβ : M.mem j β) (hf : It_map0_d G i j f) : M.mem f b := by
    obtain_dep ⟨p,tag,pf⟩ := it_map0_iff_l.mp (gt.mpr ⟨jβ,hf⟩)
    have pg := (cl_restrict_entry_l cg).mp pf
    exact keep_arrow pg.1 pg.2.2
  have keep_filter {i U} (iβ : M.mem i β) (iu : Rd_entry_d i U H) : M.mem U b := by
    obtain_dep ⟨p,tag,pH⟩ := iu
    obtain_dep ⟨j,_,V,vB,code,_⟩ := cert.2.2.2.1.1 p pH
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag code
    exact (bound U).mpr ⟨vB,.inr (.inr ⟨i,iβ,p,tag,pH⟩)⟩
  have nf : Fn0_d β b n := by
    refine ⟨?_,?_,fun i _ c _ d _ ic id => (fn0_function_l K cert.1.2.1).1.2 i c d (nt.mp ic).2 (nt.mp id).2⟩
    · intro p hp
      obtain_dep ⟨i,iβ,c,_,tag⟩ := cn.2.1 p hp
      exact ⟨i,iβ,c,keep_model iβ ⟨p,tag,cn.1 p hp⟩,tag⟩
    · intro i iβ
      obtain_dep ⟨c,_,ic⟩ := cert.1.2.1.2.1 i (inside i iβ)
      exact ⟨c,keep_model iβ ic,nt.mpr ⟨iβ,ic⟩⟩
  have gf : Fn0_d t b g := by
    refine ⟨?_,?_,fun p _ f _ e _ pf pe => (fn0_function_l K cert.1.2.2.1).1.2 p f e
      ((cl_restrict_entry_l cg).mp pf).2.2 ((cl_restrict_entry_l cg).mp pe).2.2⟩
    · intro p hp
      obtain_dep ⟨i,it,f,_,tag⟩ := cg.2.1 p hp
      exact ⟨i,it,f,keep_arrow it ⟨p,tag,cg.1 p hp⟩,tag⟩
    · intro p pt
      obtain_dep ⟨f,fb,pf⟩ := cert.1.2.2.1.2.1 p (ct.1 p pt)
      exact ⟨f,keep_arrow pt pf,(cl_restrict_entry_l cg).mpr ⟨pt,fb,pf⟩⟩
  have members : Co_history_members0_d b β n := by
    intro i iβ c _ ic
    have old := (nt.mp ic).2
    obtain_dep ⟨A,_,R,_,sm,_⟩ := cert.2.1 i (inside i iβ) c (cert.1.2.1.bound_l old).2 old
    have c := charts iβ old sm
    exact_pack ⟨A,c.2.1,R,c.2.2.1,sm,c.2.2.2⟩
  have toB {x} (hx : M.mem x b) := ((bound x).mp hx).1
  refine_pack ⟨b,t,n,g,h,⟨ct,cn,cg,ch,bound,fun _ _ => nt,fun _ _ _ => gt,fun _ _ => ht⟩,
    ⟨⟨⟨oβ,ct.2.1,?_⟩,nf,gf,?_,?_,?_⟩,members,?_,?_,?_,?_⟩⟩
  · intro i iβ j jβ
    exact tt.trans ((and_iff_right jβ).trans (cert.1.1.2.2 i (inside i iβ) j (inside j jβ)))
  · intro i iβ c cb ic
    obtain_dep ⟨A,ab,R,rb,sm,_⟩ := members i iβ c cb ic
    exact ⟨A,ab,R,rb,sm.1⟩
  · exact fun i hi f fb iff₀ x xb y yb xy => cert.1.2.2.2.2.1 i (inside i hi) f (toB fb)
      (gt.mp iff₀).2 x (toB xb) y (toB yb) xy
  · exact fun i hi j hj l hl f fb e eb u ub ij jl il x xb y yb v vb xy yv =>
      cert.1.2.2.2.2.2 i (inside i hi) j (inside j hj) l (inside l hl) f (toB fb) e (toB eb)
        u (toB ub) (gt.mp ij).2 (gt.mp jl).2 (gt.mp il).2 x (toB xb) y (toB yb) v (toB vb) xy yv
  · exact fun i _ j _ c _ A _ R _ d _ Y _ S _ f _ ic sm jd tm ij =>
      cl_archive_arrow_l K cert (nt.mp ic).2 sm (nt.mp jd).2 tm (gt.mp ij).2
  · refine ⟨?_,fun i hi U ub V vb iu iv => cert.2.2.2.1.2 i (inside i hi)
      U (toB ub) V (toB vb) (ht.mp iu).2 (ht.mp iv).2⟩
    intro p ph
    obtain_dep ⟨i,iβ,U,_,tag⟩ := ch.2.1 p ph
    have old : Rd_entry_d i U H := ⟨p,tag,ch.1 p ph⟩
    obtain_dep ⟨k,sk⟩ := (cert.2.2.2.1.index_l old).2
    exact_pack ⟨i,iβ,U,keep_filter iβ old,tag,k,sk.predecessor_mem,sk⟩
  · intro i iβ k ki sk
    have kβ := oβ.transitive i iβ k ki
    obtain_dep ⟨c,_,A,_,R,_,d,_,Y,_,S,_,p,_,f,_,a,_,J',_,U,_,kc,cm,id,dm,zp,kf,pa,pj,iu,gen,eval⟩ :=
      cert.2.2.2.2.1 i (inside i iβ) k ki sk
    obtain_dep ⟨cb,ab,rb,sa⟩ := charts kβ kc cm
    obtain_dep ⟨db,yb,sb,_⟩ := charts iβ id dm
    obtain_dep ⟨r,ra,rs⟩ := cert.1.2.1.2.1 z (by
      obtain_dep ⟨q,tag,pq⟩ := it_map0_iff_l.mp zp
      exact ((il_linear0_iff_l K.1).mp cert.1.1).1.bound z k ⟨q,tag,(cert.1.2.2.1.bound_l pq).1⟩ |>.1)
    obtain_dep ⟨E,_,V,_,rm,_⟩ := cert.2.1 z (cert.1.2.1.bound_l rs).1 r ra rs
    have root := (cl_archive_arrow_l K cert rs rm kc cm zp).1
    exact_pack ⟨c,cb,A,ab,R,rb,d,db,Y,yb,S,sb,p,keep_leg kβ zp,f,keep_leg iβ kf,
      a,sa a (root.bound_l pa).2,J',sa J' (root.bound_l pj).2,U,keep_filter iβ iu,
      nt.mpr ⟨kβ,kc⟩,cm,nt.mpr ⟨iβ,id⟩,dm,gt.mpr ⟨kβ,zp⟩,gt.mpr ⟨iβ,kf⟩,pa,pj,ht.mpr ⟨iβ,iu⟩,gen,eval⟩
  · intro i iβ lim p pn r _ a _ tag s _ A _ u _ V _ model y hy
    obtain_dep ⟨k,ki,f,x,kf,xy⟩ := cert.2.2.2.2.2.read_l K (inside i iβ) lim
      (nt.mp ⟨p,tag,pn⟩).2 ((smdl0_iff_l K).mp model) hy
    exact il_limit_cover0_iff_l.mpr ⟨k,ki,f,x,it_map0_iff_l.mp (gt.mpr ⟨iβ,it_map0_iff_l.mpr kf⟩),xy⟩

end YesMetaZFC.SetTheory.Pmax

import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureComplementChecks

/-! # 有限检验生成实际互补树，其枝是完整标签图 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
private theorem rq_stage_l {ω a b : M.Domain} (hw : M.IsOmega ω)
    (aw : M.mem a ω) (bw : M.mem b ω) : ∃ k, M.mem k ω ∧ M.mem a k ∧ M.mem b k := by
  rcases (hw.isOrdinal (ZF.modelsKP Z)).wellOrder.linear.compare a aw b bw with e | ab | ba
  · obtain_dep ⟨k,s,kw⟩ := hw.1.2 b bw
    exact ⟨k,kw,(Z.1.eq_of_same_members a b e).symm ▸ s.predecessor_mem,s.predecessor_mem⟩
  · obtain_dep ⟨k,s,kw⟩ := hw.1.2 b bw
    exact ⟨k,kw,(s a).mpr (.inl ab),s.predecessor_mem⟩
  · obtain_dep ⟨k,s,kw⟩ := hw.1.2 a aw
    exact ⟨k,kw,s.predecessor_mem,(s b).mpr (.inl ba)⟩

include Z in
private theorem rq_zip_left_l {k X Y t v b : M.Domain} (zip : Td_zip_d t v b)
    (ft : Fn0_d k X t) (fv : Fn0_d k Y v) : M.IsLeftFunctionProjection I t b k X := by
  refine ⟨fn0_function_l (ZF.modelsKP Z) ft,fun i a => ⟨?_,?_⟩⟩
  · intro ia
    obtain_dep ⟨u,_,iu⟩ := fv.2.1 i (ft.bound_l ia).1
    obtain_dep ⟨p,pr⟩ := (I).total a u
    exact ⟨p,u,(zip i p).mpr ⟨a,u,ia,iu,pr⟩,pr⟩
  · rintro ⟨p,u,ip,pr⟩
    obtain_dep ⟨a',u',ia,_,pr'⟩ := (zip i p).mp ip
    exact (kpair_injective_l M pr' pr).1 ▸ ia

/-- 先从给定实际字母表分离有限检验树，再识别其全部实际分支。
    任意待比较的两个候选都在某个共同有限阶段完成检查。 -/
theorem rq_complement_tree_l {ω P Q T U_t e θ J Λ Y H : M.Domain}
    (hw : M.IsOmega ω) (pair : M.IsCartesianProduct I Y ω Λ)
    (space : Fseq_space_d I ω Y H) :
    ∃ R, Tree_d H R ∧
      (∀ b, M.mem b R ↔ M.mem b H ∧ Rq_complement_node_d ω P Q T U_t e θ J Λ b) ∧
      ∀ x, Fn0_d ω ω x → (Tp_projection_d I ω ω Y H R x ↔
        ∃ f, Fn0_d ω Λ f ∧ Rq_checks_d ω P Q T U_t e θ J ω x f) := by
  let kp := ZF.modelsKP Z
  have ow := hw.isOrdinal kp
  let ρ : Env M 9 := ⟨fun i => [Λ,J,θ,e,U_t,T,Q,P,ω].get i,fun _ => ω⟩
  let φ : UnarySchema 9 := {code := closedₛ (rq_complement_node_m (.bound 9) (.bound 8) (.bound 7)
    (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  obtain_dep ⟨R,sep⟩ := ZF.separation_exists_d Z φ ρ H
  have val b : M.mem b R ↔ M.mem b H ∧ Rq_complement_node_d ω P Q T U_t e θ J Λ b :=
    (sep b).trans (and_congr_right fun _ => readₛ rq_complement_node_sat_l Z.1 (ρ.push b) ..)
  have tree : Tree_d H R := by
    refine ⟨fun b hb => ((val b).mp hb).1,fun b hb a ah ab => ?_⟩
    obtain_dep ⟨bh,k,kw,x,f,fx,ff,zip,checks⟩ := (val b).mp hb
    obtain_dep ⟨j,_,bf⟩ := (space b).mp bh
    obtain_dep ⟨l,lw,af⟩ := (space a).mp ah
    have eq := zip.length_l Z fx ff (fn0_of_function_l kp bf)
    subst j
    have cut := (ds_restrict_iff_l I af bf.1).mpr ab
    have lk : M.MemberSubset l k := fun i il => by
      obtain_dep ⟨p,_,ip⟩ := af.2.2 i il
      exact bf.input_mem_of_pairMember ((cut.2 i p).mp ip).2
    obtain_dep ⟨s,sc⟩ := ZF.exists_restriction Z I x l
    obtain_dep ⟨g,gc⟩ := ZF.exists_restriction Z I f l
    have xf := fn0_function_l kp fx
    have sf := sc.isSetFunctionFromTo xf lk
    have gf := gc.isSetFunctionFromTo (fn0_function_l kp ff) lk
    exact (val a).mpr ⟨ah,l,lw,s,g,fn0_of_function_l kp sf,fn0_of_function_l kp gf,
      zip.restrict_l Z sc gc cut,checks.restrict_l Z (ow.mem lw) lk xf.1 sf sc gc⟩
  refine ⟨R,tree,val,fun x fx => ⟨?_,?_⟩⟩
  · rintro ⟨b,bf,br,proj⟩
    obtain_dep ⟨i,j,fi,fj,read⟩ := cl_pair_maps_l Z pair
    obtain_dep ⟨y,yf,ry⟩ := ZF.fseq_compose_l I Z fi bf
    obtain_dep ⟨f,ff,rf⟩ := ZF.fseq_compose_l I Z fj bf
    have fy := fn0_of_function_l kp yf
    have fg := fn0_of_function_l kp ff
    have zip := td_zip_of_recode_l Z pair fi fj read bf ry rf
    have yp := rq_zip_left_l Z zip fy fg
    have e := yf.1.1.eq_of_pairMember_iff Z.1 proj.1.1.1 (fun i a => (yp.2 i a).trans (proj.2 i a).symm)
    subst y
    have stage k (kw : M.mem k ω) : ∃ s g, M.IsSetFunctionFromTo I s k ω ∧
        M.IsRestrictionOf I s x k ∧ M.IsRestrictionOf I g f k ∧
        Rq_checks_d ω P Q T U_t e θ J k s g := by
      obtain_dep ⟨p,pr,cut⟩ := (tree_branch_l I Z hw space bf).mp br k kw
      obtain_dep ⟨_,l,lw,s,g,fs,fs',pair',checks⟩ := (val p).mp pr
      have pf := cut.isSetFunctionFromTo bf (ow.transitive.memberSubset kw)
      have eq := pair'.length_l Z fs fs' (fn0_of_function_l kp pf)
      subst l
      have ⟨sx,gf⟩ := (pair'.subset_l Z fs fs' (fn0_of_function_l kp pf) zip).mp
        ((ds_restrict_iff_l I pf bf.1).mp cut)
      have sf := fn0_function_l kp fs
      exact_pack ⟨s,g,sf,(ds_restrict_iff_l I sf (fn0_function_l kp fx).1).mpr sx,
        (ds_restrict_iff_l I (fn0_function_l kp fs') ff.1).mpr gf,checks⟩
    have xf := (fn0_function_l kp fx).1
    have lower {k s t n U i} (kw : M.mem k ω) (sf : M.IsSetFunctionFromTo I s k ω)
        (cut : M.IsRestrictionOf I s x k) (r : Rq_ready_d ω P Q T U_t e ω x t n U i)
        (ik : M.mem i k)
        (length : ∀ l, Fn0_d l U_t t → M.mem l k) : Rq_ready_d ω P Q T U_t e k s t n U i := by
      obtain_dep ⟨_,ti,l,_,b,ft,nU,c⟩ := r
      exact (rq_ready_cut_l Z (ow.mem kw) xf sf cut).mpr ⟨ik,ti,l,length l ft,b,ft,nU,c⟩
    refine ⟨f,fg,?_,?_⟩
    · intro t n U i r a ia
      have ⟨iw,_,l,lw,_,ft,_,_⟩ := r
      obtain_dep ⟨k,kw,ik,lk⟩ := rq_stage_l Z hw iw lw
      obtain_dep ⟨s,g,sf,sc,gc,checks⟩ := stage k kw
      have length l' (ft' : Fn0_d l' U_t t) :=
        (fn0_function_l kp ft).2.1.eq Z.1 (fn0_function_l kp ft').2.1 ▸ lk
      exact checks.1 t n U i (lower kw sf sc r ik length) a ((gc.2 i a).mpr ⟨ik,ia⟩)
    · intro t t' n m U V i j r r' b tt a a' ia ja
      have ⟨iw,_,l,lw,_,ft,_,_⟩ := r
      have ⟨jw,_,l',lw',_,ft',_,_⟩ := r'
      obtain_dep ⟨k,kw,ik,lk⟩ := rq_stage_l Z hw iw lw
      obtain_dep ⟨k',kw',jk',lk'⟩ := rq_stage_l Z hw jw lw'
      obtain_dep ⟨h,hw',kh,kh'⟩ := rq_stage_l Z hw kw kw'
      have sub := (ow.mem hw').transitive.memberSubset kh
      have sub' := (ow.mem hw').transitive.memberSubset kh'
      obtain_dep ⟨s,g,sf,sc,gc,checks⟩ := stage h hw'
      have length u (fu : Fn0_d u U_t t) :=
        (fn0_function_l kp ft).2.1.eq Z.1 (fn0_function_l kp fu).2.1 ▸ sub l lk
      have length' u (fu : Fn0_d u U_t t') :=
        (fn0_function_l kp ft').2.1.eq Z.1 (fn0_function_l kp fu).2.1 ▸ sub' l' lk'
      exact checks.2 t t' n m U V i j (lower hw' sf sc r (sub i ik) length)
        (lower hw' sf sc r' (sub' j jk') length') b tt a a'
        ((gc.2 i a).mpr ⟨sub i ik,ia⟩) ((gc.2 j a').mpr ⟨sub' j jk',ja⟩)
  · rintro ⟨f,ff,checks⟩
    obtain_dep ⟨b,fb,zip⟩ := td_zip_exists_l Z pair fx ff
    have bf := fn0_function_l kp fb
    refine ⟨b,bf,(tree_branch_l I Z hw space bf).mpr ?_,rq_zip_left_l Z zip fx ff⟩
    intro k kw
    have sub := ow.transitive.memberSubset kw
    obtain_dep ⟨p,pc⟩ := ZF.exists_restriction Z I b k
    obtain_dep ⟨s,sc⟩ := ZF.exists_restriction Z I x k
    obtain_dep ⟨g,gc⟩ := ZF.exists_restriction Z I f k
    have xf := fn0_function_l kp fx
    have sf := sc.isSetFunctionFromTo xf sub
    have gf := gc.isSetFunctionFromTo (fn0_function_l kp ff) sub
    exact ⟨p,(val p).mpr ⟨(space p).mpr ⟨k,kw,pc.isSetFunctionFromTo bf sub⟩,
      k,kw,s,g,fn0_of_function_l kp sf,fn0_of_function_l kp gf,zip.restrict_l Z sc gc pc,
      checks.restrict_l Z (ow.mem kw) sub xf.1 sf sc gc⟩,pc⟩

end YesMetaZFC.SetTheory.LargeCardinal

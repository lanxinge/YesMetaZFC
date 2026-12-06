import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredTailNext
import YesMetaZFC.Model.SetTheory.DirectedSystem.ElementaryFactor

/-! # 同一终点中的源侧返回极限 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Nm_return_range_d / nm_return_range_m (ω d Y H) in M using I₀ :=
  ⟪∃ c X R j, Smem_d(c,X,R) ∧ Formula.satisfies_isTransitive_iff(X) ∧
    smap_sat_l(ω,c,d,X,Y,j) ∧ Formula.satisfies_isRange_iff(H,j)⟫

/-- 把此前各条返回腿的像按包含合并。定向商的关系沿同一个终点回拉良基，
其传递坍塌的返回像恰为此前各像之并。 -/
theorem nm_return_union_l {ω d Y S J H : M.Domain}
    (hw : M.IsOmega ω) (target : Smem_d I d Y S) (ty : M.TransitiveSet Y) (union : M.IsUnionOf H J)
    (ne : ∃ A, M.mem A J)
    (directed : ∀ A B, M.mem A J → M.mem B J → ∃ C, M.mem C J ∧ M.MemberSubset A C ∧ M.MemberSubset B C)
    (rows : ∀ A, M.mem A J → Nm_return_range_d I ω d Y A) :
    ∃ L A p F V q C T b X R s u,
      Di_system_d J L A p F V ∧ Di_elementary_d I ω L A p F V ∧ Di_limit_d A p F V q C T ∧
      Wf_rel_d C T ∧ Wc_graph_d C T s ∧ M.IsSetBijectionFromTo I s C X ∧
      Smem_d I b X R ∧ M.TransitiveSet X ∧ Smap_d I ω b d X Y u ∧ M.IsRangeOf I H u := by
  let kp := ZF.modelsKP Z
  have sub A (hA : M.mem A J) : M.MemberSubset A Y := by
    obtain ⟨c,X,R,j,src,tx,ej,range⟩ := rows A hA
    intro x hx
    obtain ⟨y,yx⟩ := (range x).mp hx
    exact ej.1.1.output_mem_of_pairMember yx
  obtain ⟨S₀,w,rs⟩ := wf_membership_l Z Y
  have wf : Wf_rel_d Y S := fun B sub hB => (w B sub hB).imp fun x hx =>
    ⟨hx.1,fun y hy yx => hx.2 y hy ((rs y x).mpr ((target.2 y x).mp yx))⟩
  obtain ⟨L,A,p,F,V,q,C,T,g,sys,_,limit,well,fg,order,tag,range,e,fe,read,edge,rel,comm⟩ :=
    di_union_l Z sub directed wf
  have idx {a i : M.Domain} (ai : Rd_entry_d a i p) : M.mem i J := (sys.index.bound_l ai).2
  have value {a i x : M.Domain} (ai : Rd_entry_d a i p) (ax : Rd_entry_d a x e) : M.mem x i := by
    obtain ⟨j,hj,y,hy,code⟩ := (tag a).mp (sys.index.bound_l ai).1
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M code (read a i x ai ax)
    exact hy
  have point i x (hi : M.mem i J) (hx : M.mem x i) : ∃ a, Rd_entry_d a i p ∧ Rd_entry_d a x e := by
    obtain ⟨a,code⟩ := (I).total i x
    have ha := (tag a).mpr ⟨i,hi,x,hx,code⟩
    obtain ⟨j,_,aj⟩ := sys.index.2.1 a ha
    obtain ⟨y,_,ay⟩ := fe.2.1 a ha
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M code (read a j y aj ay)
    exact ⟨a,aj,ay⟩
  have cone i c X R (stage : Di_stage_d I A p V i c X R) :
      ∃ k, Smap_d I ω c d X Y k ∧ ∀ a x, Rd_entry_d a x k ↔ M.mem a X ∧ Rd_entry_d a x e := by
    obtain ⟨a,ha⟩ := stage.1.2.1
    have hi := idx ((stage.2.1 a).mp ha).2
    obtain ⟨b,N,K,j,mN,tn,ej,rj⟩ := rows i hi
    let ρ : Env M 2 := ⟨Fin.cases e (fun _ => j),fun _ => j⟩
    let φ : BinarySchema 2 := {code := closedₛ .existsE (.conj
      (rd_entry0_m (.bound 2) .newest (.bound 3)) (rd_entry0_m (.bound 1) .newest (.bound 4)))}
    have sat a y : φ.denote ρ a y ↔ ∃ x, Rd_entry_d a x e ∧ Rd_entry_d y x j := by
      simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
      rfl
    obtain ⟨l,fl,ls⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := X) (target := N) (by
      intro a ha
      obtain ⟨h,ai⟩ := (stage.2.1 a).mp ha
      obtain ⟨x,_,ax⟩ := fe.2.1 a h
      obtain ⟨y,yx⟩ := (rj x).mp (value ai ax)
      exact ⟨y,(sat a y).mpr ⟨x,ax,yx⟩⟩)
      (fun a _ y z hy hz => by
        obtain ⟨x,ax,yx⟩ := (sat a y).mp hy
        obtain ⟨w,aw,zw⟩ := (sat a z).mp hz
        exact ej.1.2 y z x yx (((fn0_function_l kp fe).1.2 a x w ax aw).symm ▸ zw))
      (fun a y _ h => ej.1.1.input_mem_of_pairMember ((sat a y).mp h).choose_spec.2)
    have table a y := (ls a y).trans (and_congr_right fun _ => sat a y)
    have bl : M.IsSetBijectionFromTo I l X N := ⟨⟨fl,fun a b y ay by₀ => by
      obtain ⟨ha,x,ax,yx⟩ := (table a y).mp ay
      obtain ⟨hb,w,bw,yw⟩ := (table b y).mp by₀
      exact kpair_unique_l M Z.1 (read a i x ((stage.2.1 a).mp ha).2 ax)
        (read b i x ((stage.2.1 b).mp hb).2 ((ej.1.1.1.2 y x w yx yw).symm ▸ bw))⟩,fun y hy => by
      obtain ⟨x,_,yx⟩ := ej.1.1.2.2 y hy
      obtain ⟨a,ai,ax⟩ := point i x hi ((rj x).mpr ⟨y,yx⟩)
      have ha := (stage.2.1 a).mpr ⟨(sys.index.bound_l ai).1,ai⟩
      exact ⟨a,ha,(table a y).mpr ⟨ha,x,ax,yx⟩⟩⟩
    have le := smap_of_iso_l I Z hw stage.1 mN.1 bl (fun a b x y ax by₀ => by
      obtain ⟨ha,u,au,xu⟩ := (table a x).mp ax
      obtain ⟨hb,v,bv,yv⟩ := (table b y).mp by₀
      exact (stage.2.2 a b).trans ((and_iff_right ha).trans ((and_iff_right hb).trans
        ((rel a b i i u v ((stage.2.1 a).mp ha).2 ((stage.2.1 b).mp hb).2 au bv).trans
          ((and_iff_right rfl).trans (ej.relation_l I Z hw mN.1 target.1 xu yv).symm)))))
    obtain ⟨k,ek,ks⟩ := smap_comp_l I Z le ej
    refine ⟨k,ek,fun a x => (ks a x).trans (and_congr_right fun ha => ?_)⟩
    refine ⟨fun ⟨y,ay,yx⟩ => ?_,fun ax => ?_⟩
    · obtain ⟨_,u,au,yu⟩ := (table a y).mp ay
      exact ej.1.1.1.2 y u x yu yx ▸ au
    · obtain ⟨y,yx⟩ := (rj x).mp (value ((stage.2.1 a).mp ha).2 ax)
      exact ⟨y,(table a y).mpr ⟨ha,x,ax,yx⟩,yx⟩
  have elm : Di_elementary_d I ω L A p F V := by
    intro i j c X R c' X' R' left right ij
    let ρ : Env M 2 := ⟨Fin.cases F (fun _ => X'),fun _ => F⟩
    let φ : BinarySchema 2 := {code := closedₛ .conj (.mem .newest (.bound 3)) (rd_entry0_m (.bound 1) .newest (.bound 2))}
    have sat a b : φ.denote ρ a b ↔ M.mem b X' ∧ Rd_entry_d a b F := by
      simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1]
      rfl
    obtain ⟨k,fk,ks⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := X) (target := X') (by
      intro a ha
      obtain ⟨b,bj,ab⟩ := sys.total a i j ((left.2.1 a).mp ha).2 ij
      exact ⟨b,(sat a b).mpr ⟨(right.2.1 b).mpr ⟨(sys.index.bound_l bj).1,bj⟩,ab⟩⟩)
      (fun a _ b c ab ac => sys.unique a b c j ((right.2.1 b).mp ((sat a b).mp ab).1).2
        ((right.2.1 c).mp ((sat a c).mp ac).1).2 ((sat a b).mp ab).2 ((sat a c).mp ac).2)
      (fun a b _ h => ((sat a b).mp h).1)
    have table a b := (ks a b).trans (and_congr_right fun _ => sat a b)
    obtain ⟨f,ef,fs⟩ := cone i c X R left
    obtain ⟨g,eg,gs⟩ := cone j c' X' R' right
    refine ⟨k,smap_factor_l I Z ef eg fk (fun a b x ab bx => ?_),table⟩
    obtain ⟨ha,hb,ab⟩ := (table a b).mp ab
    obtain ⟨u,_,au⟩ := fe.2.1 a ((left.2.1 a).mp ha).1
    have bx := ((gs b x).mp bx).2
    have eq := ((edge a b i j u x ((left.2.1 a).mp ha).2 ((right.2.1 b).mp hb).2 au bx).mp ab).2
    exact (fs a x).mpr ⟨ha,eq ▸ au⟩
  obtain ⟨i,iJ⟩ := ne
  obtain ⟨c,N,R,j,mi,ti,ei,ri⟩ := rows i iJ
  obtain ⟨x,hx⟩ := mi.1.2.1
  obtain ⟨y,_,xy⟩ := ei.1.1.2.2 x hx
  obtain ⟨a,ai,ay⟩ := point i y iJ ((ri y).mpr ⟨x,xy⟩)
  obtain ⟨bC,bcode⟩ := (I).total C T
  have mc : Smdl_d I bC C T := ⟨bcode,(limit.projection.2.1 a (sys.index.bound_l ai).1).imp fun _ h => h.1,
    limit.graph,limit.bounded⟩
  obtain ⟨r,er,rs,_⟩ := di_factor_elementary_l Z hw sys limit elm mc target.1 fe (fun a b x y ab ax by₀ => by
    obtain ⟨i,_,ai⟩ := sys.index.2.1 a (sys.bound a b ab).1
    obtain ⟨j,_,bj⟩ := sys.index.2.1 b (sys.bound a b ab).2
    exact ((edge a b i j x y ai bj ax by₀).mp ab).2) cone
  have eq : r = g := (fn0_of_function_l kp er.1.1).ext_l Z.1 fg (fun b hb => by
    obtain ⟨a,ab⟩ := (limit.range b).mp hb
    obtain ⟨x,_,ax⟩ := fe.2.1 a (limit.projection.bound_l ab).1
    exact ⟨x,rs a b x ab ax,comm a b x ab ax⟩)
  subst r
  have ext : Wc_ext_d Y S := by
    intro x hx y hy same
    apply Z.1.eq_of_same_members
    exact fun z => ⟨fun h => ((target.2 z y).mp ((same z (ty x hx z h)).mp ((target.2 z x).mpr ⟨ty x hx z h,hx,h⟩))).2.2,
      fun h => ((target.2 z x).mp ((same z (ty y hy z h)).mpr ((target.2 z y).mpr ⟨ty y hy z h,hy,h⟩))).2.2⟩
  obtain ⟨n,P,r,hP,hr,extCode⟩ := sext_code_l Z hw
  obtain ⟨D,hD,f,hf⟩ := senv_space_l I Z ω mc.2.1
  obtain ⟨E,hE⟩ := ZF.exists_functionSpace Z I ω Y
  obtain ⟨f',hf',ff'⟩ := smap_assign_exists_l I Z er.1.1 ((hD f).mp hf)
  have ec := (extCode C T D f mc.2.1 hD hf).mp
    ((er.ssat_l I Z.1 mc target.1 hP hr hD hE hf ((hE f').mpr hf') ff').mpr
      ((extCode Y S E f' target.1.2.1 hE ((hE f').mpr hf')).mpr ext))
  obtain ⟨X,s,w,b,R₁,tx,wc,bi,mx,es,bw,inv,ew⟩ := wc_smaps_l Z hw mc well ec
  obtain ⟨u,eu,us⟩ := smap_comp_l I Z ew er
  refine ⟨L,A,p,F,V,q,C,T,b,X,R₁,s,u,sys,elm,limit,well,wc,bi,mx,tx,eu,fun y => (union y).trans ((range y).symm.trans ?_)⟩
  refine ⟨fun ⟨a,ay⟩ => ?_,fun ⟨x,xy⟩ => ?_⟩
  · obtain ⟨x,hx,xa⟩ := bw.2 a (er.1.1.input_mem_of_pairMember ay)
    exact ⟨x,(us x y).mpr ⟨hx,a,xa,ay⟩⟩
  · obtain ⟨_,a,_,ay⟩ := (us x y).mp xy
    exact ⟨a,ay⟩

end YesMetaZFC.SetTheory.LargeCardinal

import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDiagramCondensation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSingleHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateApproachableClosure
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateReductDiagrams
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateWitnessRestriction

/-! # 同一载体上的无参数 Σ₁ 扩张

第零列保留旧谓词，故旧语言中的任意内部定义可以沿恒等解释搬运。
新谓词由无参数存在式给出，故小坍塌时它可在原层分离，等高时它由自嵌入保持。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}
variable {A' B' C' D' N' T' X' Z₀ J : M.Domain}

variable (l : M.Models KP) in
set_predicate Rwc_model_d / rwc_model_m (ω X N κ W Y B c R) in M using l,l.1,(kp_pair_l l) :=
  ⟪Spred_d(c,Y,B,R) ∧ ra_closed_sem_l(B,Y) ∧ Ra_def_subset_d(ω,c,Y,κ,W) ∧
    ∃ p ∈ Y, Rw_cond_d(ω,X,N,Y,B,c,p)⟫

def Rwc_s1_d {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M} (hs : Spred_d I c Y B R)
    (P : M.Domain) : Prop :=
  ∃ φ : Formula 1 1, Pr_sigma1_d φ ∧ φ.FreeClosed ∧
    ∀ η : Env (smdl_structure_l I (R := R) hs.1.2.1) 1,
      Formula.satisfies η φ ↔ M.mem (η.bound 0).val P

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (hs : Spred_d I c Y B R) (dst : Spred_d I e Y E S)
    (old : Rnm_tagged_d 0 Y B E)
local_alias "N₀" => smdl_structure_l I (R := S) dst.1.2.1
local_alias "N₁" => smdl_structure_l I (R := R) hs.1.2.1
include hw hs dst old

theoremₛ Rnm_tagged_d.definition_l (ty : M.TransitiveSet Y) (cy : Rd_closed_d Y)
    (dy : M.MemberSubset D Y) (defW : Ra_def_subset_d I ω c Y D W) :
    Ra_def_subset_d I ω e Y D W := by
  haveₛ⟨u,uy⟩ := dst.1.2.1
  haveₛ⟨i,iy,zero⟩ := cy.numeral_l k uy 0
  let σ : Env N₀ 1 := ⟨fun _ => ⟨i,iy⟩,fun _ => ⟨u,uy⟩⟩
  let dom : UnarySchema 1 := ⟨closedₛ (.truth : Formula 1 2)⟩
  let pair := kpair0_m (d := 4) .newest (.bound 3) (.bound 2)
  let mark : Formula 1 3 := .existsE (.conj (.mem .newest .newest) (pr_base_m pair))
  let eq : Formula 1 3 := pr_base_m (Formula.extensionalEq (.bound 1) .newest)
  let edge := (pr_mem_m (.bound 1) .newest).disj (eq.conj mark)
  have cp : pair.FreeClosed := by closedₛ [pair]
  have ce : edge.FreeClosed := ⟨pr_mem_closed_l _ _ rfl rfl,pr_base_closed_l _ (by simp),
    ⟨rfl,rfl⟩,pr_base_closed_l _ cp⟩
  let rel : BinarySchema 1 := ⟨closedₛ[ce] edge⟩
  have read (x y : N₀.Domain) :
      rel.denote σ x y ↔ M.mem x.val y.val ∨ x.val = y.val ∧ M.mem x.val B := by
    let η := (σ.push x).push y
    have m : Formula.satisfies η mark ↔ M.mem x.val B := by
      have row (w : N₀.Domain) : Formula.satisfies (η.push w)
          (.conj (.mem .newest .newest) (pr_base_m pair)) ↔ M.mem w.val E ∧ KPair_d M w.val i x.val :=
        (Formula.satisfies_conj_iff ..).trans (and_congr
          ((Formula.satisfies_mem_iff ..).trans (spred_read_l I k dst w.val w.val).1)
          ((pr_base_sat_l I k dst ty _ _ (kpair0_delta_l ..)).trans
            (kpair0_sat_l Z.1 _ .newest (.bound 3) (.bound 2))))
      simp only [mark,Formula.satisfies_exists_iff]
      constructor
      · rintro ⟨w,h⟩
        obtain ⟨we,tag⟩ := (row w).mp h
        exact (old _ x.property w.val w.property ⟨i,iy,zero,tag⟩).mp we
      · intro h
        haveₛ⟨w,wy,tag⟩ := cy.pair_l k iy x.property
        exact ⟨⟨w,wy⟩,(row _).mpr ⟨(old _ x.property _ wy ⟨i,iy,zero,tag⟩).mpr h,tag⟩⟩
    have a : Formula.satisfies η eq ↔ x.val = y.val :=
      (pr_base_sat_l I k dst ty η _ (.atom ..)).trans
        (Formula.satisfies_extensionalEq_iff_eq Z.1 _ (.bound 1) .newest)
    simp only [rel,schema_read]
    exact (Formula.satisfies_disj_iff ..).trans (or_congr (pr_mem_sat_l I k dst η (.bound 1) .newest)
      ((Formula.satisfies_conj_iff ..).trans (and_congr a m)))
  obtainₛ J,graph,code := ⟪x,y ∈ Y | x = y⟫ using I
  have same (x : N₀.Domain) (y : N₁.Domain) : M.PairMember I x.val y.val J ↔ x.val = y.val :=
    (code _ _).trans ⟨fun h => h.2.2,fun h => ⟨x.property,y.property,h⟩⟩
  have diag : Iq_read_d (N := N₁) dom rel σ (fun x y => M.PairMember I x.val y.val J) := by
    refine ⟨fun x => ⟨fun _ => ⟨x,(same x x).mpr rfl⟩,fun _ => by simp only [dom,schema_read,Formula.satisfies_truth_iff]⟩,
      fun x => ⟨x,(same x x).mpr rfl⟩,?_⟩
    intro a b x y ax by'
    obtain rfl : a = x := Subtype.ext ((same a x).mp ax)
    obtain rfl : b = y := Subtype.ext ((same b y).mp by')
    exact (read a b).trans ((hs.2.2 a.val b.val).trans
      ((and_iff_right a.property).trans (and_iff_right b.property))).symm
  let φ : Formula 1 4 := pr_base_m (Formula.extensionalEq .newest (.bound 1))
  have cf : φ.FreeClosed := pr_base_closed_l _ (by simp)
  let ψ : BinarySchema 2 := ⟨closedₛ[cf] φ⟩
  let η := σ.push ⟨u,uy⟩
  have col (x w : N₀.Domain) : ψ.denote η x w ↔ w.val = x.val := by
    simp only [ψ,schema_read]
    exact (pr_base_sat_l I k dst ty ((η.push x).push w) _ (.atom ..)).trans
      (Formula.satisfies_extensionalEq_iff_eq Z.1 _ .newest (.bound 1))
  apply defW.quotient_l I Z hw hs dst.1 diag ty dy dy ψ η
  intro x xd
  let z : N₀.Domain := ⟨x,dy x xd⟩
  exact ⟨⟨z,(col z z).mpr rfl⟩,fun w h => (same w z).mpr ((col z w).mp h)⟩

omit hs dst in
include Z in
/-- 在原结构中由无参存在式定义，且已经可截取的扩张保留凝聚选择。 -/
theoremₛ Rwc_model_d.change_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ob : M.IsOrdinal β) (ly : Ja_value_d A' β Y)
    (ky : M.MemberSubset κ Y) (model : Rwc_model_d k ω X N κ W Y B c R)
    (ce : Ra_closed_d E Y) (ey : M.MemberSubset E Y)
    {φ} (pr : Pr_sigma1_d φ) (cf : φ.FreeClosed)
    (read : ∀ η : Env (smdl_structure_l I (R := R) model.1.1.2.1) 1,
      Formula.satisfies η φ ↔ M.mem (η.bound 0).val E) :
    ∃ e S, Rwc_model_d k ω X N κ W Y E e S ∧ Rwc_extension_d k ω X Y B c E e := by
  have hs := model.1
  have cl := model.2.1
  have ty := ja_value_trans_l K ly
  haveₛ⟨p,py,cond⟩ := model.2.2.2
  let L := N₁
  let η : Env L 0 := ⟨Fin.elim0,fun _ => ⟨p,py⟩⟩
  haveₛ⟨e,S,dst⟩ := spred_exists_l I Z hs.1.2.1 ey
  suffices ext : Rwc_extension_d k ω X Y B c E e from
    ⟨e,S,⟨dst,ce,old.definition_l Z hw hs dst ty cl.1 ky model.2.2.1,p,py,ext.cond_l cond⟩,ext⟩
  intro H h
  have base := h.forget_l Z ob ly dst (old.cut_pure_l Z dst ty ce) hw hs cl
  haveₛ⟨r,_,rw⟩ := hw.1.1
  haveₛ⟨V,C,F,j,d,T,tv,iso,bij,inv,mark,src,emb⟩ := base.collapse_l Z hw ty hs (base.2.1 r rw)
  have orig : Rwc_iso_d H B V C F := rwc_iso_iff_l.mpr ⟨tv,iso,mark⟩
  obtainₛ P,cap := ⟪x ∈ V | ∃ y ∈ E, rd_entry0_sat_l(y,x,F)⟫
  have pv : M.MemberSubset P V := fun x xp => ((cap x).mp xp).1
  have image : Rwc_iso_d H E V P F := by
    refine rwc_iso_iff_l.mpr ⟨tv,iso,fun x => (cap x).trans ⟨fun a => a.2,?_⟩⟩
    rintro ⟨y,ye,yx⟩
    exact ⟨(iso.function.bound_l yx).2,y,ye,yx⟩
  have law (x) (xv : M.mem x V) (y : L.Domain) (xy : Rd_entry_d x y.val j) :
      M.mem x P ↔ Formula.satisfies (η.push y) φ := by
    refine (cap x).trans ((and_iff_right xv).trans (Iff.trans ?_ (read (η.push y)).symm))
    exact ⟨fun ⟨z,ze,zx⟩ => emb.inject.1.1.2 _ _ _ ((inv _ _).mpr zx) xy ▸ ze,
      fun ye => ⟨y.val,ye,(inv _ _).mp xy⟩⟩
  have store (D γ U : M.Domain) (og : M.IsOrdinal γ) (lu : Ja_value_d D γ U)
      (vu : M.mem V U) (cu : M.mem C U) :=
    emb.collect_l Z hw og lu tv src vu cu vu (fun _ h => h) pv hs bij pr cf η (fun i => i.elim0) law
  refine ⟨base,?_,?recover⟩
  case recover =>
    intro V' C' F' iso'
    obtain ⟨rfl,rfl,rfl⟩ := orig.unique_l Z iso'
    exact ⟨P,image,store⟩
  intro good
  refine ⟨V,P,F,image,?_⟩
  rcases good.read_l Z orig with ⟨vx,cx⟩ | ⟨vy,cb⟩
  · exact .inl ⟨vx,store _ _ _ oa lx vx cx⟩
  subst V C
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 hs src
  refine .inr ⟨rfl,Z.1.eq_of_same_members P E fun x => ?_⟩
  have inside (xy : M.mem x Y) : M.mem x P ↔ M.mem x E := by
    haveₛ⟨y,yy,f⟩ := emb.inject.1.2.2 x xy
    let z : L.Domain := ⟨x,xy⟩
    let w : L.Domain := ⟨y,yy⟩
    have pair : ∀ i, Rd_entry_d ((η.push z).bound i).val ((η.push w).bound i).val j := by rowₛ
    exact (law x xy w f).trans ((emb.source φ cf pr _ _ pair).symm.trans (read (η.push z)))
  balance via []

omit hs dst in
include Z in
/-- 在第一投射达到高度的极限宏层，增加无参数 Σ₁ 谓词不破坏最小高度的条件。 -/
theoremₛ Rwc_model_d.expand_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (lb : M.IsLimitOrdinal β) (ly : Ja_value_d A' β Y) (ht : Ra_height_d θ Y)
    (ky : M.MemberSubset κ Y) (model : Rwc_model_d k ω X N κ W Y B c R)
    (proj : Ra_pr1_d k ω c Y θ) (ey : M.MemberSubset E Y)
    {φ} (pr : Pr_sigma1_d φ) (cf : φ.FreeClosed)
    (read : ∀ η : Env (smdl_structure_l I (R := R) model.1.1.2.1) 1,
      Formula.satisfies η φ ↔ M.mem (η.bound 0).val E) :
    ∃ e S, Rwc_model_d k ω X N κ W Y E e S ∧ Rwc_extension_d k ω X Y B c E e := by
  have hs := model.1
  have cl := model.2.1
  have ty := ja_value_trans_l K ly
  haveₛ⟨p,py,_⟩ := model.2.2.2
  let L := N₁
  let η : Env L 0 := ⟨Fin.elim0,fun _ => ⟨p,py⟩⟩
  haveₛ⟨a,n,G,r,i,m,s,ha,iw,mw,fn,code⟩ := pr_s1_query_l Z hw hs ty (fun _ h => h) py pr cf η (fun i => i.elim0)
  have defE : Ra_s1_subset_d I ω c Y Y E := by
    refine ⟨a,n,G,r,m,s,p,i,ha,mw,fn,py,iw,fun x =>
      (and_iff_right_of_imp (ey x)).symm.trans (and_congr_right fun xy => ?_)⟩
    let z : L.Domain := ⟨x,xy⟩
    exact (read (η.push z)).symm.trans (code z).symm
  have ce := proj.trace_l Z hw lb.1 ly hs cl lb ly ht (fun _ h => h) (fun _ _ _ h _ => h) defE
  exact model.change_l Z hw old oa lx lb.1 ly ky ce ey pr cf read

end YesMetaZFC.SetTheory.InnerModel

import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceModel
import YesMetaZFC.Model.Forcing.Boolean.GroundGeneric

section _merged_0_BoundedRepresentative
/-! # KP 中的有界代表函数 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

/-- 把值不属于 A 的行换成同一个元素。图在 κ×A 内由 Δ₀ 分离给出。 -/
theorem il_bound_function_l (kp : M.Models KP) {κ X A f z : M.Domain}
    (hf : Fn0_d κ X f) (zA : M.mem z A) :
    ∃ g, Fn0_d κ A g ∧ ∀ i y, M.mem y A → Rd_entry_d i y f → Rd_entry_d i y g := by
  obtain_dep ⟨P,prod⟩ := KP.kprod_exists_l kp κ A
  let ρ : Env M 4 := ⟨fun j => [z,f,A,κ].get j,fun _ => κ⟩
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ Formula.existsMem (.bound 4) (Formula.existsMem (.bound 4)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
        (.disj (rd_entry0_m (.bound 1) .newest (.bound 4))
          (.conj (.neg (Formula.existsMem (.bound 5) (rd_entry0_m (.bound 2) .newest (.bound 5))))
            (Formula.extensionalEq .newest (.bound 3))))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.disj (rd_entry0_delta_l ..) (.conj (.neg (.existsMem _ (rd_entry0_delta_l ..))) (.atom _ _ _))))) }
  let good (i y : M.Domain) := Rd_entry_d i y f ∨ (¬ (∃ a, M.mem a A ∧ Rd_entry_d i a f) ∧ y = z)
  have read p : φ.toUnarySchema.denote ρ p ↔
      ∃ i, M.mem i κ ∧ ∃ y, M.mem y A ∧ KPair_d M p i y ∧ good i y := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_disj_iff,Formula.satisfies_neg_iff,kpair0_sat_l kp.1,rd_entry0_sat_l kp.1,
      Formula.satisfies_extensionalEq_iff_eq kp.1]
    rfl
  obtain_dep ⟨g,sep⟩ := KP.separation_exists_d kp φ ρ P
  have graph i y : Rd_entry_d i y g ↔ M.mem i κ ∧ M.mem y A ∧ good i y := by
    constructor
    · rintro ⟨p,hp,hg⟩
      obtain_dep ⟨a,ha,b,hb,pair,h⟩ := (read p).mp ((sep p).mp hg).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair hp
      exact ⟨ha,hb,h⟩
    · rintro ⟨hi,hy,h⟩
      obtain_dep ⟨p,hp⟩ := (kp_pair_l kp).total i y
      exact ⟨p,hp,(sep p).mpr ⟨(prod p).mpr ⟨i,hi,y,hy,hp⟩,(read p).mpr ⟨i,hi,y,hy,hp,h⟩⟩⟩
  refine ⟨g,⟨?_,?_,?_⟩,fun i y hy iy => (graph i y).mpr ⟨(hf.bound_l iy).1,hy,.inl iy⟩⟩
  · intro p hp
    exact (prod p).mp ((sep p).mp hp).1
  · intro i hi
    classical
    by_cases h : ∃ y, M.mem y A ∧ Rd_entry_d i y f
    · obtain_dep ⟨y,hy,iy⟩ := h
      exact ⟨y,hy,(graph i y).mpr ⟨hi,hy,.inl iy⟩⟩
    · exact ⟨z,zA,(graph i z).mpr ⟨hi,zA,.inr ⟨h,rfl⟩⟩⟩
  · intro i _ a ha b hb ia ib
    rcases ((graph i a).mp ia).2.2 with h | ⟨no,eq⟩
    · rcases ((graph i b).mp ib).2.2 with k | ⟨no,_⟩
      · exact (fn0_function_l kp hf).1.2 i a b h k
      · exact (no ⟨a,ha,h⟩).elim
    · rcases ((graph i b).mp ib).2.2 with k | ⟨_,eq'⟩
      · exact (no ⟨b,hb,k⟩).elim
      · exact eq.trans eq'.symm

section
variable (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)
variable {c N R : M.Domain} (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c N R) (tr : M.TransitiveSet N)
include Z src tr
local notation "L[" z "," h "]" => smdl_structure_l (kp_pair_l (ZF.modelsKP z)) (R := R) (And.left (And.right (And.left h)))

private theorem il_function_image_l (κ A f : (L[Z,src]).Domain) :
    Fn0_d κ A f ↔ Fn0_d κ.val A.val f.val := by
  let ρ : Env L[Z,src] 3 := ⟨fun j => [κ,A,f].get j,fun _ => f⟩
  let a : Term 3 := .bound 0
  let b : Term 3 := .bound 1
  let g : Term 3 := .bound 2
  exact (fn0_sat_l (smem_ext_l I src.1 src.2 tr Z.1) ρ a b g).symm.trans
    ((smem_delta_image_l I src tr (fn0_delta_l a b g) ρ).trans (fn0_sat_l Z.1 _ a b g))

private theorem il_entry_image_l (x y f : (L[Z,src]).Domain) :
    Rd_entry_d x y f ↔ Rd_entry_d x.val y.val f.val := by
  let ρ : Env L[Z,src] 3 := ⟨fun j => [x,y,f].get j,fun _ => f⟩
  let a : Term 3 := .bound 0
  let b : Term 3 := .bound 1
  let g : Term 3 := .bound 2
  exact (rd_entry0_sat_l (smem_ext_l I src.1 src.2 tr Z.1) ρ a b g).symm.trans
    ((smem_delta_image_l I src tr (rd_entry0_delta_l a b g) ρ).trans (rd_entry0_sat_l Z.1 _ a b g))

/-- 有界替换的实际图属于大模型，且保持原来已落在小模型的全部行。 -/
theorem il_bound_member_l (kp : (L[Z,src]).Models KP) {κ A f z : M.Domain}
    (kN : M.mem κ N) (aN : M.mem A N) (fN : M.mem f N)
    (hf : Fn0_d κ N f) (zA : M.mem z A) :
    ∃ g, M.mem g N ∧ Fn0_d κ A g ∧ ∀ i y, M.mem y A → Rd_entry_d i y f → Rd_entry_d i y g := by
  let k : (L[Z,src]).Domain := ⟨κ,kN⟩
  let a : (L[Z,src]).Domain := ⟨A,aN⟩
  let F : (L[Z,src]).Domain := ⟨f,fN⟩
  let v : (L[Z,src]).Domain := ⟨z,tr A aN z zA⟩
  -- 实际值域由两次并集界定，故它本身有大模型内部的有界容器。
  obtain_dep ⟨B,ub⟩ := KP.exists_union kp F
  obtain_dep ⟨C,uc⟩ := KP.exists_union kp B
  have fC : Fn0_d κ C.val f := hf.retarget_l (fun i y iy => by
    have yN := (hf.bound_l iy).2
    obtain_dep ⟨p,hp,pf⟩ := iy
    obtain_dep ⟨_,q,_,pair,hpq⟩ := hp
    have hq := (hpq q).mpr (.inr rfl)
    have pN := tr f fN p pf
    have qN := tr p pN q hq
    let p' : (L[Z,src]).Domain := ⟨p,pN⟩
    let q' : (L[Z,src]).Domain := ⟨q,qN⟩
    let y' : (L[Z,src]).Domain := ⟨y,yN⟩
    have mp := smem_member_l I src.1 src.2
    exact (mp y' C).mp ((uc y').mpr ⟨q',(ub q').mpr ⟨p',(mp p' F).mpr pf,(mp q' p').mpr hq⟩,
      (mp y' q').mpr (pair y |>.mpr (.inr rfl))⟩))
  obtain_dep ⟨g,fn,agree⟩ := il_bound_function_l kp ((il_function_image_l Z src tr k C F).mpr fC)
    ((smem_member_l I src.1 src.2 v a).mpr zA)
  refine ⟨g.val,g.property,(il_function_image_l Z src tr k a g).mp fn,fun i y hy iy => ?_⟩
  let i' : (L[Z,src]).Domain := ⟨i,tr κ kN i (hf.bound_l iy).1⟩
  let y' : (L[Z,src]).Domain := ⟨y,tr A aN y hy⟩
  exact (il_entry_image_l Z src tr i' y' g).mp
    (agree i' y' ((smem_member_l I src.1 src.2 y' a).mpr hy) ((il_entry_image_l Z src tr i' y' F).mpr iy))

/-- 常值代表在原传递源内部由 κ 与一元集的积给出。 -/
theorem il_const_member_l (kp : (L[Z,src]).Models KP) {κ x A : M.Domain}
    (kN : M.mem κ N) (xN : M.mem x N) (xA : M.mem x A) :
    ∃ f, M.mem f N ∧ Fn0_d κ A f ∧ ∀ i, M.mem i κ → Rd_entry_d i x f := by
  let k : (L[Z,src]).Domain := ⟨κ,kN⟩
  let a : (L[Z,src]).Domain := ⟨x,xN⟩
  obtain_dep ⟨s,sing⟩ := KP.exists_singleton kp a
  obtain_dep ⟨f,prod⟩ := KP.kprod_exists_l kp k s
  have row i : (L[Z,src]).mem i k → Rd_entry_d i a f := by
    intro hi
    obtain_dep ⟨p,hp⟩ := (kp_pair_l kp).total i a
    exact ⟨p,hp,(prod p).mpr ⟨i,hi,a,(sing a).mpr rfl,hp⟩⟩
  have fn : Fn0_d k s f := ⟨fun p h => (prod p).mp h,
    fun i hi => ⟨a,(sing a).mpr rfl,row i hi⟩,
    fun _ _ x hx y hy _ _ => ((sing x).mp hx).trans ((sing y).mp hy).symm⟩
  have single y (hy : M.mem y s.val) : y = x := by
    let y' : (L[Z,src]).Domain := ⟨y,tr s.val s.property y hy⟩
    exact congrArg Subtype.val ((sing y').mp ((smem_member_l I src.1 src.2 y' s).mpr hy))
  refine ⟨f.val,f.property,((il_function_image_l Z src tr k s f).mp fn).mono_target_l
    (fun y hy => (single y hy).symm ▸ xA),fun i hi => ?_⟩
  let i' : (L[Z,src]).Domain := ⟨i,tr κ kN i hi⟩
  exact (il_entry_image_l Z src tr i' a f).mp (row i' ((smem_member_l I src.1 src.2 i' k).mpr hi))

end

end YesMetaZFC.SetTheory.Pmax
end _merged_0_BoundedRepresentative

section _merged_1_SuccessorRaw
/-! # 泛型迭代后继阶段的原始商及全部小模型像 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 每个大模型稠密集先与实际条件域求交。同一个小模型滤子已经命中这个交集。 -/
theorem il_generic_l {D N d S Q T U : M.Domain}
    (trN : M.TransitiveSet N) (dN : M.mem D N) (qD : M.mem Q D)
    (dst : Smem_d I d N S) (kpN : (smdl_structure_l I (R := S) dst.1.2.1).Models KP)
    (subsets : ∀ A, M.mem A N → M.MemberSubset A Q → M.mem A D)
    (g : Gset_d Q T Q D U) : Gset_d Q T Q N U := by
  let L := smdl_structure_l I (R := S) dst.1.2.1
  let q : L.Domain := ⟨Q,trN D dN Q qD⟩
  have mem (x y : L.Domain) := smem_member_l I dst.1 dst.2 x y
  refine ⟨g.proper,g.inhabited,g.upward,g.directed,?_⟩
  intro p pu A aN dense
  let a : L.Domain := ⟨A,aN⟩
  obtain_dep ⟨B,hB⟩ := KP.intersection_exists_d kpN a q
  have cut x : M.mem x B.val ↔ M.mem x A ∧ M.mem x Q := by
    constructor
    · intro h
      let v : L.Domain := ⟨x,trN B.val B.property x h⟩
      obtain_dep ⟨va,vq⟩ := (hB v).mp ((mem v B).mpr h)
      exact ⟨(mem v a).mp va,(mem v q).mp vq⟩
    · rintro ⟨xa,xq⟩
      let v : L.Domain := ⟨x,trN A aN x xa⟩
      exact (mem v B).mp ((hB v).mpr ⟨(mem v a).mpr xa,(mem v q).mpr xq⟩)
  have bD := subsets B.val B.property (fun x h => ((cut x).mp h).2)
  obtain_dep ⟨r,ru,rb⟩ := g.meets p pu B.val bD (fun s hs => by
    obtain_dep ⟨t,ts,ta⟩ := dense s hs
    exact ⟨t,ts,(cut t).mpr ⟨ta,ts.1⟩⟩)
  exact ⟨r,ru,((cut r).mp rb).1⟩

/-- 以实际包含为序的泛型集直接提供约化幂所需的滤基。 -/
theorem il_filter_base_l {κ Q T U D : M.Domain} (κQ : M.mem κ Q)
    (bound : ∀ p, M.mem p Q → M.MemberSubset p κ)
    (order : ∀ p q, Entry_d M p q T ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset p q)
    (g : Gset_d Q T Q D U) : FilterZF.Base_d (ℳ := M) κ U := by
  have up p hp := bound p (g.proper p hp).1
  obtain ⟨p₀,hp₀⟩ := g.inhabited
  have top := g.upward p₀ κ hp₀ κQ ((order p₀ κ).mpr ⟨(g.proper p₀ hp₀).1,κQ,up p₀ hp₀⟩)
  refine ⟨up,top,fun p q hp hq => ?_⟩
  obtain_dep ⟨r,hr,rp,rq⟩ := g.directed p q hp hq
  exact ⟨r,hr,((order r p).mp rp).2.2,((order r q).mp rq).2.2⟩

/-- 用同一滤子构造两份实际函数商。保留代表图的单射，满到大商中
    小模型常值类的全部前驱。原始商无需预先良基。 -/
theorem il_successor_raw_l {κ D N c R d S Q T U : M.Domain}
    (trD : M.TransitiveSet D) (trN : M.TransitiveSet N) (dN : M.mem D N) (κD : M.mem κ D)
    (src : Smem_d I c D R) (dst : Smem_d I d N S)
    (kpD : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (kpN : (smdl_structure_l I (R := S) dst.1.2.1).Models KP)
    (closed : ∀ f, M.mem f N → M.IsSetFunctionFromTo I f κ D → M.mem f D)
    (qD : M.mem Q D) (κQ : M.mem κ Q)
    (subsets : ∀ A, M.mem A N → M.MemberSubset A Q → M.mem A D)
    (bound : ∀ p, M.mem p Q → M.MemberSubset p κ)
    (order : ∀ p q, Entry_d M p q T ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset p q)
    (g : Gset_d Q T Q D U) :
    Gset_d Q T Q N U ∧ ∃ F G a b p q B C R₀ S₀ j m,
      (∀ f, M.mem f F ↔ M.mem f D ∧ Fn0_d κ D f) ∧
      (∀ f, M.mem f G ↔ M.mem f N ∧ Fn0_d κ N f) ∧
      Rp_model_d I κ D U R a F p B R₀ ∧ Rp_model_d I κ N U S b G q C S₀ ∧
      M.IsSetInjectionFromTo I j B C ∧
      (∀ f x y, Rd_entry_d f x p → Rd_entry_d f y q → Rd_entry_d x y j) ∧
      (∀ x y x' y', Rd_entry_d x x' j → Rd_entry_d y y' j →
        (Rd_entry_d x y R₀ ↔ Rd_entry_d x' y' S₀)) ∧
      (∃ f, M.mem f G ∧ (∀ i, M.mem i κ → Rd_entry_d i D f) ∧ Rd_entry_d f m q) ∧
      (∀ y, Rd_entry_d y m S₀ ↔ ∃ x, Rd_entry_d x y j) ∧
      ∀ x, M.mem x D → ∃ f v w, (∀ i, M.mem i κ → Rd_entry_d i x f) ∧
        Rd_entry_d f v p ∧ Rd_entry_d f w q ∧ Rd_entry_d v w j := by
  refine ⟨il_generic_l Z trN dN qD dst kpN subsets g,?_⟩
  have sub : M.MemberSubset D N := trN D dN
  have κN := sub κ κD
  have base := il_filter_base_l κQ bound order g
  obtain_dep ⟨k,kD,fk,_⟩ := il_const_member_l Z src trD kpD κD κD κD
  obtain_dep ⟨l,lN,fl,const⟩ := il_const_member_l Z dst trN kpN κN dN dN
  obtain_dep ⟨F,a,p,B,R₀,small,rp⟩ := rp_family_model_l I Z base kD fk R
  obtain_dep ⟨G,b,q,C,S₀,large,rq⟩ := rp_family_model_l I Z base lN fl S
  have incl : M.MemberSubset F G := fun f hf => by
    obtain_dep ⟨h,ff⟩ := (small f).mp hf
    exact (large f).mpr ⟨sub f h,ff.mono_target_l sub⟩
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => κ⟩
  let φ : BinarySchema 0 := BinarySchema.identityValue
  have read x y : φ.denote ρ x y ↔ x = y := Formula.denote_identityValue_iff Z.1 ρ x y
  obtain_dep ⟨e,ef,es⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := F) (target := G)
    (fun x _ => ⟨x,(read x x).mpr rfl⟩)
    (fun x _ y z hy hz => ((read x y).mp hy).symm.trans ((read x z).mp hz))
    (fun x y hx hy => ((read x y).mp hy) ▸ incl x hx)
  have eq {f g} (hf : M.mem f F) : Rp_eq_d D U f g ↔ Rp_eq_d N U f g := by
    refine exists_congr fun A => and_congr_right fun _ => forall_congr' fun i => imp_congr_right fun _ => ?_
    exact ⟨fun ⟨x,hx,hf,hg⟩ => ⟨x,sub x hx,hf,hg⟩,
      fun ⟨x,_,h,hg⟩ => ⟨x,((rp.map.functions f hf).bound_l h).2,h,hg⟩⟩
  obtain_dep ⟨j,ji,lift⟩ := rp_lift_exists_l I Z base base rp.map rq.map ef (fun f g f' g' u v => by
    have a := (read f f').mp ((es f f').mp u).2
    have b := (read g g').mp ((es g g').mp v).2
    subst f'; subst g'
    exact eq (ef.input_mem_of_pairMember u))
  have row f x y (fx : Rd_entry_d f x p) (fy : Rd_entry_d f y q) : Rd_entry_d x y j :=
    lift f f x y ((es f f).mpr ⟨rp.map.projection.input_mem_of_pairMember fx,(read f f).mpr rfl⟩) fx fy
  have rep x x' (xx : Rd_entry_d x x' j) : ∃ f, Rd_entry_d f x p ∧ Rd_entry_d f x' q := by
    obtain_dep ⟨f,fx⟩ := (rp.map.range x).mp (ji.1.input_mem_of_pairMember xx)
    obtain_dep ⟨y,_,fy⟩ := rq.map.projection.2.2 f (incl f (rp.map.projection.input_mem_of_pairMember fx))
    exact ⟨f,fx,ji.1.1.2 x y x' (row f x y fx fy) xx ▸ fy⟩
  have rel {f g} (fF : M.mem f F) (gF : M.mem g F) :
      Rp_rel_d I D U R f g ↔ Rp_rel_d I N U S f g := by
    constructor
    · rintro ⟨A,hA,h⟩
      refine ⟨A,hA,fun i hi => ?_⟩
      obtain_dep ⟨x,xD,y,yD,ix,iy,xy⟩ := h i hi
      exact_pack ⟨x,sub x xD,y,sub y yD,ix,iy,(dst.2 x y).mpr
        ⟨sub x xD,sub y yD,((src.2 x y).mp xy).2.2⟩⟩
    · rintro ⟨A,hA,h⟩
      refine ⟨A,hA,fun i hi => ?_⟩
      obtain_dep ⟨x,_,y,_,ix,iy,xy⟩ := h i hi
      have xD := ((rp.map.functions f fF).bound_l ix).2
      have yD := ((rp.map.functions g gF).bound_l iy).2
      exact_pack ⟨x,xD,y,yD,ix,iy,(src.2 x y).mpr ⟨xD,yD,((dst.2 x y).mp xy).2.2⟩⟩
  have lG := (large l).mpr ⟨lN,fl⟩
  obtain_dep ⟨m,_,lm⟩ := rq.map.projection.2.2 l lG
  refine_pack ⟨F,G,a,b,p,q,B,C,R₀,S₀,j,m,small,large,rp,rq,ji,row,?_,⟨l,lG,const,lm⟩,?_,?_⟩
  · intro x y x' y' xx yy
    obtain_dep ⟨f,fx,fx'⟩ := rep x x' xx
    obtain_dep ⟨g,gy,gy'⟩ := rep y y' yy
    exact (rp.relation f g x y fx gy).trans ((rel (rp.map.projection.input_mem_of_pairMember fx)
      (rp.map.projection.input_mem_of_pairMember gy)).trans (rq.relation f g x' y' fx' gy').symm)
  · intro y
    constructor
    · intro ym
      have yC := (rq.code.2.2.2 y m ym).1
      obtain_dep ⟨f,fy⟩ := (rq.map.range y).mp yC
      obtain_dep ⟨fN,ff⟩ := (large f).mp (rq.map.projection.input_mem_of_pairMember fy)
      obtain_dep ⟨A,au,read⟩ := (rq.relation f l y m fy lm).mp ym
      obtain_dep ⟨h,hN,fh,agree⟩ := il_bound_member_l Z dst trN kpN κN dN fN ff κD
      have hD := closed h hN (fn0_function_l (ZF.modelsKP Z) fh)
      have hF := (small h).mpr ⟨hD,fh⟩
      obtain_dep ⟨x,_,hx⟩ := rp.map.projection.2.2 h hF
      obtain_dep ⟨z,_,hz⟩ := rq.map.projection.2.2 h (incl h hF)
      have equiv : Rp_eq_d N U f h := ⟨A,au,fun i hi => by
        obtain_dep ⟨v,vN,w,_,iv,iw,vw⟩ := read i hi
        have iw' := const i (base.bounds A au i hi)
        have e := (fn0_function_l (ZF.modelsKP Z) fl).1.2 i w D iw iw'
        have vd := e ▸ ((dst.2 v w).mp vw).2.2
        exact ⟨v,vN,iv,agree i v vd iv⟩⟩
      have ez := (rp_kernel_l I Z.1 base rq.map fy hz).mpr equiv
      exact ⟨x,ez.symm ▸ row h x z hx hz⟩
    · rintro ⟨x,xy⟩
      obtain_dep ⟨f,fx,fy⟩ := rep x y xy
      have ff := rp.map.functions f (rp.map.projection.input_mem_of_pairMember fx)
      exact (rq.relation f l y m fy lm).mpr ⟨κ,base.top,fun i hi => by
        obtain_dep ⟨v,vD,iv⟩ := ff.2.1 i hi
        exact ⟨v,sub v vD,D,dN,iv,const i hi,(dst.2 v D).mpr ⟨sub v vD,dN,vD⟩⟩⟩
  · intro x xD
    obtain_dep ⟨f,fd,ff,read⟩ := il_const_member_l Z src trD kpD κD xD xD
    have fF := (small f).mpr ⟨fd,ff⟩
    obtain_dep ⟨v,_,fv⟩ := rp.map.projection.2.2 f fF
    obtain_dep ⟨w,_,fw⟩ := rq.map.projection.2.2 f (incl f fF)
    exact_pack ⟨f,v,w,read,fv,fw,row f v w fv fw⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_SuccessorRaw

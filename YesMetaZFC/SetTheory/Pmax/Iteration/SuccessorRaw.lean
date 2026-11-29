import YesMetaZFC.SetTheory.Pmax.Iteration.BoundedRepresentative
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceModel
import YesMetaZFC.Model.Forcing.Boolean.GroundGeneric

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
  obtain ⟨B,hB⟩ := KP.intersection_exists_d kpN a q
  have cut x : M.mem x B.val ↔ M.mem x A ∧ M.mem x Q := by
    constructor
    · intro h
      let v : L.Domain := ⟨x,trN B.val B.property x h⟩
      obtain ⟨va,vq⟩ := (hB v).mp ((mem v B).mpr h)
      exact ⟨(mem v a).mp va,(mem v q).mp vq⟩
    · rintro ⟨xa,xq⟩
      let v : L.Domain := ⟨x,trN A aN x xa⟩
      exact (mem v B).mp ((hB v).mpr ⟨(mem v a).mpr xa,(mem v q).mpr xq⟩)
  have bD := subsets B.val B.property (fun x h => ((cut x).mp h).2)
  obtain ⟨r,ru,rb⟩ := g.meets p pu B.val bD (fun s hs => by
    obtain ⟨t,ts,ta⟩ := dense s hs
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
  obtain ⟨r,hr,rp,rq⟩ := g.directed p q hp hq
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
  obtain ⟨k,kD,fk,_⟩ := il_const_member_l Z src trD kpD κD κD κD
  obtain ⟨l,lN,fl,const⟩ := il_const_member_l Z dst trN kpN κN dN dN
  obtain ⟨F,a,p,B,R₀,small,rp⟩ := rp_family_model_l I Z base kD fk R
  obtain ⟨G,b,q,C,S₀,large,rq⟩ := rp_family_model_l I Z base lN fl S
  have incl : M.MemberSubset F G := fun f hf => by
    obtain ⟨h,ff⟩ := (small f).mp hf
    exact (large f).mpr ⟨sub f h,ff.mono_target_l sub⟩
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => κ⟩
  let φ : BinarySchema 0 := BinarySchema.identityValue
  have read x y : φ.denote ρ x y ↔ x = y := Formula.denote_identityValue_iff Z.1 ρ x y
  obtain ⟨e,ef,es⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := F) (target := G)
    (fun x _ => ⟨x,(read x x).mpr rfl⟩)
    (fun x _ y z hy hz => ((read x y).mp hy).symm.trans ((read x z).mp hz))
    (fun x y hx hy => ((read x y).mp hy) ▸ incl x hx)
  have eq {f g} (hf : M.mem f F) : Rp_eq_d D U f g ↔ Rp_eq_d N U f g := by
    refine exists_congr fun A => and_congr_right fun _ => forall_congr' fun i => imp_congr_right fun _ => ?_
    exact ⟨fun ⟨x,hx,hf,hg⟩ => ⟨x,sub x hx,hf,hg⟩,
      fun ⟨x,_,h,hg⟩ => ⟨x,((rp.map.functions f hf).bound_l h).2,h,hg⟩⟩
  obtain ⟨j,ji,lift⟩ := rp_lift_exists_l I Z base base rp.map rq.map ef (fun f g f' g' u v => by
    have a := (read f f').mp ((es f f').mp u).2
    have b := (read g g').mp ((es g g').mp v).2
    subst f'; subst g'
    exact eq (ef.input_mem_of_pairMember u))
  have row f x y (fx : Rd_entry_d f x p) (fy : Rd_entry_d f y q) : Rd_entry_d x y j :=
    lift f f x y ((es f f).mpr ⟨rp.map.projection.input_mem_of_pairMember fx,(read f f).mpr rfl⟩) fx fy
  have rep x x' (xx : Rd_entry_d x x' j) : ∃ f, Rd_entry_d f x p ∧ Rd_entry_d f x' q := by
    obtain ⟨f,fx⟩ := (rp.map.range x).mp (ji.1.input_mem_of_pairMember xx)
    obtain ⟨y,_,fy⟩ := rq.map.projection.2.2 f (incl f (rp.map.projection.input_mem_of_pairMember fx))
    exact ⟨f,fx,ji.1.1.2 x y x' (row f x y fx fy) xx ▸ fy⟩
  have rel {f g} (fF : M.mem f F) (gF : M.mem g F) :
      Rp_rel_d I D U R f g ↔ Rp_rel_d I N U S f g := by
    constructor
    · rintro ⟨A,hA,h⟩
      refine ⟨A,hA,fun i hi => ?_⟩
      obtain ⟨x,xD,y,yD,ix,iy,xy⟩ := h i hi
      exact ⟨x,sub x xD,y,sub y yD,ix,iy,(dst.2 x y).mpr
        ⟨sub x xD,sub y yD,((src.2 x y).mp xy).2.2⟩⟩
    · rintro ⟨A,hA,h⟩
      refine ⟨A,hA,fun i hi => ?_⟩
      obtain ⟨x,_,y,_,ix,iy,xy⟩ := h i hi
      have xD := ((rp.map.functions f fF).bound_l ix).2
      have yD := ((rp.map.functions g gF).bound_l iy).2
      exact ⟨x,xD,y,yD,ix,iy,(src.2 x y).mpr ⟨xD,yD,((dst.2 x y).mp xy).2.2⟩⟩
  have lG := (large l).mpr ⟨lN,fl⟩
  obtain ⟨m,_,lm⟩ := rq.map.projection.2.2 l lG
  refine ⟨F,G,a,b,p,q,B,C,R₀,S₀,j,m,small,large,rp,rq,ji,row,?_,⟨l,lG,const,lm⟩,?_,?_⟩
  · intro x y x' y' xx yy
    obtain ⟨f,fx,fx'⟩ := rep x x' xx
    obtain ⟨g,gy,gy'⟩ := rep y y' yy
    exact (rp.relation f g x y fx gy).trans ((rel (rp.map.projection.input_mem_of_pairMember fx)
      (rp.map.projection.input_mem_of_pairMember gy)).trans (rq.relation f g x' y' fx' gy').symm)
  · intro y
    constructor
    · intro ym
      have yC := (rq.code.2.2.2 y m ym).1
      obtain ⟨f,fy⟩ := (rq.map.range y).mp yC
      obtain ⟨fN,ff⟩ := (large f).mp (rq.map.projection.input_mem_of_pairMember fy)
      obtain ⟨A,au,read⟩ := (rq.relation f l y m fy lm).mp ym
      obtain ⟨h,hN,fh,agree⟩ := il_bound_member_l Z dst trN kpN κN dN fN ff κD
      have hD := closed h hN (fn0_function_l (ZF.modelsKP Z) fh)
      have hF := (small h).mpr ⟨hD,fh⟩
      obtain ⟨x,_,hx⟩ := rp.map.projection.2.2 h hF
      obtain ⟨z,_,hz⟩ := rq.map.projection.2.2 h (incl h hF)
      have equiv : Rp_eq_d N U f h := ⟨A,au,fun i hi => by
        obtain ⟨v,vN,w,_,iv,iw,vw⟩ := read i hi
        have iw' := const i (base.bounds A au i hi)
        have e := (fn0_function_l (ZF.modelsKP Z) fl).1.2 i w D iw iw'
        have vd := e ▸ ((dst.2 v w).mp vw).2.2
        exact ⟨v,vN,iv,agree i v vd iv⟩⟩
      have ez := (rp_kernel_l I Z.1 base rq.map fy hz).mpr equiv
      exact ⟨x,ez.symm ▸ row h x z hx hz⟩
    · rintro ⟨x,xy⟩
      obtain ⟨f,fx,fy⟩ := rep x y xy
      have ff := rp.map.functions f (rp.map.projection.input_mem_of_pairMember fx)
      exact (rq.relation f l y m fy lm).mpr ⟨κ,base.top,fun i hi => by
        obtain ⟨v,vD,iv⟩ := ff.2.1 i hi
        exact ⟨v,sub v vD,D,dN,iv,const i hi,(dst.2 v D).mpr ⟨sub v vD,dN,vD⟩⟩⟩
  · intro x xD
    obtain ⟨f,fd,ff,read⟩ := il_const_member_l Z src trD kpD κD xD xD
    have fF := (small f).mpr ⟨fd,ff⟩
    obtain ⟨v,_,fv⟩ := rp.map.projection.2.2 f fF
    obtain ⟨w,_,fw⟩ := rq.map.projection.2.2 f (incl f fF)
    exact ⟨f,v,w,read,fv,fw,row f v w fv fw⟩

end YesMetaZFC.SetTheory.Pmax

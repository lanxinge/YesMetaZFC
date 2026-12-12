import YesMetaZFC.SetTheory.Topology.RealOrder
import YesMetaZFC.SetTheory.Topology.BoundedImage

/-! # 实数线的整数闭区间穷尽 -/

namespace YesMetaZFC.SetTheory.Topology
open Definitional.Project Descriptive
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Rd_closed_band_d / rd_closed_band_m (z o Q R n S) in M using I :=
  ⟪∃ l ∈ Q, ∃ u ∈ Q, Rd_dy_band_d(z,o,n,l,u) ∧
    ∀ y, y ∈ S ↔ y ∈ R ∧ ¬ Rd_below_d(z,Q,y,l) ∧ u ∉ y⟫

set_predicate Rd_pseudocompact_d / rd_pseudocompact_m (X τ R σ) in M using I :=
  ⟪∀ f, Tp_cont_d(X,R,τ,σ,f) → ∃ l ∈ R, ∃ u ∈ R,
    ∀ x y, Formula.satisfies_orderedPairMem_iff(x,y,f) → l ⊆ y ∧ y ⊆ u⟫

theorem rd_real_exhaust_l (Z : M.Models ZF) {ω z o Q R σ} (hω : M.IsOmega ω)
    (d : Rd_reals_d I ω z o Q R σ) :
    ∃ P B, M.IsSetFunctionFromTo I B ω P ∧ Tp_exhaust_d I R σ B ∧
      ∀ n S, M.PairMember I n S B → ∃ a b, M.mem a R ∧ M.mem b R ∧
        ∀ y, M.mem y S → M.MemberSubset a y ∧ M.MemberSubset y b := by
  let kp := ZF.modelsKP Z
  let w := hω.isOrdinal kp
  let φ : BinarySchema 4 := {code := closedₛ (rd_closed_band_m (𝒞 := 𝒞)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 4 := (⟨fun _ => z,fun _ => z⟩ : Env M 1).push o |>.push Q |>.push R
  have sat n S : φ.denote ρ n S ↔ Rd_closed_band_d I z o Q R n S := readₛ rd_closed_band_sat_l I Z.1 ..
  have closed {l u} (lq : M.mem l Q) (uq : M.mem u Q) :
      ∃ S, Tp_closed_d R σ S ∧ ∀ y, M.mem y S ↔ M.mem y R ∧ ¬ Rd_below_d I z Q y l ∧ ¬ M.mem u y := by
    obtain ⟨_,L,_,lo,_,lower⟩ := rd_real_rays_l I Z hω d lq
    obtain ⟨U,_,uo,_,upper,_⟩ := rd_real_rays_l I Z hω d uq
    obtain ⟨T,t⟩ := KP.exists_pair kp L U
    obtain ⟨V,vu,vo⟩ := d.topology.2.2.2.2 T (fun W h => ((t W).mp h).elim (fun e => e.symm ▸ lo) (fun e => e.symm ▸ uo))
    obtain ⟨S,hs⟩ := KP.difference_exists_d kp V R
    have v y : M.mem y V ↔ M.mem y L ∨ M.mem y U := by
      refine (vu y).trans ⟨?_,?_⟩
      · rintro ⟨W,wt,yw⟩
        rcases (t W).mp wt with rfl | rfl
        · exact Or.inl yw
        · exact Or.inr yw
      · exact fun h => h.elim (fun yl => ⟨L,(t L).mpr (Or.inl rfl),yl⟩) (fun yu => ⟨U,(t U).mpr (Or.inr rfl),yu⟩)
    refine ⟨S,⟨fun y hy => ((hs y).mp hy).1,V,vo,?_⟩,?_⟩
    · intro y
      refine ⟨fun hy => ⟨d.topology.1 V vo y hy,fun ys => ((hs y).mp ys).2 hy⟩,?_⟩
      exact fun ⟨yr,ys⟩ => Classical.byContradiction fun hn => ys ((hs y).mpr ⟨yr,hn⟩)
    · intro y
      rw [hs y,v y,lower y,upper y]
      exact ⟨fun ⟨yr,no⟩ => ⟨yr,fun h => no (Or.inl ⟨yr,h⟩),fun h => no (Or.inr ⟨yr,h⟩)⟩,
        fun ⟨yr,nl,nu⟩ => ⟨yr,fun h => h.elim (fun k => nl k.2) (fun k => nu k.2)⟩⟩
  obtain ⟨P,pow⟩ := ZF.exists_powerSet Z R
  obtain ⟨B,fn,out⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := P) (by
    intro n nw
    obtain ⟨l,u,lq,uq,ends⟩ := rd_dy_band_l I Z hω d.dyadic nw
    obtain ⟨S,_,hs⟩ := closed lq uq
    exact ⟨S,(sat n S).mpr ⟨l,lq,u,uq,ends,hs⟩⟩) (by
    intro n _ S T hs ht
    obtain ⟨l,lq,u,uq,b,s⟩ := (sat n S).mp hs
    obtain ⟨l',lq',u',uq',b',t⟩ := (sat n T).mp ht
    have l := rd_dy_code_unique_l I b.1 b'.1
    have u := rd_dy_code_unique_l I b.2 b'.2
    subst l'
    subst u'
    exact Z.1.eq_of_same_members S T (fun y => (s y).trans (t y).symm)) (by
    intro n S _ ns
    obtain ⟨_,_,_,_,_,s⟩ := (sat n S).mp ns
    exact (pow S).mpr (fun x hx => ((s x).mp hx).1))
  have band {n S} (ns : M.PairMember I n S B) := (sat n S).mp ((out n S).mp ns).2
  refine ⟨P,B,fn,⟨?_,?_,?_⟩,?_⟩
  · intro n S ns
    obtain ⟨l,lq,u,uq,_,s⟩ := band ns
    obtain ⟨T,cl,t⟩ := closed lq uq
    exact Z.1.eq_of_same_members T S (fun y => (t y).trans (s y).symm) ▸ cl
  · intro i j S T is jt ij y ys
    obtain ⟨l,lq,u,uq,li,s⟩ := band is
    obtain ⟨L,lQ,U,uQ,lj,t⟩ := band jt
    have ll := (rd_dy_lt_read_l I lj.1 li.1).mpr (Or.inl (Or.inr ⟨rfl,Or.inr ⟨d.dyadic.distinct.symm,ij⟩⟩))
    have uu := (rd_dy_lt_read_l I li.2 lj.2).mpr (Or.inl (Or.inr ⟨rfl,Or.inl ⟨rfl,ij⟩⟩))
    obtain ⟨yr,yl,yu⟩ := (s y).mp ys
    have cut := (d.cuts y).mp yr
    exact (t y).mpr ⟨yr,fun ⟨p,pq,pl,py⟩ => yl ⟨p,pq,rd_dy_trans_l I w Z.1 d.dyadic pq lQ lq pl ll,py⟩,
      fun hy => yu (cut.2.2.2.1 u uq U hy uu)⟩
  · intro y yr
    obtain ⟨l,u,lq,uq,ly,yu⟩ := rd_cut_interval_l I Z hω d.dyadic ((d.cuts y).mp yr)
    obtain ⟨b,bw,big⟩ := rd_dy_band_large_l I kp hω d.dyadic lq uq
    obtain ⟨n,bn,nw⟩ := hω.1.2 b bw
    obtain ⟨S,_,ns⟩ := fn.2.2 n nw
    obtain ⟨L,lQ,U,uQ,ends,s⟩ := band ns
    obtain ⟨ll,uu⟩ := big n L U nw bn.predecessor_mem ends
    obtain ⟨V,_,vo,_,lower,_⟩ := rd_real_rays_l I Z hω d lQ
    obtain ⟨_,W,_,wo,_,upper⟩ := rd_real_rays_l I Z hω d uQ
    obtain ⟨N,inter,op⟩ := d.topology.2.2.2.1 V W vo wo
    obtain ⟨p,pq,pu,py⟩ := yu
    refine ⟨n,S,N,ns,op,(inter y).mpr ⟨(lower y).mpr ⟨yr,((d.cuts y).mp yr).2.2.2.1 L lQ l ly ll⟩,
      (upper y).mpr ⟨yr,p,pq,rd_dy_trans_l I w Z.1 d.dyadic pq uq uQ pu uu,py⟩⟩,?_⟩
    intro x hx
    obtain ⟨xv,xw⟩ := (inter x).mp hx
    obtain ⟨xr,lx⟩ := (lower x).mp xv
    obtain ⟨_,p,pq,pu,px⟩ := (upper x).mp xw
    have cut := (d.cuts x).mp xr
    exact (s x).mpr ⟨xr,fun ⟨q,qq,ql,qx⟩ => qx (cut.2.2.2.1 q qq L lx ql),
      fun ux => px (cut.2.2.2.1 p pq U ux pu)⟩
  · intro n S ns
    obtain ⟨l,lq,u,uq,_,s⟩ := band ns
    obtain ⟨a,ac,a'⟩ := rd_cut_rational_l I Z hω d.dyadic lq
    obtain ⟨b,bc,b'⟩ := rd_cut_rational_l I Z hω d.dyadic uq
    refine ⟨a,b,(d.cuts a).mpr ac,(d.cuts b).mpr bc,?_⟩
    intro y ys
    obtain ⟨yr,yl,yu⟩ := (s y).mp ys
    have yc := (d.cuts y).mp yr
    exact ⟨(rd_cut_bounds_l I Z w d.dyadic lq yc a').1.mp yl,
      (rd_cut_bounds_l I Z w d.dyadic uq yc b').2.mp yu⟩

end YesMetaZFC.SetTheory.Topology
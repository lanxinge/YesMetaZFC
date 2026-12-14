import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderDescent

/-! # 原片段内的代表不产生下降链

把每个函数送到像上，再在自己的坐标处取值。若所有代表都在原片段中，
这些值组成的集合有一个隶属极小元，而下一项严格低于它。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ δ X Y j A B f g F G α T ξ η x y : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

private set_predicate Dj_pairwise_d / dj_pairwise_m (κ A B R f g) in M :=
  ⟪∀ i ∈ κ, ∀ l ∈ κ, rd_entry0_sat_l(i,l,R) →
      ∃ x ∈ A, ∃ y ∈ B, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(l,y,g) ∧ x ∈ y⟫

private theoremₛ dj_pairwise_delta_l {n} (κ A B R f g : Term n) :
    (dj_pairwise_m κ A B R f g).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.existsMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..)))))))

namespace Dj_frame_d
variable (r : Dj_frame_d k κ X δ Y j)
include r

private theoremₛ lift_fn_l (fn : Fn0_d κ α f) (ff : Rd_entry_d f F j) :
    ∃ A B, Rd_entry_d A B j ∧ Fn0_d κ A f ∧ Fn0_d δ B F := by
  have fx := r.inject.1.input_mem_of_pairMember ff
  obtain_dep ⟨A,ax,ran⟩ := r.closed.exists_l k .range fx fx fx
  obtain_dep ⟨B,_,ab⟩ := r.inject.1.2.2 A ax
  have fa := fn.retarget_l (C := A) (fun i y iy => (ran y).mpr ⟨i,iy⟩)
  let φ := fn0_m (.newest : Term 3) (.bound 1) (.bound 2)
  let ρ (a b c : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => c)),fun _ => a⟩
  have read a b c : Formula.satisfies (ρ a b c) φ ↔ Fn0_d a b c := fn0_sat_l Z.1 ..
  have law := r.delta (p := φ) (fn0_delta_l ..) (by simp -implicitDefEqProofs [φ])
    (ρ κ A f) (ρ δ B F) (Fin.cases r.move (Fin.cases ab (fun _ => ff)))
  exact ⟨A,B,ab,fa,(read δ B F).mp (law.mp ((read κ A f).mpr fa))⟩

theoremₛ lift_lt_l (fn) (gn : Fn0_d κ α g) (ff) (gg : Rd_entry_d g G j)
    (xd : M.mem ξ δ) (yd : M.mem η δ) (fx : Rd_entry_d ξ x F) (gy : Rd_entry_d η y G)
    (lt : Dj_term_lt_d κ j g η f ξ) : M.mem y x := by
  obtain_dep ⟨A,A',aa,fa,fa'⟩ := r.lift_fn_l Z fn ff
  obtain_dep ⟨B,B',bb,gb,gb'⟩ := r.lift_fn_l Z gn gg
  obtain_dep ⟨R,S,rs,yx,less⟩ := lt
  let φ := dj_pairwise_m (.newest : Term 6) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
  let ρ (d a b r p q : M.Domain) : Env M 6 := ⟨fun i => [d,a,b,r,p,q].get i,fun _ => d⟩
  have read d a b r p q : Formula.satisfies (ρ d a b r p q) φ ↔
      Dj_pairwise_d d a b r p q := dj_pairwise_sat_l Z.1 ..
  have law := r.delta (p := φ) (dj_pairwise_delta_l ..) (by simp -implicitDefEqProofs [φ])
    (ρ κ B A R g f) (ρ δ B' A' S G F)
    (Fin.cases r.move (Fin.cases bb (Fin.cases aa (Fin.cases rs (Fin.cases gg
      (Fin.cases ff (fun i => i.elim0)))))))
  have old : Dj_pairwise_d κ B A R g f := by
    intro i ik l lk il
    obtain_dep ⟨v,w,iv,lw,vw⟩ := less i ik l lk il
    exact ⟨v,(gb.bound_l iv).2,w,(fa.bound_l lw).2,iv,lw,vw⟩
  obtain_dep ⟨v,_,w,_,iv,lw,vw⟩ := (read δ B' A' S G F).mp (law.mp ((read κ B A R g f).mpr old))
    η yd ξ xd yx
  exact (fn0_function_l k gb').1.2 η v y iv gy ▸ (fn0_function_l k fa').1.2 ξ w x lw fx ▸ vw

theoremₛ escape_l (hw : M.IsOmega ω) (ty : M.TransitiveSet Y)
    (chain : Dj_long_chain_d k ω κ j δ α F T) :
    ∃ n f, Rd_entry_d n f F ∧ ¬ M.mem f X := by
  apply Classical.byContradiction
  intro none
  obtain_dep ⟨tn,⟨L,fn⟩,rows,less⟩ := chain
  obtainₛ D, read := ⟪x ∈ Y | ∃ n ∈ ω, ∃ f ∈ L, ∃ ξ ∈ δ, ∃ P ∈ Y, rd_entry0_sat_l(n,f,F) ∧
    rd_entry0_sat_l(n,ξ,T) ∧ rd_entry0_sat_l(f,P,j) ∧ rd_entry0_sat_l(ξ,x,P)⟫
  have value n (nw : M.mem n ω) : ∃ x f ξ P, M.mem x D ∧ Rd_entry_d n f F ∧
      Rd_entry_d n ξ T ∧ Rd_entry_d f P j ∧ Rd_entry_d ξ x P := by
    obtain_dep ⟨f,fl,nf⟩ := fn.2.1 n nw
    obtain_dep ⟨ξ,xd,nx⟩ := tn.2.1 n nw
    have inX : M.mem f X := Classical.byContradiction fun miss => none ⟨n,f,nf,miss⟩
    obtain_dep ⟨P,py,fp⟩ := r.inject.1.2.2 f inX
    obtain_dep ⟨_,_,_,_,pf⟩ := r.lift_fn_l Z (rows n f nf).2 fp
    obtain_dep ⟨x,_,vx⟩ := pf.2.1 ξ xd
    exact ⟨x,f,ξ,P,(read x).mpr ⟨(rd_entry_transitive_l ty py vx).2,n,nw,f,fl,ξ,xd,P,py,nf,nx,fp,vx⟩,
      nf,nx,fp,vx⟩
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  obtain_dep ⟨a,_,_,_,ad,_⟩ := value o ow
  obtain_dep ⟨x,xt,least⟩ := KP.mem_minimal_exists_d k (show ∃ t, M.mem t D from ⟨a,ad⟩)
  obtain_dep ⟨_,n,nw,f,_,ξ,xd,P,_,nf,nx,fp,px⟩ := (read x).mp xt
  obtain_dep ⟨m,mn,mw⟩ := hw.1.2 n nw
  obtain_dep ⟨y,g,η,Q,yt,mg,my,gq,vy⟩ := value m mw
  exact least y yt (r.lift_lt_l Z (rows n f nf).2 (rows m g mg).2 fp gq xd (tn.bound_l my).2 px vy
    (less n m f g ξ η mn nf mg nx my))

end Dj_frame_d

end YesMetaZFC.SetTheory.InnerModel

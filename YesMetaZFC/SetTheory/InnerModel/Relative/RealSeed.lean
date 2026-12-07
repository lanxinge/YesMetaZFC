import YesMetaZFC.SetTheory.TransitiveClosure
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph

/-! # 实数基集传递闭包的四步刻画 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def tc_real_reach_d (M : Structure.{u}) : Nat → M.Domain → M.Domain → Prop
  | 0, x, A => x = A
  | n + 1, x, A => x = A ∨ ∃ y, M.mem y A ∧ tc_real_reach_d M n x y

private noncomputable def cr_reach_m (n : Nat) {d} (x A : Term d) : Formula 1 d :=
  match n with
  | 0 => Formula.extensionalEq x A
  | k + 1 => .disj (Formula.extensionalEq x A) (Formula.existsMem A (cr_reach_m k x.weaken .newest))

private theorem cr_reach_free_l (n : Nat) {d} (x A : Term d) (hx : x.freeSupport = []) (hA : A.freeSupport = []) :
    (cr_reach_m n x A).FreeClosed := by
  induction n generalizing d with
  | zero => simp -implicitDefEqProofs [cr_reach_m, hx, hA]
  | succ n ih =>
    have tail := ih x.weaken .newest (by simpa using hx) rfl
    simp -implicitDefEqProofs [cr_reach_m, Formula.existsMem, Definitional.Formula.FreeClosed, hx, hA] at tail ⊢
    exact tail

private theorem cr_reach_sat_l (h : Extensional M) (n : Nat) {d} (σ : Env M d) (x A : Term d) :
    Formula.satisfies σ (cr_reach_m n x A) ↔ tc_real_reach_d M n (x.eval σ) (A.eval σ) := by
  induction n generalizing d with
  | zero => exact Formula.satisfies_extensionalEq_iff_eq h ..
  | succ n ih =>
    simp only [cr_reach_m,tc_real_reach_d,Formula.satisfies_disj_iff,Formula.satisfies_extensionalEq_iff_eq h,
      Formula.satisfies_existsMem_iff,ih,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]

theorem tc_real_reach_mem_l {A T : M.Domain} (tr : M.TransitiveSet T) (hA : M.mem A T)
    (n : Nat) {x : M.Domain} (h : tc_real_reach_d M n x A) : M.mem x T := by
  induction n generalizing A with
  | zero => exact h ▸ hA
  | succ n ih => exact h.elim (fun eq => eq ▸ hA) (fun ⟨y,hy,hr⟩ => ih (tr A hA y hy) hr)

theorem tc_real_reach_l (z : M.Models ZF) {ω A T : M.Domain} (hω : M.IsOmega ω)
    (reals : ∀ r, M.mem r A → Fn0_d ω ω r) (tc : Tc_d (M := M) A T) :
    ∀ x, M.mem x T ↔ tc_real_reach_d M 4 x A := by
  let σ : Env M 1 := ⟨fun _ => A,fun _ => A⟩
  let φ : UnarySchema 1 := {
    code := closedₛ[cr_reach_free_l 4 _ _ rfl rfl] cr_reach_m 4 .newest (.bound 1) }
  obtain ⟨S,hS⟩ := ZF.separation_exists_d z φ σ T
  have read x : M.mem x S ↔ tc_real_reach_d M 4 x A := by
    apply (hS x).trans
    exact (and_congr_right fun _ => cr_reach_sat_l z.1 4 (σ.push x) .newest (.bound 1)).trans
      ⟨And.right, fun h => ⟨tc_real_reach_mem_l tc.1 tc.2.1 4 h,h⟩⟩
  have hs : M.TransitiveSet S := by
    intro x hx y hy
    have rx := (read x).mp hx
    apply (read y).mpr
    simp only [tc_real_reach_d] at rx ⊢
    rcases rx with rfl | ⟨r,hr,rfl | ⟨p,hp,rfl | ⟨q,hq,rfl | ⟨w,hw,e⟩⟩⟩⟩
    · exact Or.inr ⟨y,hy,Or.inl rfl⟩
    · exact Or.inr ⟨x,hr,Or.inr ⟨y,hy,Or.inl rfl⟩⟩
    · exact Or.inr ⟨r,hr,Or.inr ⟨x,hp,Or.inr ⟨y,hy,Or.inl rfl⟩⟩⟩
    · exact Or.inr ⟨r,hr,Or.inr ⟨p,hp,Or.inr ⟨x,hq,Or.inr ⟨y,hy,rfl⟩⟩⟩⟩
    · subst w
      obtain_dep ⟨i,hi,j,hj,ij⟩ := (reals r hr).1 p hp
      have hxω := ((kpair_union_l M ij x).mp ⟨q,hq,hw⟩).elim (fun eq => eq.symm ▸ hi) (fun eq => eq.symm ▸ hj)
      have hyω := hω.transitive (ZF.modelsKP z) x hxω y hy
      obtain_dep ⟨v,_,p',yp',p'r⟩ := (reals r hr).2.1 y hyω
      obtain_dep ⟨q',hq',yq'⟩ := (kpair_union_l M yp' y).mpr (Or.inl rfl)
      exact Or.inr ⟨r,hr,Or.inr ⟨p',p'r,Or.inr ⟨q',hq',Or.inr ⟨y,yq',rfl⟩⟩⟩⟩
  exact fun x => ⟨fun hx => (read x).mp (tc.2.2 S hs ((read A).mpr (Or.inl rfl)) x hx),
    tc_real_reach_mem_l tc.1 tc.2.1 4⟩

end YesMetaZFC.SetTheory.InnerModel.Relative

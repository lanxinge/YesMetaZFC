import YesMetaZFC.SetTheory.Ideal.ShiftClub
import YesMetaZFC.SetTheory.Ideal.ClubGaps
import YesMetaZFC.SetTheory.Ord.ShiftSupport

/-! # 移去与支撑相交的首个空档
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
  {ω κ C D a b f i j : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z

/-- 支撑 p 不碰 [a,b)，因而可以沿相应的移位反拉。 -/
set_predicate Oc_avoid_d / oc_avoid_m (a b p) in M :=
  ⟪∀ x ∈ p, x ∈ a ∨ x ∉ b⟫

variable {v p : M.Domain} (hw : M.IsOmega ω) (ok : M.IsOrdinal κ)
  (fin : Finite_d I ω p)
include Z ok

include hw fin in
theoremₛ oc_after_finite_l (ik : M.mem i κ) (acc : Oc_acc_d C i) (vi : M.mem v i) :
    ∃ a, M.mem a C ∧ M.mem v a ∧ M.mem a i ∧ ∀ x, M.mem x p → M.mem x i → M.mem x a := by
  obtainₛ L, cut := ⟪x ∈ p | x ∈ i⟫ via₀ k
  have oi := ok.mem ik
  by_cases ne : ∃ x, M.mem x L
  · have fl := ZF.finite_subset_l I Z fin (fun x xl => ((cut x).mp xl).1)
    obtain_dep ⟨x, xl, top⟩ := ZF.finite_max_l I Z hw oi fl (fun y yl => ((cut y).mp yl).2) ne
    obtain_dep ⟨a,ai,xa,ac⟩ := acc.2 x ((cut x).mp xl).2
    have past y (yp : M.mem y p) (yi : M.mem y i) := (top y ((cut y).mpr ⟨yp,yi⟩)).elim
      (fun yx => (oi.mem ai).transitive x xa y yx) (fun eq => eq.symm ▸ xa)
    rcases oi.compare_eq_l Z.1 vi ai with eq | va | av
    · obtain_dep ⟨b,bi,ab,bc⟩ := acc.2 a ai
      exact ⟨b,bc,eq.symm ▸ ab,bi,fun y yp yi => (oi.mem bi).transitive a ab y (past y yp yi)⟩
    · exact ⟨a,ac,va,ai,past⟩
    · obtain_dep ⟨b,bi,vb,bc⟩ := acc.2 v vi
      exact ⟨b,bc,vb,bi,fun y yp yi =>
        (oi.mem bi).transitive v vb y ((oi.mem vi).transitive a av y (past y yp yi))⟩
  obtain_dep ⟨a,ai,va,ac⟩ := acc.2 v vi
  exact ⟨a,ac,va,ai,fun y yp yi => (ne ⟨y,(cut y).mpr ⟨yp,yi⟩⟩).elim⟩

variable (c : Oc_shift_d I κ C) (der : Oc_derivative_d κ C D)
include c der hw fin

/-- 选 b 为第一个落入 [i,j) 的支撑坐标在 C 中的下端点。
沿 a 到 b 的移位反拉时，这个坐标一定严格下降。 -/
theoremₛ Oc_shift_d.gap_l (id' : M.mem i D) (ij : M.mem i j) (jd : M.mem j D)
    (vi : M.mem v i) (hit : ¬ Oc_avoid_d i j p) :
    ∃ a b, M.mem a C ∧ M.mem b C ∧ M.mem v a ∧ M.mem a b ∧ M.mem b j ∧ Oc_avoid_d a b p ∧
      ∀ f, Ot_shift_d I κ a b f → ∃ r, M.mem r p ∧ ¬ M.PairMember I r r f := by
  have jk := ((der j).mp jd).1
  have oj := ok.mem jk
  obtain ⟨ik,acc⟩ := (der i).mp id'
  have ic := c.1.1.2 i ik acc
  obtainₛ S, read := ⟪x ∈ j | x ∈ p ∧ x ∉ i⟫ via₀ k
  have ne : ∃ x, M.mem x S := by
    apply Classical.byContradiction
    intro none
    apply hit
    intro x xp
    exact Classical.or_iff_not_imp_left.mpr fun xi xj => none ⟨x,(read x).mpr ⟨xj,xp,xi⟩⟩
  obtain_dep ⟨r,rs,least⟩ := oj.least_eq_l Z.1 (fun x xs => ((read x).mp xs).1) ne
  obtain_dep ⟨rj,rp,nri⟩ := (read r).mp rs
  have rk := ok.transitive j jk r rj
  have ir := (oj.compare_eq_l Z.1 ij rj).imp_right (fun g => g.resolve_right nri)
  obtain_dep ⟨b,bc,br,top⟩ := (oc_gap_l k ok c.1 rk).2.resolve_left (fun h => nri (h i ic))
  have bj := br.elim (fun eq => eq.symm ▸ rj) (oj.transitive r rj b)
  have ib := top i ic ir
  obtain_dep ⟨a,ac,va,ai,past⟩ := oc_after_finite_l I Z hw ok fin ik acc vi
  have ab := ib.elim (fun e => e ▸ ai) (fun h => (oj.mem bj).transitive i h a ai)
  refine ⟨a,b,ac,bc,va,ab,bj,?_,fun f s => ⟨r,rp,?_⟩⟩
  · intro x xp
    by_cases xb : M.mem x b
    · have xj := oj.transitive b bj x xb
      refine .inl (past x xp (Classical.byContradiction fun xi => ?_))
      have xr := br.elim (fun eq => eq ▸ xb) (fun h => (oj.mem rj).transitive b h x xb)
      rcases least x ((read x).mpr ⟨xj,xp,xi⟩) with eq | rx
      · exact KP.mem_irrefl_d k r (eq.symm ▸ xr)
      · exact KP.mem_irrefl_d k r ((oj.mem rj).transitive x xr r rx)
    · exact .inr xb
  · intro rr
    obtain_dep ⟨z,zi,az,zc⟩ := acc.2 a ai
    have zr := ir.elim (fun e => e ▸ zi) (fun h => (oj.mem rj).transitive i h z zi)
    obtain_dep ⟨y,_,zy⟩ := (s.map_l I).2.2 z (ok.transitive i ik z zi)
    have yc := (c.2 a ac b bc f s z y zy).mp zc
    have by' := (s.order_l I (s.move_l I) zy).mp az
    rcases top y yc (.inr ((s.order_l I zy rr).mp zr)) with eq | yb
    · exact KP.mem_irrefl_d k b (eq ▸ by')
    · exact KP.mem_irrefl_d k b ((oj.mem bj).transitive y yb b by')

end YesMetaZFC.SetTheory.Ideal

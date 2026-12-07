import YesMetaZFC.SetTheory.Pmax.Closure.WeakClub
import YesMetaZFC.SetTheory.Filter.SourceUltrafilter
import YesMetaZFC.SetTheory.Pmax.Hull.TransitiveKP
import YesMetaZFC.Model.Forcing.Ground.Collapse

/-! # 源内 club 在共同超滤子中的成员性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal FilterZF Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

private set_predicate Cl_club_gap_d / cl_club_gap_m (C i t) in M :=
  ⟪t ∈ i ∧ ∀ j ∈ i, j ∈ C → t ∉ j⟫

private theorem cl_club_gap_delta_l {n} (C i t : Term n) : (cl_club_gap_m C i t).IsDelta0 :=
  .conj (.mem ..) (.forallMem _ (.imp (.mem ..) (.neg (.mem ..))))

/-- 在同一个 KP 模型中对 club 补集上的非零点取首个回归间隙。
    每个纤维被 club 的下一点界住，所以正规有界理想包含整份补集。 -/
theorem cl_club_complement_ideal_l (K : M.Models KP) {κ J C A : M.Domain}
    (lim : M.IsLimitOrdinal κ) (base : Id_base_d κ J) (small : Id_bounded_d κ J)
    (normal : Id_normal_d κ J) (club : Oc_club_d κ C)
    (comp : ∀ i, M.mem i A ↔ M.mem i κ ∧ ¬ M.mem i C) :
    M.mem A J := by
  classical
  let φ : Delta0UnarySchema 0 := {code := closedₛ Formula.existsMem .newest .truth,delta0 := deltaₛ .existsMem _ .truth}
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => κ⟩
  obtain_dep ⟨B,cut⟩ := KP.separation_exists_d K φ ρ A
  have read i : M.mem i B ↔ M.mem i A ∧ ∃ j, M.mem j i := by
    refine (cut i).trans (and_congr_right fun _ => ?_)
    simp [φ,Formula.satisfies_existsMem_iff,Formula.satisfies_truth_iff]
  have bsub : M.MemberSubset B κ := fun i iB => ((comp i).mp ((read i).mp iB).1).1
  have bJ : M.mem B J := by
    apply Classical.byContradiction
    intro nJ
    let ψ : Delta0BinarySchema 1 := {
      code := closedₛ cl_club_gap_m (.bound 2) (.bound 1) .newest
      delta0 := deltaₛ cl_club_gap_delta_l .. }
    let η : Env M 1 := ⟨fun _ => C,fun _ => C⟩
    have sat i t : ψ.toBinarySchema.denote η i t ↔ Cl_club_gap_d C i t := readₛ cl_club_gap_sat_l ..
    obtain_dep ⟨f,fn,value⟩ := cl_least_ordinal_l K ψ η (X := B) lim.1 (fun i iB => by
      have ik := bsub i iB
      have no : ¬ Oc_acc_d C i := fun acc => ((comp i).mp ((read i).mp iB).1).2 (club.1.2 i ik acc)
      have gap : ∃ t, Cl_club_gap_d C i t := by
        apply Classical.byContradiction
        intro bad
        have cofinal t (ti : M.mem t i) : ∃ j, M.mem j i ∧ M.mem t j ∧ M.mem j C := by
          apply Classical.byContradiction
          intro miss
          apply bad
          exact ⟨t,ti,fun j ji jC tj => miss ⟨j,ji,tj,jC⟩⟩
        obtain_dep ⟨t,ti⟩ := ((read i).mp iB).2
        obtain_dep ⟨j,ji,_,jC⟩ := cofinal t ti
        exact no ⟨⟨j,ji,jC⟩,cofinal⟩
      obtain_dep ⟨t,h⟩ := gap
      exact ⟨t,lim.1.transitive i ik t h.1,(sat i t).mpr h⟩)
    obtain_dep ⟨t,T,tk,pos,fiber⟩ := normal B f ⟨bsub,nJ⟩ fn (fun i t _ it => ((sat i t).mp (value i t it)).1)
    obtain_dep ⟨j,jC,tj⟩ := club.2 t tk
    have jk := club.1.1 j jC
    have bound : M.MemberSubset T j := by
      intro i iT
      obtain_dep ⟨iB,it⟩ := (fiber i).mp iT
      have ik := bsub i iB
      have nc := ((comp i).mp ((read i).mp iB).1).2
      rcases lim.1.wellOrder.linear.compare i ik j jk with eq | ij | ji
      · exact (nc ((K.1.eq_of_same_members i j eq).symm ▸ jC)).elim
      · exact ij
      · exact (((sat i t).mp (value i t it)).2 j ji jC tj).elim
    exact pos.2 (base.2.2.1 j T (small j jk) bound)
  obtain_dep ⟨z,hz⟩ := KP.exists_empty K
  have zk := lim.1.empty_mem_of_nonempty K lim.2.1 hz
  obtain_dep ⟨j,jκ,zj⟩ := lim.2.2 z zk
  obtain_dep ⟨D,dJ,d⟩ := base.2.2.2 B j bJ (small j jκ)
  refine base.2.2.1 D A dJ (fun i iA => (d i).mpr ?_)
  by_cases ne : ∃ t, M.mem t i
  · exact .inl ((read i).mpr ⟨iA,ne⟩)
  · have eq := K.1.eq_of_same_members i z (fun x => iff_of_false (fun hx => ne ⟨x,hx⟩) (hz x))
    exact .inr (eq.symm ▸ zj)

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 共同超滤子避开原工作行的理想时，包含该行中的每一份实际 club。 -/
theorem cl_ultra_row_club_l {c W R X U : M.Domain} (src : Smem_d I c W R) (tr : M.TransitiveSet W)
    (K : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    {κ J : (smdl_structure_l I (R := R) src.1.2.1).Domain}
    (lim : (smdl_structure_l I (R := R) src.1.2.1).IsLimitOrdinal κ)
    (base : Id_base_d κ J) (small : Id_bounded_d κ J) (normal : Id_normal_d κ J)
    (sub : M.MemberSubset W X) (ultra : Sf_ultra_d X κ.val U)
    (avoid : ∀ A, M.mem A J.val → ¬ M.mem A U) {C : M.Domain}
    (cW : M.mem C W) (club : Oc_club_d κ.val C) : M.mem C U := by
  let N := smdl_structure_l I (R := R) src.1.2.1
  let L : N.Domain := ⟨C,cW⟩
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I src tr
  have mem (a b : N.Domain) := smem_member_l I src.1 src.2 a b
  have cn := (oc_club_transfer_l e ei full κ L).mp club
  obtain_dep ⟨A,ac⟩ := KP.difference_exists_d K L κ
  have aJ := (mem A J).mp (cl_club_complement_ideal_l K lim base small normal cn ac)
  have acomp i : M.mem i A.val ↔ M.mem i κ.val ∧ ¬ M.mem i C := by
    constructor
    · intro hi
      let i₀ : N.Domain := ⟨i,tr A.val A.property i hi⟩
      obtain_dep ⟨ik,nc⟩ := (ac i₀).mp ((mem i₀ A).mpr hi)
      exact ⟨(mem i₀ κ).mp ik,fun h => nc ((mem i₀ L).mpr h)⟩
    · rintro ⟨ik,nc⟩
      let i₀ : N.Domain := ⟨i,tr κ.val κ.property i ik⟩
      exact (mem i₀ A).mp ((ac i₀).mpr ⟨(mem i₀ κ).mpr ik,fun h => nc ((mem i₀ L).mp h)⟩)
  exact (ultra.decides C A.val (sub C cW) club.1.1 (sub A.val A.property) acomp).resolve_right (avoid A.val aJ)

end YesMetaZFC.SetTheory.Pmax

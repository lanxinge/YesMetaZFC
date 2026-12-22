import YesMetaZFC.SetTheory.Ideal.Nonstationary

/-! # 在一条 club 上比较两个谓词的滤子真值 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (Z : M.Models ZF)
  {ω θ A E x y : M.Domain}
include Z

theoremₛ Oc_club_filter_d.agree_l (hw : M.IsOmega ω) (wt : M.mem ω θ)
    (reg : M.IsRegularCardinal I θ) (filter : Oc_club_filter_d θ A) (club : Oc_club_d θ E)
    (sub : M.MemberSubset x θ ↔ M.MemberSubset y θ)
    (same : ∀ i, M.mem i E → (M.mem i x ↔ M.mem i y)) :
    M.mem x A ↔ M.mem y A := by
  have push {U V} (hu : M.mem U A) (hv : M.MemberSubset U θ → M.MemberSubset V θ)
      (move : ∀ i, M.mem i E → M.mem i U → M.mem i V) : M.mem V A := by
    obtain_dep ⟨ut,D,cd,du⟩ := (filter U).mp hu
    obtain_dep ⟨C,cc,both⟩ := oc_inter_club_l I Z hw wt reg club cd
    exact (filter V).mpr ⟨hv ut,C,cc,fun i ic =>
      move i ((both i).mp ic).1 (du i ((both i).mp ic).2)⟩
  exact ⟨fun h => push h sub.mp (fun i hi => (same i hi).mp),
    fun h => push h sub.mpr (fun i hi => (same i hi).mpr)⟩

theoremₛ Oc_club_filter_d.meet_l (hw : M.IsOmega ω) (wt : M.mem ω θ)
    (reg : M.IsRegularCardinal I θ) (filter : Oc_club_filter_d θ A) :
    ∀ x y, M.mem x A → M.mem y A → ∃ i, M.mem i x ∧ M.mem i y := by
  intro x y xa ya
  obtain_dep ⟨_,B,cb,bx⟩ := (filter x).mp xa
  obtain_dep ⟨_,D,cd,dy⟩ := (filter y).mp ya
  obtain_dep ⟨C,cc,both⟩ := oc_inter_club_l I Z hw wt reg cb cd
  obtain_dep ⟨i,ic,_⟩ := cc.2 ω wt
  exact ⟨i,bx i ((both i).mp ic).1,dy i ((both i).mp ic).2⟩

end YesMetaZFC.SetTheory.Ideal

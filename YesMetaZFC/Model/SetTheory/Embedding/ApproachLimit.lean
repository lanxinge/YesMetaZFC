import YesMetaZFC.Model.SetTheory.Embedding.ApproachChain

/-! # 内部可逼近链的连续阶段

在非零极限下标 i，前缀并包含此前每一轮的整张图，每个较早阶段
及其传递坍塌的所有序数。若 i 的共尾度不可数，还得到内部覆盖。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} {ω μ θ X A B T D K R i P H L F : M.Domain}
variable {N U W E S G C' χ κ ν π σ η j α β γ a b c d e f g p q r s x y z : M.Domain}
variable {A' B' C₀ D' H' N' R' P' S' T' U' V V' W' X' Y Y' Z' : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (h : Lr_approach_d k ω μ W A T K R) (im : M.mem i μ) (part : Lr_prefix_d R i H)
include h im part

theoremₛ Lr_approach_d.small_l :
    M.MemberSubset H W ∧ Fc_below_d I ω μ H := by
  obtain_dep ⟨Y,iy⟩ := (h.seq.2.2 i).mp im
  obtain_dep ⟨_,P,_,_,q,_,_,py,_⟩ := h.stage_l Z iy
  obtain rfl := part.unique_l Z q
  obtain_dep ⟨_,_,yw,small,_⟩ := h.step iy
  exact ⟨fun x h => yw x (py x h),small.subset_l I Z py⟩

variable (li : M.IsLimitOrdinal i)
include li

theoremₛ Lr_approach_d.prior_l (ji : M.mem j i) (jy : Rd_entry_d j Y R) :
    M.mem Y H ∧ M.MemberSubset Y H := by
  obtain_dep ⟨r,ri,jr⟩ := li.2.2 j ji
  obtain_dep ⟨B,rb⟩ := (h.seq.2.2 r).mp (h.seq.1.transitive i im _ ri)
  exact ⟨(part Y).mpr ⟨r,ri,B,rb,(h.nested_l Z jr jy rb).1⟩,
    fun x hx => (part x).mpr ⟨j,ji,Y,jy,hx⟩⟩

omit li in
theoremₛ Lr_approach_d.earlier_l (ji : M.mem j i) (earlier : Lr_prefix_d R j P) :
    M.mem P H ∧ M.MemberSubset P H ∧
    (∃ S, M.mem S H ∧ M.IsRestrictionOf I S R j) ∧
    ∃ a, M.mem a H ∧ M.MemberSubset a H ∧ Lr_above_d k μ j P a := by
  obtain_dep ⟨Y,jy⟩ := (h.seq.2.2 j).mp (h.seq.1.transitive i im _ ji)
  obtain_dep ⟨S,U,a,res,pre,sy,uy,sub,ay,low,above⟩ := h.stage_l Z jy
  obtain rfl := earlier.unique_l Z pre
  have yh : M.MemberSubset Y H := fun _ m => (part _).mpr ⟨j,ji,Y,jy,m⟩
  exact ⟨yh _ uy,fun _ m => yh _ (sub _ m),⟨S,yh _ sy,res⟩,a,yh _ ay,fun _ m => yh _ (low _ m),above⟩

omit li in
theoremₛ Lr_approach_d.indices_l : M.MemberSubset i H := by
  intro j ji
  obtain_dep ⟨P,earlier⟩ := h.prefix_l Z (h.seq.1.transitive i im _ ji)
  obtain_dep ⟨_,_,_,a,_,low,above⟩ := h.earlier_l Z im part ji earlier
  exact low j above.2.1

theoremₛ Lr_approach_d.trace_transitive_l (xw : M.mem x H) (xm : M.mem x μ) :
    M.MemberSubset x H := by
  obtain_dep ⟨r,ri,Y,ry,xy⟩ := (part x).mp xw
  obtain_dep ⟨j,ji,rj⟩ := li.2.2 r ri
  obtain_dep ⟨P,earlier⟩ := h.prefix_l Z (h.seq.1.transitive i im _ ji)
  obtain_dep ⟨_,_,_,a,_,low,above⟩ := h.earlier_l Z im part ji earlier
  have xa := above.2.2.2.1 x ((earlier x).mpr ⟨r,rj,Y,ry,xy⟩) xm
  exact fun _ t => low _ ((h.seq.1.mem above.1).transitive _ xa _ t)

theoremₛ Lr_approach_d.closed_l (hw : M.IsOmega ω) :
    M.MemberSubset A H ∧ Fc_closed_d I ω T K H := by
  obtain_dep ⟨j,ji⟩ := li.2.1
  obtain_dep ⟨Y,jy⟩ := (h.seq.2.2 j).mp (h.seq.1.transitive i im j ji)
  obtain_dep ⟨_,_,_,_,ay,_⟩ := h.step jy
  obtainₛ S,res := ⟪R ↾ i⟫ using I
  have seq := h.seq.restriction im res
  obtainₛ L,ran := ⟪ranₛ(S)⟫ via seq.2
  have un : M.IsUnionOf H L := by
    intro x
    refine (part.seen_l k res x).trans ⟨?_,?_⟩
    · rintro ⟨r,B,rb,xb⟩
      exact ⟨B,(ran B).mpr ⟨r,rb⟩,xb⟩
    · rintro ⟨B,bl,xb⟩
      obtain_dep ⟨r,rb⟩ := (ran B).mp bl
      exact ⟨r,B,rb,xb⟩
  refine ⟨fun x l => (part x).mpr ⟨j,ji,Y,jy,ay _ l⟩,ZF.fc_chain_closed_l I Z hw li.1 li.2.1 seq ran un ?_ ?_⟩
  · exact fun r s B D rs rb sd => (h.nested_l Z rs ((res.2 r B).mp rb).2 ((res.2 s D).mp sd).2).2
  · intro r B rb
    obtain_dep ⟨_,_,_,_,_,cl,_⟩ := h.step ((res.2 r B).mp rb).2
    exact cl


omit h im part li in
theoremₛ Lr_approach_d.internal_l (hw : M.IsOmega ω) (h : Lr_approach_d k ω μ W A T K R)
    (im : M.mem i μ) (part : Lr_prefix_d R i H) (li : M.IsLimitOrdinal i)
    (unc : ¬ M.IsCofinality I ω i) : Fc_internal_d I ω H := by
  obtainₛ S,res := ⟪R ↾ i⟫ using I
  refine fc_internal_limit_l I Z hw li unc (h.seq.restriction im res) (part.seen_l k res) ?_ ?_
  · exact fun r s B D rs rb sd => (h.nested_l Z rs ((res.2 r B).mp rb).2 ((res.2 s D).mp sd).2).2
  · intro j Y jy
    obtain ⟨ji,jr⟩ := (res.2 j Y).mp jy
    exact (h.prior_l Z im part li ji jr).1

end YesMetaZFC.SetTheory

import YesMetaZFC.Model.SetTheory.Embedding.ApproachLimit
import YesMetaZFC.SetTheory.Ideal.ClubIntersection
import YesMetaZFC.SetTheory.Card.OrdinalCardinality

/-! # 连续壳链的正确下标

在每个前缀选择一个序数界，取所得函数的极限闭点。在这些下标 i 上，
壳与 μ 的交恰好为 i，而且整壳与 i 等势。所有较早壳的坍塌高度都严格低于 i。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} {ω μ θ X A B T D K R i P H L F : M.Domain}
variable {N U W E S G C' χ κ ν π σ η j α β γ a b c d e f g p q r s x y z : M.Domain}
variable {A' B' C₀ D' H' N' R' P' S' T' U' V V' W' X' Y Y' Z' : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

open Ideal
variable (hw : M.IsOmega ω) (h : Lr_approach_d k ω μ W A T K R)
    (im : M.mem i μ) (li : M.IsLimitOrdinal i) (part : Lr_prefix_d R i H)
    (tight : ∀ x, M.mem x H → M.mem x μ → M.mem x i)
include hw h im li part tight

theoremₛ Lr_approach_d.size_l : M.Equinumerous I H i := by
  obtainₛ S,res := ⟪R ↾ i⟫ using I
  have seq := h.seq.restriction im res
  obtainₛ L,ran := ⟪ranₛ(S)⟫ via seq.2
  have un : M.IsUnionOf H L := by
    intro x
    refine (part.seen_l k res x).trans ⟨?_,?_⟩
    · rintro ⟨j,B,jb,xb⟩
      exact ⟨B,(ran B).mpr ⟨j,jb⟩,xb⟩
    · rintro ⟨B,bl,xb⟩
      obtain_dep ⟨j,jb⟩ := (ran B).mp bl
      exact ⟨j,B,jb,xb⟩
  have fn : M.IsSetFunctionFromTo I S i L := ⟨seq.2.1,seq.2.2,fun j ji =>
    ((seq.2.2 j).mp ji).imp fun B jb => ⟨(ran B).mpr ⟨j,jb⟩,jb⟩⟩
  obtain_dep ⟨ν,⟨cv,eq⟩,_⟩ := ZF.ordinalCardinal_existsUnique Z I li.1
  obtain_dep ⟨_,inv⟩ := eq.symm Z I
  obtainₛ w,wi := ⟪ω ↪ i⟫ using I via (hw.subset_limitOrdinal k li)
  have inf : M.IsInfiniteCardinal I ω ν := ⟨cv,ZF.exists_compositionInjection Z I wi inv.1⟩
  have sm := ZF.range_size_l I Z cv.1 ⟨_,inv.1⟩ fn ran
  have size := ZFC.infinite_union_l I C hw inf sm un (by
    intro B bl
    obtain_dep ⟨j,jb⟩ := (ran B).mp bl
    obtain ⟨ji,jr⟩ := (res.2 j B).mp jb
    obtain_dep ⟨t,ti,jt⟩ := li.2.2 j ji
    obtain_dep ⟨P,earlier⟩ := h.prefix_l Z (h.seq.1.transitive i im _ ti)
    obtain_dep ⟨_,_,_,a,ah,_,am,_,⟨u,pu⟩,_⟩ := h.earlier_l Z im part ti earlier
    obtainₛ b,bp := ⟪B ↪ P⟫ using I via (fun x h => (earlier x).mpr ⟨j,jt,B,jr,h⟩)
    obtainₛ g,ai := ⟪a ↪ i⟫ using I via (li.1.transitive a (tight _ ah am))
    obtain_dep ⟨_,ba⟩ := ZF.exists_compositionInjection Z I bp pu
    obtain_dep ⟨_,bi⟩ := ZF.exists_compositionInjection Z I ba ai
    exact ZF.exists_compositionInjection Z I bi inv.1)
  obtain_dep ⟨_,hi⟩ := size
  obtain_dep ⟨_,vi⟩ := eq
  exact ZF.equinumerous_of_cardinalLessOrEqual Z I (ZF.exists_compositionInjection Z I hi vi.1)
    (ZF.exists_inclusionInjection Z I (h.indices_l Z im part))

omit im li part tight in
theoremₛ Lr_approach_d.club_l (wm : M.mem ω μ) (reg : M.IsRegularCardinal I μ) :
    ∃ L, Oc_club_d μ L ∧ ∀ i, M.mem i L → M.IsLimitOrdinal i ∧ ∀ H, Lr_prefix_d R i H →
      (∀ x, M.mem x i ↔ M.mem x H ∧ M.mem x μ) ∧ M.Equinumerous I H i ∧
      ∀ j, M.mem j i → ∀ P, Lr_prefix_d R j P →
        ∃ a, M.mem a i ∧ Lr_above_d k μ j P a := by
  let φ : BinarySchema 2 := {code := closedₛ .existsE (.conj
    (lr_prefix_m (.bound 3) (.bound 2) .newest) (lr_above_m (.bound 4) (.bound 2) .newest (.bound 1)))}
  let ρ : Env M 2 := ⟨Fin.cases R (fun _ => μ),fun _ => W⟩
  have sat i a : φ.denote ρ i a ↔ ∃ P, Lr_prefix_d R i P ∧ Lr_above_d k μ i P a := by
    simp only [φ,schema_read,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      lr_prefix_sat_l Z.1,lr_above_sat_l k]
    rfl
  obtain_dep ⟨F,fn,read⟩ := ZFC.uniformize_formula_l I C φ ρ (X := μ) (Y := μ) (by
    intro i im
    obtain_dep ⟨Y,iy⟩ := (h.seq.2.2 i).mp im
    obtain_dep ⟨_,P,a,_,part,_,_,_,_,_,above⟩ := h.stage_l Z iy
    exact ⟨a,above.1,(sat i a).mpr ⟨P,part,above⟩⟩)
  obtain_dep ⟨L,club,cut⟩ := oc_fn_club_l I Z hw wm reg (fn0_of_function_l k fn)
  refine ⟨L,club,fun i il => ?_⟩
  obtain ⟨im,li,cl⟩ := (cut i).mp il
  have low j (ji : M.mem j i) P (pre : Lr_prefix_d R j P) : ∃ a, M.mem a i ∧ Lr_above_d k μ j P a := by
    obtain_dep ⟨a,_,ja⟩ := fn.2.2 j (h.seq.1.transitive _ im _ ji)
    obtain_dep ⟨Q,other,above⟩ := (sat j a).mp (read _ _ ja)
    exact ⟨a,cl _ _ ji ja,other.unique_l Z pre ▸ above⟩
  refine ⟨li,fun H part => ?_⟩
  have tight x (xh : M.mem x H) (xm : M.mem x μ) : M.mem x i := by
    obtain_dep ⟨j,ji,Y,jy,xy⟩ := (part x).mp xh
    obtain_dep ⟨t,ti,jt⟩ := li.2.2 j ji
    obtain_dep ⟨P,pre⟩ := h.prefix_l Z (h.seq.1.transitive _ im _ ti)
    obtain_dep ⟨a,ai,above⟩ := low t ti P pre
    exact li.1.transitive a ai x (above.2.2.2.1 x ((pre x).mpr ⟨j,jt,Y,jy,xy⟩) xm)
  exact ⟨fun x => ⟨fun xi => ⟨h.indices_l Z im part x xi,h.seq.1.transitive i im x xi⟩,
    fun ⟨xh,xm⟩ => tight x xh xm⟩,h.size_l C hw im li part tight,low⟩

end YesMetaZFC.SetTheory

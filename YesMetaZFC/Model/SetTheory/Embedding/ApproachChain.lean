import YesMetaZFC.Model.SetTheory.Embedding.ApproachStep

/-! # 内部可逼近的闭包链

R 记录后继轮。第 i 个连续阶段取此前各轮的并，使用同一个 R 的限制，
因而任意较早阶段的计算和它在以后阶段中的表示相同。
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

structure Lr_approach_d (l : M.Models KP) (ω μ W A T K R : M.Domain) : Prop where
  seq : M.IsSequenceOfLength (kp_pair_l l) R μ
  step : ∀ ⦃i Y⦄, Rd_entry_d i Y R → ∃ S, M.IsRestrictionOf (kp_pair_l l) S R i ∧
    Lr_approach_step_d l ω μ W A T K S Y

variable (hw : M.IsOmega ω) (wm : M.mem ω μ) (reg : M.IsRegularCardinal I μ)
    (mc : M.MemberSubset μ χ) (high : M.IsRegularCardinal I χ) (hh : H_d I χ W)
    (aw : M.MemberSubset A W) (small : Fc_below_d I ω μ A)
    (fn : M.IsSetFunctionFromTo I K D W) (tm : M.CardinalLessOrEqual I T ω)
include hw wm reg mc high hh aw small fn tm

theoremₛ lr_approach_l : ∃ R, Lr_approach_d k ω μ W A T K R := by
  let φ : BinarySchema 6 := {code := closedₛ (lr_approach_step_m
    (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest) }
  let ρ : Env M 6 := ⟨fun l => [ω,μ,W,A,T,K].get l,fun _ => W⟩
  have sat s y : φ.denote ρ s y ↔ Lr_approach_step_d k ω μ W A T K s y :=
    readₛ lr_approach_step_sat_l k ..
  have read {i R} (seq : M.IsRecursiveSequence I (φ.denote ρ) R i) {j Y} (jy : Rd_entry_d j Y R) :
      ∃ S, M.IsRestrictionOf I S R j ∧ Lr_approach_step_d k ω μ W A T K S Y := by
    obtain_dep ⟨S,res,sy⟩ := seq.2 j ((seq.1.2.2 j).mpr ⟨Y,jy⟩) Y jy
    exact ⟨S,res,(sat S Y).mp sy⟩
  obtain_dep ⟨R,rs⟩ := ZFC.transfinite_dependent_choice_l I C hw reg.isCardinal.1 φ ρ (by
    intro i R im seq
    exact (lr_approach_step_l C hw wm reg mc high hh aw small fn tm im seq.1
      (fun _ _ jy => (read seq jy).elim fun _ h => ⟨h.2.1,h.2.2.1⟩)).imp fun Y h => (sat R Y).mpr h)
  exact ⟨R,rs.1,fun _ _ e => read rs e⟩

end YesMetaZFC.SetTheory

namespace YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} {ω μ θ X A B T D K R i P H L F : M.Domain}
variable {N U W E S G C' χ κ ν π σ η j α β γ a b c d e f g p q r s x y z : M.Domain}
variable {A' B' C₀ D' H' N' R' P' S' T' U' V V' W' X' Y Y' Z' : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

include Z in
theoremₛ Lr_prefix_d.unique_l (a : Lr_prefix_d R i H) (b : Lr_prefix_d R i P) : H = P :=
  Z.1.eq_of_same_members H P fun x => (a x).trans (b x).symm

theoremₛ Lr_prefix_d.mono_l (a : Lr_prefix_d R i H) (b : Lr_prefix_d R j P)
    (sub : M.MemberSubset i j) : M.MemberSubset H P := by
  intro x xh
  obtain_dep ⟨r,ri,U,ru,xu⟩ := (a x).mp xh
  exact (b x).mpr ⟨r,sub _ ri,U,ru,xu⟩

theoremₛ Lr_prefix_d.seen_l (l : M.Models KP) (a : Lr_prefix_d R i P)
    (res : M.IsRestrictionOf (kp_pair_l l) S R i) : ∀ x, M.mem x P ↔ Fc_seen_d (kp_pair_l l) S x := by
  intro x
  refine (a x).trans ⟨?_,?_⟩
  · rintro ⟨j,ji,Y,jy,xy⟩
    exact ⟨j,Y,(res.2 j Y).mpr ⟨ji,jy⟩,xy⟩
  · rintro ⟨j,Y,jy,xy⟩
    have ⟨ji,jr⟩ := (res.2 j Y).mp jy
    exact ⟨j,ji,Y,jr,xy⟩

variable (h : Lr_approach_d k ω μ W A T K R)
include h

theoremₛ Lr_approach_d.stage_l (iy : Rd_entry_d i Y R) :
    ∃ S P a, M.IsRestrictionOf I S R i ∧ Lr_prefix_d R i P ∧
      M.mem S Y ∧ M.mem P Y ∧ M.MemberSubset P Y ∧
      M.mem a Y ∧ M.MemberSubset a Y ∧ Lr_above_d k μ i P a := by
  obtain_dep ⟨S,res,_,_,_,_,sy,_,P,py,seen,sub,j,seq,a,ay,low,above⟩ := h.step iy
  have im := (h.seq.2.2 i).mpr ⟨Y,iy⟩
  obtain rfl := Structure.IsSequenceOfLength.length_eq Z.1 (h.seq.restriction im res) seq
  refine ⟨S,P,a,res,fun x => (seen x).trans ⟨?_,?_⟩,sy,py,sub,ay,low,above⟩
  · rintro ⟨j,U,ju,xu⟩
    chaseₛ
  · rintro ⟨j,ji,U,ju,xu⟩
    exact ⟨j,U,(res.2 _ _).mpr ⟨ji,ju⟩,xu⟩

theoremₛ Lr_approach_d.nested_l (ij : M.mem i j) (ix : Rd_entry_d i X R) (jy : Rd_entry_d j Y R) :
    M.mem X Y ∧ M.MemberSubset X Y := by
  obtain_dep ⟨S,res,_,_,_,_,_,old,P,_,seen,sub,_⟩ := h.step jy
  have edge := (res.2 i X).mpr ⟨ij,ix⟩
  exact ⟨old i X edge,fun x hx => sub x ((seen x).mpr ⟨i,X,edge,hx⟩)⟩

theoremₛ Lr_approach_d.prefix_l (im : M.mem i μ) : ∃ P, Lr_prefix_d R i P := by
  obtain_dep ⟨Y,iy⟩ := (h.seq.2.2 i).mp im
  obtain_dep ⟨_,P,_,_,part,_⟩ := h.stage_l Z iy
  exact ⟨P,part⟩

end YesMetaZFC.SetTheory

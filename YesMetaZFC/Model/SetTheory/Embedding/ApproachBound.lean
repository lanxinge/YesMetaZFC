import YesMetaZFC.Model.SetTheory.LevyReflection.Intersection
import YesMetaZFC.SetTheory.FinitaryCover

/-! # 下一层要逐点容纳的序数

对一个大小小于 μ 的前缀并 P，在 μ 内同时界住它的序数迹、
它的大小和传递坍塌的所有序数。只对确实有传递坍塌的 P 要求最后一项。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} {ω μ θ X A B T D K R i P H L F : M.Domain}
variable {N U W E S G C' χ κ ν π σ η j α β γ a b c d e f g h p q r s x y z : M.Domain}
variable {A' B' C₀ D' H' N' R' P' S' T' U' V V' W' X' Y Y' Z' : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (l : M.Models KP) in
set_predicate Lr_above_d / lr_above_m (μ i P a) in M using l,l.1,(kp_pair_l l) :=
  ⟪a ∈ μ ∧ i ∈ a ∧ Formula.satisfies_cardinalLessOrEqual_iff(P,a) ∧
    (∀ x ∈ P, x ∈ μ → x ∈ a) ∧
    ∀ N j, Lr_inverse_d(P,N,j) → ∀ x ∈ N, KP.ord0_sat_l(x) → x ∈ a⟫

include Z

private theoremₛ lr_ordinals_l (cm : M.IsCardinal I μ) (size : Fc_below_d I ω μ P) :
    ∃ Q, M.MemberSubset Q μ ∧ Fc_below_d I ω μ Q ∧
      ∀ N j, Lr_inverse_d k P N j → ∀ x, M.mem x N → M.IsOrdinal x → M.mem x Q := by
  by_cases has : ∃ N j, Lr_inverse_d k P N j
  · obtain_dep ⟨N,j,inv⟩ := has
    obtainₛ Q,read := ⟪x ∈ N | KP.ord0_sat_l(x)⟫
    obtain_dep ⟨ν,vm,inf,u,inj⟩ := size
    have small := ZF.exists_compositionInjection Z I inv.2.1 inj
    have below : Fc_below_d I ω μ N := ⟨ν,vm,inf,small⟩
    refine ⟨Q,?_,below.subset_l I Z (fun x h => ((read x).mp h).1),?_⟩
    · intro x xq
      obtain ⟨xn,ox⟩ := (read x).mp xq
      have no (sub : M.MemberSubset μ x) : False := by
        obtainₛ t,it := ⟪μ ↪ N⟫ using I via (fun z h => inv.1 x xn z (sub z h))
        obtain_dep ⟨_,fn⟩ := small
        exact ZF.cardinal_not_le_member_l I Z cm vm (ZF.exists_compositionInjection Z I it fn)
      rcases KP.ordinal_trichotomy_l k ox cm.1 with rfl | lt | gt
      · exact (no fun _ h => h).elim
      · exact lt
      · exact (no (ox.transitive μ gt)).elim
    · intro V g other x xv ox
      obtain ⟨rfl,rfl⟩ := inv.unique_l Z other
      exact (read x).mpr ⟨xv,ox⟩
  · obtainₛ Q,empty := ⟪∅[M]⟫
    exact ⟨Q,fun x h => (empty x h).elim,size.subset_l I Z (fun x h => (empty x h).elim),
      fun N j h => (has ⟨N,j,h⟩).elim⟩

theoremₛ lr_above_l (hw : M.IsOmega ω) (wm : M.mem ω μ) (reg : M.IsRegularCardinal I μ)
    (im : M.mem i μ) (size : Fc_below_d I ω μ P) :
    ∃ a, Lr_above_d k μ i P a := by
  have om := reg.isCardinal.1
  obtain_dep ⟨Q,qm,qs,high⟩ := lr_ordinals_l Z reg.isCardinal size
  obtainₛ D,read := ⟪x ∈ P | x ∈ μ⟫
  obtainₛ E,add := ⟪D ∪ Q⟫
  have ⟨ν,vm,_,f,fp⟩ := size
  obtainₛ B,put := ⟪E ∪ {ν}⟫
  obtainₛ T,ins := ⟪B ∪ {i}⟫
  have sm := size.subset_l I Z (fun x h => ((read x).mp h).1)
  have small := ((sm.union_l I Z hw om wm qs add).insert_l I Z hw put).insert_l I Z hw ins
  have em : M.MemberSubset E μ := fun x h =>
    ((add x).mp h).elim (fun l => ((read x).mp l).2) (qm x)
  have bm : M.MemberSubset B μ := fun x h => ((put x).mp h).elim (em x) (fun e => e.symm ▸ vm)
  have tm : M.MemberSubset T μ := fun x h => ((ins x).mp h).elim (bm x) (fun e => e.symm ▸ im)
  obtain_dep ⟨v,low,_,bound⟩ := small
  obtain_dep ⟨a,am,bd⟩ := (ZF.small_subset_bounded_l I Z reg tm low bound).exists_bound
  obtain_dep ⟨b,mb,ab⟩ := reg.isLimitOrdinal.2.2 a am
  have sub : M.MemberSubset T b := fun x h =>
    (bd x h).elim (fun e => e.symm ▸ ab) ((om.mem mb).transitive a ab x)
  have eb : M.MemberSubset E b := fun x h => sub x ((ins x).mpr (.inl ((put x).mpr (.inl h))))
  have vb := sub ν ((ins ν).mpr (.inl ((put ν).mpr (.inr rfl))))
  obtainₛ g,inc := ⟪ν ↪ b⟫ using I via ((om.mem mb).transitive ν vb)
  exact ⟨b,mb,sub i ((ins i).mpr (.inr rfl)),ZF.exists_compositionInjection Z I fp inc,
    fun x xp xm => eb x ((add x).mpr (.inl ((read x).mpr ⟨xp,xm⟩))),
    fun N j r x xn ox => eb x ((add x).mpr (.inr (high N j r x xn ox)))⟩

end YesMetaZFC.SetTheory

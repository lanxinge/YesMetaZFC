import YesMetaZFC.SetTheory.Ideal.ClubFiltrationTable
import YesMetaZFC.SetTheory.Card.Cofinality.Countable

/-! # Shelah 引理 4.4 的非例外闭集 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Oc_short_ordinal_d / oc_short_ordinal_m (κ α) in M using I :=
  ⟪Formula.satisfies_isEmpty_iff(α) ∨ (∃ b, Formula.satisfies_isSuccessor_iff(α,b)) ∨
    ∃ U, Oc_short_cofinal_d(κ,α,U)⟫

set_predicate Oc_small_ordinals_d / oc_small_ordinals_m (κ ν T) in M using I :=
  ⟪∀ β, β ∈ T ↔ β ∈ ν ∧ Oc_short_ordinal_d(κ,β)⟫

set_predicate Oc_shelah_direct_d / oc_shelah_direct_m (α T D C) in M :=
  ⟪∀ x, x ∈ C ↔ x ∈ α ∧ ((x ∈ D ∧ x ∈ T) ∨ Oc_acc_d(D,x))⟫

/-- 所有小共尾度序数构成一个内部集合，零和后继也在其中。 -/
theorem oc_small_ordinals_l (Z : M.Models ZF) (κ ν : M.Domain) :
    ∃ T, Oc_small_ordinals_d I κ ν T := by
  let φ : UnarySchema 1 := {code := closedₛ (oc_short_ordinal_m (𝒞 := 𝒞) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => κ,fun _ => κ⟩
  have sat x : φ.denote ρ x ↔ Oc_short_ordinal_d I κ x := readₛ oc_short_ordinal_sat_l I Z.1 ..
  obtain ⟨T,tt⟩ := ZF.separation_exists_d Z φ ρ ν
  exact ⟨T,fun x => (tt x).trans (and_congr_right fun _ => sat x)⟩

private set_predicate Oc_shelah_direct_at_d / oc_shelah_direct_at_m (T D x) in M :=
  ⟪(x ∈ D ∧ x ∈ T) ∨ Oc_acc_d(D,x)⟫

/-- 非例外情形保留小共尾度旧点，并补入所有累积点。 -/
theorem oc_shelah_direct_l (Z : M.Models ZF) {κ ν α T D a}
    (no : M.IsOrdinal ν) (αν : M.mem α ν) (small : M.CardinalLessOrEqual I D a)
    (ak : M.mem a κ) (Tt : Oc_small_ordinals_d I κ ν T) :
    ∃ C, Oc_shelah_direct_d (M := M) α T D C ∧ Oc_closed_d α C ∧ M.MemberSubset C T := by
  let ao := no.mem αν
  let kp := ZF.modelsKP Z
  let φ : UnarySchema 2 := {code := closedₛ (oc_shelah_direct_at_m (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => T,fun _ => T⟩ : Env M 1).push D
  have sat x : φ.denote ρ x ↔ Oc_shelah_direct_at_d (M := M) T D x := readₛ oc_shelah_direct_at_sat_l ..
  obtain ⟨C,cc⟩ := ZF.separation_exists_d Z φ ρ α
  have direct : Oc_shelah_direct_d (M := M) α T D C := fun x => (cc x).trans (and_congr_right fun _ => sat x)
  refine ⟨C,direct,⟨fun x hx => ((direct x).mp hx).1,?_⟩,?_⟩
  · intro x xα acc
    have hit b (bx : M.mem b x) : ∃ y, M.mem y x ∧ M.mem b y ∧ M.mem y D := by
      obtain ⟨y,yx,by',yc⟩ := acc.2 b bx
      rcases ((direct y).mp yc).2 with yd | ya
      · exact ⟨y,yx,by',yd.1⟩
      · obtain ⟨z,zy,bz,zd⟩ := ya.2 b by'
        exact ⟨z,(ao.mem xα).transitive y yx z zy,bz,zd⟩
    obtain ⟨b,bx,_⟩ := acc.1
    exact (direct x).mpr ⟨xα,Or.inr ⟨(hit b bx).imp fun _ h => ⟨h.1,h.2.2⟩,hit⟩⟩
  · intro x xc
    obtain ⟨xα,hx⟩ := (direct x).mp xc
    rcases hx with h | acc
    · exact h.2
    · obtain ⟨U,uu⟩ := KP.intersection_exists_d kp D x
      obtain ⟨f,fi⟩ := ZF.exists_inclusionInjection Z I (fun y hy => ((uu y).mp hy).1)
      obtain ⟨g,gi⟩ := small
      exact (Tt x).mpr ⟨no.transitive α αν x xα,Or.inr (Or.inr ⟨U,
        (fun y hy => ((uu y).mp hy).2),
        (fun y yx => (acc.2 y yx).imp fun v h => ⟨(uu v).mpr ⟨h.2.2,h.1⟩,h.2.1⟩),
        a,ak,ZF.exists_compositionInjection Z I fi gi⟩)⟩

/-- 两条原始列对应的初段相同，则取小共尾度点并补累积点的操作也相同。 -/
theorem oc_shelah_direct_restrict_l {α β T D E C B}
    (ao : M.IsOrdinal α) (βα : M.mem β α)
    (cut : ∀ x, M.mem x E ↔ M.mem x D ∧ M.mem x β)
    (hc : Oc_shelah_direct_d (M := M) α T D C) (hb : Oc_shelah_direct_d (M := M) β T E B) :
    ∀ x, M.mem x B ↔ M.mem x C ∧ M.mem x β := by
  intro x
  have tmp (xβ : M.mem x β) : Oc_acc_d E x ↔ Oc_acc_d D x := by
    have db y (yx : M.mem y x) : M.mem y E ↔ M.mem y D :=
      (cut y).trans (and_iff_left ((ao.mem βα).transitive x xβ y yx))
    exact and_congr
      ⟨fun ⟨y,yx,ye⟩ => ⟨y,yx,(db y yx).mp ye⟩,fun ⟨y,yx,yd⟩ => ⟨y,yx,(db y yx).mpr yd⟩⟩
      ⟨fun e y yx => (e y yx).imp fun z h => ⟨h.1,h.2.1,(db z h.1).mp h.2.2⟩,
        fun d y yx => (d y yx).imp fun z h => ⟨h.1,h.2.1,(db z h.1).mpr h.2.2⟩⟩
  refine (hb x).trans ⟨fun ⟨xβ,h⟩ => ⟨(hc x).mpr ⟨ao.transitive β βα x xβ,
    h.imp (fun ⟨xe,xt⟩ => ⟨((cut x).mp xe).1,xt⟩) (tmp xβ).mp⟩,xβ⟩,?_⟩
  rintro ⟨xc,xβ⟩
  exact ⟨xβ,((hc x).mp xc).2.imp (fun ⟨xd,xt⟩ => ⟨(cut x).mpr ⟨xd,xβ⟩,xt⟩) (tmp xβ).mpr⟩

end YesMetaZFC.SetTheory.Ideal

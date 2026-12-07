import YesMetaZFC.SetTheory.Ideal.Nonstationary
import YesMetaZFC.SetTheory.Ideal.WeakWellFounded
import YesMetaZFC.Model.Forcing.Extension.WeakOperations

/-! # 弱准备扩张中的真实非平稳理想 -/
namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project Model.Forcing Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 在同一实际求值域内分离检查序数的全部非平稳子集。 -/
theorem il_weak_ns_l (kp : M.Models KP) (sep : Sep_schema_d M)
    (power : ∀ X, ∃ P, M.IsPowerSetOf P X) (wf : _root_.WellFounded M.mem)
    {Q R z p A : M.Domain} (O : Cond_order_d M Q R z) {U : M.Domain → Prop}
    (g : Generic_d M Q R z U) (pu : U p) :
    let W := il_weak_names_l kp wf Q
    let E := ext_structure_l W U
    ∀ a : E.Domain, a.val = ground_map_l M wf A → ∃ J : E.Domain, Ns_ideal_d a J := by
  intro W E a ha
  have empty : ∃ t, Name_d M Q t := by
    obtain ⟨t,ht⟩ := KP.exists_empty kp
    exact ⟨t,name_empty_l M (KP.exists_pair kp) Q t ht⟩
  obtain_dep ⟨a₀,P,h₀,hP⟩ := il_weak_ground_power_l kp sep power wf O g pu A
  have eq : a₀ = a := Subtype.ext (h₀.trans ha.symm)
  exact ns_ideal_of_power_l (val_separation_l kp sep wf (ground_setlike_l M) empty O g) (eq ▸ hP)

/-- 成员满包含对旧序数的全部子集满时，两侧实际非平稳理想也由该包含精确对应。 -/
theorem il_ns_image_l {E F : Structure.{u}}
    (k : E.Domain → F.Domain) (ki : Function.Injective k)
    (kf : ∀ a x, F.mem x (k a) ↔ ∃ b, E.mem b a ∧ k b = x)
    (ext : Extensional F) {a J : E.Domain} {I : F.Domain}
    (cover : ∀ X, F.MemberSubset X (k a) → ∃ Y, k Y = X)
    (stat : ∀ X, Oc_stationary_d a X ↔ Oc_stationary_d (k a) (k X))
    (small : Ns_ideal_d a J) (big : Ns_ideal_d (k a) I) : k J = I := by
  have mem {x y} : F.mem (k x) (k y) ↔ E.mem x y := image_member_l k ki kf
  have sub {X} : F.MemberSubset (k X) (k a) ↔ E.MemberSubset X a := by
    refine ⟨fun h y hy => mem.mp (h (k y) (mem.mpr hy)),fun h z hz => ?_⟩
    obtain ⟨y,hy,rfl⟩ := (kf X z).mp hz
    exact mem.mpr (h y hy)
  have isNS {L : Structure.{u}} {a J : L.Domain} (ns : Ns_ideal_d a J) (X : L.Domain) :
      L.mem X J ↔ L.MemberSubset X a ∧ ¬ Oc_stationary_d a X :=
    ⟨fun h => ⟨((ns X).mp h).1,fun st => ((ns_pos_iff_stationary_l ns X).mpr st).2 h⟩,
      fun ⟨s,h⟩ => Classical.byContradiction fun n => h ((ns_pos_iff_stationary_l ns X).mp ⟨s,n⟩)⟩
  have same X : E.mem X J ↔ F.mem (k X) I := (isNS small X).trans
    ((and_congr sub.symm (not_congr (stat X))).trans (isNS big (k X)).symm)
  apply ext.eq_of_same_members
  intro X
  constructor
  · intro h
    obtain ⟨Y,hY,rfl⟩ := (kf J X).mp h
    exact (same Y).mp hY
  · intro h
    obtain ⟨Y,rfl⟩ := cover X ((big X).mp h).1
    exact mem.mpr ((same Y).mpr h)

end YesMetaZFC.SetTheory.Ideal

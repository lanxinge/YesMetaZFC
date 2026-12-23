import YesMetaZFC.Model.SetTheory.DirectedSystem.Isomorphism

/-! # 同一定向系统的任意两个关系极限之间的典范同构 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {J L A p T R q C S q' C' S' : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

include Z in
theoremₛ Di_limit_d.iso_l (sys : Di_system_d J L A p T R)
    (one : Di_limit_d A p T R q C S) (two : Di_limit_d A p T R q' C' S') :
    ∃ e, M.IsSetBijectionFromTo I e C C' ∧
      (∀ x a b, Rd_entry_d x a q → Rd_entry_d x b q' → Rd_entry_d a b e) ∧
      ∀ a b u v, Rd_entry_d a u e → Rd_entry_d b v e → (Rd_entry_d a b S ↔ Rd_entry_d u v S') := by
  have fiber x y i u v (xi : Rd_entry_d x i p) (yi : Rd_entry_d y i p)
      (xu : Rd_entry_d x u q') (yv : Rd_entry_d y v q') :
      (x = y ↔ u = v) ∧ (Rd_entry_d x y R ↔ Rd_entry_d u v S') := by
    have xx := sys.identity x (sys.index.bound_l xi).1
    have yy := sys.identity y (sys.index.bound_l yi).1
    exact ⟨(sys.eq_at_l xi yi).symm.trans (two.kernel _ _ _ _ xu yv).symm,
      (sys.rel_at_l xi yi xx yy).symm.trans (two.relation _ _ _ _ xu yv).symm⟩
  haveₛ⟨e,inj,read,rel,_⟩ := di_factor_embedding_l Z sys one two.projection
    (fun _ _ _ _ => two.commute_l sys) fiber
  refine ⟨e,⟨inj,?_⟩,read,rel⟩
  intro b bc
  haveₛ⟨x,xb⟩ := (two.range b).mp bc
  haveₛ⟨a,ac,xa⟩ := one.projection.2.1 _ (two.projection.bound_l xb).1
  exact ⟨a,ac,read _ _ _ xa xb⟩

end YesMetaZFC.SetTheory.Internal

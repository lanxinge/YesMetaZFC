import YesMetaZFC.SetTheory.InnerModel.Separation.Enclosure
import YesMetaZFC.SetTheory.Card.Finite

/-! # Rudimentary 闭包包含其内部有限子集 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

/-- 用内部有限集合归纳得到成集性，包括非标准有限参数。 -/
theorem rd_finite_mem_l (Z : M.Models ZF) {ω C x S : M.Domain} (hw : M.IsOmega ω)
    (hc : Rd_closed_d C) (hx : M.mem x C) (hf : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω S)
    (sub : M.MemberSubset S C) : M.mem S C := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let ρ : Env M 1 := ⟨fun _ => C, fun _ => x⟩
  let φ : UnarySchema 1 := { code := closedₛ .imp (Formula.subset .newest (.bound 1)) (.mem .newest (.bound 1)) }
  have sat s : φ.denote ρ s ↔ (M.MemberSubset s C → M.mem s C) := by
    simp only [φ, schema_read, Formula.satisfies_imp_iff, Formula.satisfies_subset_iff, Formula.satisfies_mem_iff]
    rfl
  apply (sat S).mp (ZF.finite_ind_l I Z hw φ ρ ?_ ?_ S hf) sub
  · intro e he
    obtain_dep ⟨z, hz, spec⟩ := hc.exists_l k .diff hx hx hx
    have eq := Z.1.eq_of_same_members z e fun y => iff_of_false (fun hy => ((spec y).mp hy).2 ((spec y).mp hy).1) (he y)
    exact (sat e).mpr (fun _ => eq ▸ hz)
  · intro s a t _ ih hT
    apply (sat t).mpr
    intro sub
    obtain_dep ⟨b, hb, insert⟩ := rd_insert_closed_l k hc
      ((sat s).mp ih (fun x hx => sub x ((hT x).mpr (.inl hx)))) (sub a ((hT a).mpr (.inr rfl)))
    have eq := Z.1.eq_of_same_members b t fun x => (insert x).trans (hT x).symm
    exact eq ▸ hb

end YesMetaZFC.SetTheory.InnerModel

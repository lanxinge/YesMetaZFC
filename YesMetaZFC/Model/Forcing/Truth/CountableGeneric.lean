import YesMetaZFC.Model.Forcing.Truth.Truth
import YesMetaZFC.Model.Forcing.Extension.Generic

/-! # 可数地面上的某条件力迫 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u v
variable {M : Structure.{u}}

/-- 可数地面中某个非零条件的力迫，等价于某个实际泛型扩张中原公式成立。 -/
theorem countable_some_forces_l {B R z : M.Domain} (O : Cond_order_d M B R z)
    (d : Nat → M.Domain) (onto : Function.Surjective d)
    (kp : M.Models KP) (sep : Sep_schema_d M)
    (wf : _root_.WellFounded M.mem) (like : Setlike_d.{u,v} M) (empty : ∃ t, Name_d M B t)
    {n} (φ : Formula 1 n) (fc : φ.FreeClosed) (ρ : Env M n)
    (names : ∀ t : Term n, Name_d M B (t.eval ρ)) :
    let N := name_domain_l M wf like B empty
    (∃ p, M.mem p B ∧ p ≠ z ∧ Forces_d M B R z φ ρ p) ↔
      ∃ U, Generic_d M B R z U ∧ ∃ η : Env (ext_structure_l N U) n,
        Val_env_d (E := ext_structure_l N U) (fun t x => Val_d M B U t x.val) ρ η ∧
        Formula.satisfies η φ := by
  dsimp only
  constructor
  · rintro ⟨p,hp,pn,force⟩
    obtain_dep ⟨U,g,pU⟩ := internal_generic_l O d onto hp pn
    let N := name_domain_l M wf like B empty
    let E := ext_structure_l N U
    have value t (ht : Name_d M B t) : ∃ x : E.Domain, Val_d M B U t x.val := by
      obtain_dep ⟨x,hx,_⟩ := val_exists_unique_l M wf like B U ht
      exact ⟨⟨x,(ext_iff_l M wf like B empty U x).mpr ⟨t,hx⟩⟩,hx⟩
    obtain ⟨b,hb⟩ := Classical.axiomOfChoice (fun i : Fin n => value (ρ.bound i) (names (.bound i)))
    obtain ⟨f,hf⟩ := Classical.axiomOfChoice (fun i : Nat => value (ρ.free i) (names (.free i)))
    let η : Env E n := ⟨b,f⟩
    have vals : Val_env_d (E := E) (fun t x => Val_d M B U t x.val) ρ η :=
      fun t => match t with
        | .bound i => hb i
        | .free i => hf i
    exact ⟨U,g,η,vals,(val_formula_eval_l O kp sep g wf like empty φ fc ρ η vals).2.mp ⟨p,pU,force⟩⟩
  · rintro ⟨U,g,η,vals,truth⟩
    obtain_dep ⟨p,pU,force⟩ := (val_formula_eval_l O kp sep g wf like empty φ fc ρ η vals).2.mpr truth
    exact ⟨p,(g.proper p pU).1,(g.proper p pU).2,force⟩

end YesMetaZFC.Model.Forcing.Internal

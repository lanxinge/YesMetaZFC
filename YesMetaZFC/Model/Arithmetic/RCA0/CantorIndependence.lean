import YesMetaZFC.Model.Arithmetic.RCA0.CantorSentence
import YesMetaZFC.Model.Arithmetic.RCA0.ScottDegrees
import YesMetaZFC.Model.Arithmetic.PA.Scott.Cover

/-! # Cantor 柱覆盖紧致性在 RCA₀ 上两侧独立 -/
namespace YesMetaZFC.Model.Arithmetic.RCA0.Cantor
open Logic FirstOrder Logic.Arithmetic.RCA0.Cantor PA.Scott
set_option autoImplicit false

theoremₛ independent_m :
    (¬Derives Logic.Arithmetic.RCA0.theory_m [] compact_m) ∧
    (¬Derives Logic.Arithmetic.RCA0.theory_m [] (.neg compact_m)) := by
  constructor
  · intro p
    let X : Nat → Bool := fun _ => false
    have hI := cone_ideal_m X
    have hr := ideal_models_m hI
    have hit := p.sound hr Env.empty (by intro θ hθ; cases hθ)
    exact cone_not_wkl_m X ((omega_wkl_compact_iff_m hI.inhabited_m).mpr (Theory.models_insert.mpr ⟨hit, hr⟩))
  · intro p
    obtain_dep ⟨F, hs, _, _⟩ := countable_cover_m (fun _ _ => false)
    have hr := ideal_models_m hs.toIdeal_d
    have hc := (compact_iff_m hs.inhabited_m).mpr (compact_of_scott_m hs)
    exact p.sound hr Env.empty (by intro θ hθ; cases hθ) hc

end YesMetaZFC.Model.Arithmetic.RCA0.Cantor

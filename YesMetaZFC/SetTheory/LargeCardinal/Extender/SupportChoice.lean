import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportRefinement
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFunctionEvaluation

/-! # 有界存在式在共同支撑上的选值

只在一个低域中寻找候选，先对存在候选的输入作分离。若此集合为大集，
在其上选第一个成功值，在其余点补一个固定值。否则在其补集上无解。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

open FilterZF

variable (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
include Z ob lx

theoremₛ ew_select_l (dx : M.mem D X) (tx : M.mem T X) (dt : M.mem d T) (u : Sf_ultra_d X D U)
    {l} (φ : Delta0BinarySchema l) (η : Env M l) (par : ∀ i, M.mem (η.bound i) X) :
    (∃ P, M.mem P U ∧ ∀ s, M.mem s P → ∀ v, M.mem v T → ¬ φ.denote η v s) ∨
    ∃ P g, M.mem P U ∧ M.mem g X ∧ Fn0_d D T g ∧
      ∀ s, M.mem s P → ∀ v, Rd_entry_d s v g → φ.denote η v s := by
  let ψ : Delta0UnarySchema (l+1) := {
    code := closedₛ Formula.existsMem (.bound 1)
      (binary_pred_m φ.toBinarySchema (fun i => .bound i.succ.succ.succ) .newest (.bound 1))
    delta0 := deltaₛ .existsMem _ (φ.delta0.bind_l _) }
  have sat s : ψ.denote (η.push T) s ↔ ∃ v, M.mem v T ∧ φ.denote η v s := by
    simp only [ψ,schema_read,Formula.satisfies_existsMem_iff,binary_pred_sat_l]
    rfl
  obtain_dep ⟨P,px,cut⟩ := ja_separation_l Z ob lx dx ψ (η.push T) (Fin.cases tx par)
  have sub s (h : M.mem s P) := ((cut s).mp h).1
  obtain_dep ⟨Q,qx,diff⟩ := (ja_value_closed_l K ob lx).1.exists_l k .diff dx px dx
  rcases u.decides P Q px sub qx diff with yes | no
  · let χ : Delta0BinarySchema (l+1) := {
      code := closedₛ .imp (.mem .newest (.bound 2))
        (binary_pred_m φ.toBinarySchema (fun i => .bound i.succ.succ.succ) (.bound 1) .newest)
      delta0 := deltaₛ .imp (.mem ..) (φ.delta0.bind_l _) }
    have read v s : χ.denote (η.push P) v s ↔ (M.mem s P → φ.denote η v s) := by
      simp only [χ,schema_read,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,binary_pred_sat_l]
      rfl
    obtain_dep ⟨g,gx,fn,val⟩ := ja_uniform_l Z ob lx dx tx χ (η.push P) (Fin.cases px par) (by
      intro s _
      by_cases sp : M.mem s P
      · obtain_dep ⟨v,vt,h⟩ := (sat s).mp ((cut s).mp sp).2
        exact ⟨v,vt,(read v s).mpr (fun _ => h)⟩
      · exact ⟨d,dt,(read d s).mpr (fun h => (sp h).elim)⟩)
    exact .inr ⟨P,g,yes,gx,fn,fun s sp v sv => (read v s).mp (val s v sv) sp⟩
  · refine .inl ⟨Q,no,?_⟩
    intro s sq v vt h
    have ⟨sd,out⟩ := (diff s).mp sq
    exact out ((cut s).mpr ⟨sd,(sat s).mpr ⟨v,vt,h⟩⟩)

end YesMetaZFC.SetTheory.LargeCardinal

import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportCollapse

/-! # 有界公式在支撑滤子中的二择性

只对源层中可检验的公式作二择。对外部任意给定的一族完整赋值，
不需要也不声称有限支撑生成的滤子是超滤子。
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

variable {l : Nat} {ps : Fin l → M.Domain} {η : Env M l} {φ ψ : Formula 1 l}

def Ew_agree_d (ω d ζ F : M.Domain) (ps : Fin l → M.Domain) (η : Env M l) (φ : Formula 1 l) : Prop :=
  Ew_big_d ω d ζ F fun e => ∀ ρ : Env M l, Ew_env_d d ζ ps e ρ →
    (Formula.satisfies η φ ↔ Formula.satisfies ρ φ)

theoremₛ Ew_agree_d.neg_l (h : Ew_agree_d ω d ζ F ps η φ) :
    Ew_agree_d ω d ζ F ps η (.neg φ) :=
  Ew_big_d.mono_l h fun _ _ sat ρ env => not_congr (sat ρ env)

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (dx : M.mem d X) (base : Ew_source_d k ω d ζ X F)
include hw ob lx dx base
variable (nodes : ∀ i, Ew_node_d ω d ζ X (ps i))
include nodes

theoremₛ ew_decide_l (hd : φ.IsDelta0) (hc : φ.FreeClosed) :
    Ew_true_d ω d ζ F ps φ ∨ Ew_true_d ω d ζ F ps (.neg φ) := by
  have weak (ρ : Env M l) (x : M.Domain) :
      Formula.satisfies (ρ.push x) φ.weaken ↔ Formula.satisfies ρ φ := by
    rw [Definitional.Formula.weaken,Formula.satisfies_rename]
    rfl
  rcases ew_witness_l Z hw ob lx dx base nodes (φ := φ.weaken)
      (hd.bind_l (fun i => .bound i.succ)) ((Definitional.Formula.freeClosed_weaken φ).mpr hc) with
      ⟨T,_,dt,no⟩ | ⟨q,nq,yes⟩
  · exact .inr (no.mono_l fun _ _ miss ρ env sat => (miss ρ env).2 d dt ((weak ρ d).mpr sat))
  · refine .inl (Ew_big_d.mono_l yes fun e fe hit ρ env => ?_)
    obtain_dep ⟨x,_,qx,_⟩ := nq.value_l k fe
    exact (weak ρ x).mp (hit _ (env.push_l qx))

omit ob lx dx in
theoremₛ Ew_agree_d.truth_l (h : Ew_agree_d ω d ζ F ps η φ) :
    Formula.satisfies η φ ↔ Ew_true_d ω d ζ F ps φ := by
  refine ⟨fun yes => Ew_big_d.mono_l h fun _ _ sat ρ env => (sat ρ env).mp yes,fun yes => ?_⟩
  obtain_dep ⟨e,fe,eq,hit⟩ := Ew_big_d.compatible_l Z base hw h yes
  obtain ⟨ρ,env⟩ := ew_env_l k nodes fe
  exact (eq ρ env).mpr (hit ρ env)

theoremₛ ew_binary_l (hd : φ.IsDelta0) (hc : φ.FreeClosed) (i j : Fin l)
    (rel : M.Domain → M.Domain → Prop)
    (read : ∀ ρ : Env M l, Formula.satisfies ρ φ ↔ rel (ρ.bound i) (ρ.bound j))
    (test : rel (η.bound i) (η.bound j) ↔ Ew_big_d ω d ζ F (fun e =>
      ∀ x y, Ew_value_d d ζ (ps i) e x → Ew_value_d d ζ (ps j) e y → rel x y)) :
    Ew_agree_d ω d ζ F ps η φ := by
  by_cases pos : rel (η.bound i) (η.bound j)
  · exact (test.mp pos).mono_l fun _ _ h ρ env =>
      ⟨fun _ => (read ρ).mpr (h _ _ (env i) (env j)),fun _ => (read η).mpr pos⟩
  rcases ew_decide_l Z hw ob lx dx base nodes hd hc with yes | no
  · apply (pos (test.mpr ?_)).elim
    refine Ew_big_d.mono_l yes fun e fe sat x y ix jy => ?_
    obtain ⟨ρ,env⟩ := ew_env_l k nodes fe
    obtain rfl := (nodes i).unique_l k fe (env i) ix
    obtain rfl := (nodes j).unique_l k fe (env j) jy
    exact (read ρ).mp (sat ρ env)
  · exact Ew_big_d.mono_l no fun _ _ miss ρ env =>
      ⟨fun h => (pos ((read η).mp h)).elim,fun h => (miss ρ env h).elim⟩

end YesMetaZFC.SetTheory.LargeCardinal

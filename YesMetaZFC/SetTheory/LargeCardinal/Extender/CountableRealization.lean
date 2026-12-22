import YesMetaZFC.SetTheory.LargeCardinal.Extender.CountableTests

/-! # 可数多个大集有共同完整赋值

这里对集合编码的测试族作断言。没有说它们的交本身仍由有限支撑保证。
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
variable {J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

theoremₛ ew_test_columns_l (hw : M.IsOmega ω) (dc : Dc_d I ω) (seq : Fseq_space_d I ω ζ S)
    (fam : Es_family_d I π d ζ S F) (sub : M.MemberSubset π σ) (fn : M.IsSetFunctionFromTo I σ V W)
    (size : M.CardinalLessOrEqual I X ω) (has : ∃ x, M.mem x X)
    (yes : ∀ x, M.mem x X → Ew_big_d ω d ζ F (fun e => Rd_entry_d x e R)) :
    ∃ A B, Fn0_d ω S A ∧ Fn0_d ω V B ∧
      (∀ i a E, Rd_entry_d i a A → Rd_entry_d i E B → Eg_test_d σ a E) ∧
      ∀ e, Fn0_d ζ d e → (∀ i a E n t, Rd_entry_d i a A → Rd_entry_d i E B →
        Cp0_d n ζ d a e t → Fn0_d n ζ a → M.mem t E) → ∀ x, M.mem x X → Rd_entry_d x e R := by
  obtain_dep ⟨x,xx⟩ := has
  obtain_dep ⟨f,inj⟩ := size
  obtain_dep ⟨L,fl,back⟩ := ZF.injection_retract_l I Z inj (fun _ h => h) xx
  obtain_dep ⟨A,B,fa,fb,rows⟩ := ew_rows_l Z hw dc seq fam sub fn (fn0_of_function_l k fl) yes
  refine ⟨A,B,fa,fb,fun i a E ia ie => (rows i a E ia ie).1,fun e fe all y yx => ?_⟩
  obtain_dep ⟨i,iw,yi⟩ := inj.1.2.2 y yx
  obtain_dep ⟨a,_,ia⟩ := fa.2.1 i iw
  obtain_dep ⟨E,_,ie⟩ := fb.2.1 i iw
  obtain_dep ⟨_,v,iv,n,an,hit⟩ := rows i a E ia ie
  obtain rfl := fl.1.2 i y v (back y i yi) iv
  obtain_dep ⟨t,ct⟩ := cp0_exists_l k an fe
  exact hit e fe t ct (all i a E n t ia ie ct an)

variable (hw : M.IsOmega ω) (tn : M.TransitiveSet N) (tw : M.TransitiveSet W)
    (cl : Rd_closed_d N) (wn : M.mem ω N) (emb : Spred_s1_emb_d I N H W H' σ)
    (dz : Rd_entry_d d ζ σ)
include hw tn tw cl wn emb dz
variable (closed : ∀ f, Fn0_d ω N f → M.mem f N)
    (lines : ∀ f, Fn0_d ω ζ f → M.mem f W) (ne : ∃ x, M.mem x d)
include closed lines ne
variable (dc : Dc_d I ω) (seq : Fseq_space_d I ω ζ S) (fam : Es_family_d I π d ζ S F)
    (sub : M.MemberSubset π σ)
include dc seq fam sub

theoremₛ ew_realize_l (size : M.CardinalLessOrEqual I X ω)
    (yes : ∀ x, M.mem x X → Ew_big_d ω d ζ F (fun e => Rd_entry_d x e R)) :
    ∃ e, Fn0_d ζ d e ∧ ∀ x, M.mem x X → Rd_entry_d x e R := by
  by_cases has : ∃ x, M.mem x X
  · have map := emb.bounded_l k tn tw
    obtain_dep ⟨A,B,fa,fb,hit,meet⟩ := ew_test_columns_l Z hw dc seq fam sub map.inject.1 size has yes
    obtain_dep ⟨e,fe,all⟩ := ew_assignment_l Z hw tn tw cl wn emb dz closed lines ne seq fa fb hit
    exact ⟨e,fe,meet e fe all⟩
  · obtain_dep ⟨z,zd⟩ := ne
    obtainₛ e,fn,read := ⟪ζ ↦ z ∈ d⟫ using I via zd
    exact ⟨e,fn0_of_function_l k fn,fun y h => (has ⟨y,h⟩).elim⟩

end YesMetaZFC.SetTheory.LargeCardinal

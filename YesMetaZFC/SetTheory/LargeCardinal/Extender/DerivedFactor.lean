import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedNormal

/-! # 导出测度在因子图下逐个支撑吻合

先复合低层嵌入，再在同一支撑空间上实际导出测度表。检验集的元数
由有界初等性保持，是否测度一则由交换三角形直接判定。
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

theoremₛ eg_arity_delta_l {l} (d n x : Term l) : (eg_arity_m d n x).IsDelta0 :=
  .forallMem _ (fn0_delta_l ..)

variable (g₀ : Ra_delta_map_d k U V g) (map : Ra_delta_map_d k V W π)
include g₀ map

theoremₛ eg_compose_l :
    ∃ j, Ra_delta_map_d k U W j ∧ ∀ x y, Rd_entry_d x y j ↔ ∃ t, Rd_entry_d x t g ∧ Rd_entry_d t y π := by
  have fg := fn0_of_function_l k g₀.inject.1
  have fp := fn0_of_function_l k map.inject.1
  obtain_dep ⟨j,comp⟩ := cp0_exists_l k fg fp
  have read x y := comp.entry_l (x := x) (z := y) fg fp
  refine ⟨j,⟨⟨fn0_function_l k comp.1,?_⟩,?_⟩,read⟩
  · intro x y z xz yz
    obtain_dep ⟨u,xu,uz⟩ := (read x z).mp xz
    obtain_dep ⟨v,yv,vz⟩ := (read y z).mp yz
    exact g₀.inject.2 x y u xu ((map.inject.2 v u z vz uz) ▸ yv)
  · intro l φ hd hc ρ η val
    obtain_dep ⟨t,mid⟩ := Classical.axiomOfChoice (fun i => (read _ _).mp (val i))
    let σ : Env M l := ⟨t,ρ.free⟩
    exact (g₀.delta hd hc ρ σ (fun i => (mid i).1)).trans (map.delta hd hc σ η (fun i => (mid i).2))

theoremₛ Es_family_d.factor_l (hw : M.IsOmega ω) (tu : M.TransitiveSet U) (wu : M.MemberSubset ω U)
    (kd : Rd_entry_d κ d g) (dz : Rd_entry_d d ζ π) (seq : Fseq_space_d I ω ζ S)
    (fam : Es_family_d I π d ζ S F) :
    ∃ j G, Ra_delta_map_d k U W j ∧ Rd_entry_d κ ζ j ∧
      (∀ x y, Rd_entry_d x y j ↔ ∃ t, Rd_entry_d x t g ∧ Rd_entry_d t y π) ∧
      Es_family_d I j κ ζ S G ∧
      ∀ n, M.mem n ω → ∀ a, Co_inj0_d n ζ a → ∀ x y, Rd_entry_d x y g →
        (Eg_hit_d G a x ↔ Eg_hit_d F a y) := by
  obtain_dep ⟨j,im,comp⟩ := eg_compose_l Z g₀ map
  obtain_dep ⟨G,old⟩ := es_family_exists_l I Z hw seq j κ
  refine ⟨j,G,im,(comp _ _).mpr ⟨d,kd,dz⟩,comp,old,?_⟩
  intro n nw a inj x y xy
  rw [old.trace_l Z seq U n nw a inj x (g₀.inject.1.input_mem_of_pairMember xy),
    fam.trace_l Z seq V n nw a inj y (g₀.inject.1.output_mem_of_pairMember xy)]
  refine and_congr ?_ ⟨?_,?_⟩
  · have fixed := g₀.natural_l Z hw tu nw (wu _ nw)
    transferₛ via g₀.delta using [kd,fixed,xy,eg_arity_delta_l] reading eg_arity_sat_l
  · rintro ⟨T,xt,at'⟩
    obtain_dep ⟨v,xv,vt⟩ := (comp x T).mp xt
    exact ⟨T,g₀.inject.1.1.2 x v y xv xy ▸ vt,at'⟩
  · rintro ⟨T,yt,at'⟩
    exact ⟨T,(comp _ _).mpr ⟨y,xy,yt⟩,at'⟩

end YesMetaZFC.SetTheory.LargeCardinal

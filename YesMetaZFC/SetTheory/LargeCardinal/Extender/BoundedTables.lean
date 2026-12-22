import YesMetaZFC.SetTheory.LargeCardinal.Extender.BoundedNames
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDiagramPair

/-! # 共尾度非 ω 时，商上可数图的低表表示

给定可数第二根的上图，先把全部代表函数放入一站。
实际求值图可高于 V。需要反射的只有旧标签域、标签对、关系表及低值图。
四个集合的上方版本都是原低图的像。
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
variable {B₀ G₀' P₀ S₁ T₁ S' h₀ h₁ P₁ D₂ V₁ W₁ Y₁ U₁ y₂ F₀ σ₀ L₀ D₁ j₁ σ₁ J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

structure Ew_tables_d (ω V X A W Y Q π D B R S f D' B' R' S' f' : M.Domain) : Prop where
  domain : Rd_entry_d D D' π
  pairs : Rd_entry_d B B' π
  relation : Rd_entry_d R R' π
  values : Rd_entry_d S S' π
  first : Rdg_data_d ω V X A D B R S f
  second : Rdg_data_d ω W Y Q D' B' R' S' f'

variable (hw : M.IsOmega ω) (ld : M.IsLimitOrdinal d) (lb : M.IsLimitOrdinal b)
    (lv : InnerModel.Ja_value_d A b V) (ht : Ra_height_d b V) (db : M.mem d b)
    (num : Ra_local_size_d d b V) (cut : Ra_power_cut_d A b V d β X)
include hw ld lb lv ht db num cut
variable (rv : M.mem r V) (gen : Ra_generated_d k ω A X r p)
    (acc : Ra_acceptable_d k A β) (ty : M.TransitiveSet Y) (map : Ra_delta_map_d k X Y j)
    (fin : Ra_fin_map_d k X A Y Q j) (co : Ra_cofinal_d Y j) (dz : Rd_entry_d d ζ j)
    (hull : Eg_hull_d ω X j d ζ Y)
    (ends : (V = X ∧ W = Y) ∨ Rd_entry_d V W j)
include rv gen acc ty map fin co dz hull ends

theoremₛ Eg_hull_d.tables_l (dc : Dc_d I ω) (cf : ¬ M.IsCofinality I ω b)
    (same : ∀ x, M.mem x V → ∀ y, Rd_entry_d x y j → Rd_entry_d x y π)
    (small : M.CardinalLessOrEqual I U ω) (fg : Fn0_d U Y g) :
    ∃ D B R S f D' B' R' S' f',
      Ew_tables_d ω V X A W Y Q π D B R S f D' B' R' S' f' ∧
      ∀ u y, Rd_entry_d u y g → ∃ a, Rd_entry_d a y f' := by
  obtain_dep ⟨wv,D,f,D',f',dv,fx,fn,dd,ff,cover⟩ :=
    hull.bounded_names_l Z hw ld lb lv ht db num cut map dz ty dc cf rv gen small fg
  have inc := ja_value_mono_l K cut.above lv cut.level
  obtain_dep ⟨B,R,S,bv,rr,sv,data⟩ := cut.diagram_l Z hw ld lb lv ht db num acc wv dv fx fn
  obtain_dep ⟨B',_,bb⟩ := map.inject.1.2.2 B (inc _ bv)
  obtain_dep ⟨R',_,move⟩ := map.inject.1.2.2 R (inc _ rr)
  obtain_dep ⟨S',_,ss⟩ := map.inject.1.2.2 S (inc _ sv)
  have high := data.image_l Z hw cut.ordinal cut.level acc ty map fin co ends (inc _ wv) dd bb move ss ff
  exact ⟨D,B,R,S,f,D',B',R',S',f',⟨same _ dv _ dd,same _ bv _ bb,
    same _ rr _ move,same _ sv _ ss,data,high⟩,cover⟩

end YesMetaZFC.SetTheory.LargeCardinal

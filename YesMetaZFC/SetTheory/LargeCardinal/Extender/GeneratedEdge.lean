import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedMeasure
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedReduction

/-! # 所属模型短扩张子的生成表示与测度迹

源与所属模型只在临界点的有限幂子集上一致。
主测度给出所属模型内的相对幂集，故读出实际边无需另给幂集闭包。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ u' v' w' E E' B B' C J L Q s T c' : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {N₀ R₀ B₀ B₁ L₁ π₀ F₀ σ₀ L₀ D₁ j₁ σ₁ J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

open Descriptive
variable {O K D₁' H₁ r₂ P₁ D₁ V₁ X₁ Y₁ : M.Domain}
variable {Φ : List Lr_formula}

structure Eg_edge_d (l : M.Models KP) (ω X Y j d L F : M.Domain) : Prop where
  src : Eg_source_d ω d X
  target : M.TransitiveSet Y
  map : Ra_delta_map_d l X Y j
  length : M.IsOrdinal L
  above : M.mem d L
  critical : ∃ b, Wd_crit_d (kp_pair_l l) X j d b ∧ M.MemberSubset L b
  hull : Eg_hull_d ω X j d L Y
  trace : Eg_trace_d ω d L X j F

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ It_ultra_d.edge_l (source : Ep_source_d I ω d K X R) (owner : Ep_source_d I ω d K' U T)
    (agree : Ea_agree_d ω d X U) (loc : It_local_d I ω U T d L F)
    (mx : Smem_d I c X R) (my : Smem_d I e Y S) (ultra : It_ultra_d I ω d L F c e j) :
    Eg_edge_d k ω X Y j d L F := by
  have read := owner.read_source_l Z
  have reverse : Ea_agree_d ω d U X := fun n D A hn hd sub => (agree n D A hn hd sub).symm
  have family := (loc.measures_l Z owner.omega read owner.code owner.theory).transfer_l reverse
  have coherent := (loc.coherent_l Z read owner.code).transfer_l Z reverse
  have atoms := loc.atoms_l Z read owner.code
  have normal := (loc.normal_l Z read owner.code).transfer_l Z owner source agree.subset_l
  have ord := loc.ordinals_l k owner.transitive owner.code
  have ⟨_,_,_,_,pre⟩ := (it_local_mem_l I owner.code).mp loc
  simp only [ex_short_m,ex_pre_m,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff] at pre
  have dl : M.mem d L := pre.1.2.2.2.2.1
  have map := ultra.delta_l Z mx my source.omega source.transitive
  obtain_dep ⟨b,_,db⟩ := map.inject.1.2.2 _ source.cardinal_mem
  have crit := ultra.critical_l Z source family owner agree loc dl mx my db
  have bound := ultra.support_l Z source family coherent atoms normal ord.1 ord.2 mx my db
  exact ⟨source.generated_source_l Z,ultra.transitive_l Z my.1,map,ord.2,dl,⟨b,crit,bound⟩,
    ultra.hull_l CM source mx my family coherent atoms normal ord.2 crit,
    ultra.trace_l CM source mx my family coherent atoms normal ord.1 ord.2⟩

section
variable (Z₀ : M.Models ZF)
local_alias "k₀" => ZF.modelsKP Z₀

theoremₛ Eg_edge_d.reduce_l (hw : M.IsOmega ω) (edge : Eg_edge_d k₀ ω X Y j d L F)
    (low : M.MemberSubset χ L)
    (bound : ∀ x, M.mem x L → Eg_generator_d ω X j d x → M.mem x χ) :
    Eg_hull_d ω X j d χ Y := by
  obtain_dep ⟨b,crit,lb⟩ := edge.critical
  have cb : M.MemberSubset χ b := fun _ h => lb _ (low _ h)
  refine ⟨fun y => ⟨?_,fun p => p.mem_l Z₀ hw edge.src edge.map crit.image edge.target⟩,
    edge.hull.closed,edge.hull.image,fun _ h => edge.hull.low _ (low _ h)⟩
  intro yy
  exact ((edge.hull.read y).mp yy).reduce_l Z₀ hw edge.src edge.map crit edge.target cb edge.length bound

end
end YesMetaZFC.SetTheory.LargeCardinal

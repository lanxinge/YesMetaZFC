import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedEdge
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedRigidity

/-! # 两条分叉边从同一末端图导出的测试

后续箭头固定的坐标上，原测度完全由复合图决定。
若连临界点也固定，复合图保留该临界点。因此两份分解有同一临界点，
并在公共支撑以下逐项相容。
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

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Wd_crit_d.unique_point_l (l : M.Models KP) (fn : Fn0_d X Y g)
    (left : Wd_crit_d (kp_pair_l l) X g d a) (right : Wd_crit_d (kp_pair_l l) X g d' b) : d = d' := by
  have unique := (fn0_function_l l fn).1.2
  rcases KP.ordinal_trichotomy_l l left.ordinal right.ordinal with eq | lt | gt
  · exact eq
  · exact (left.moved (unique _ _ _ (right.fixed _ lt) left.image)).elim
  · exact (right.moved (unique _ _ _ (left.fixed _ gt) right.image)).elim

variable (edge : Eg_edge_d k ω X U j d L F)
    (next : Ra_delta_map_d k U Y f) (comp : Cp0_d X U Y j f g)
include edge next comp

theoremₛ Eg_edge_d.critical_factor_l (fix : ∀ i, M.mem i d ∨ i = d → Rd_entry_d i i f) :
    ∃ a, Wd_crit_d I X g d a := by
  obtain_dep ⟨b,h,_⟩ := edge.critical
  have fn := fn0_of_function_l k edge.map.inject.1
  have fn' := fn0_of_function_l k next.inject.1
  obtain_dep ⟨a,_,ba⟩ := fn'.2.1 b (fn.bound_l h.image).2
  have oa : M.IsOrdinal a := by
    transferₛ from h.ordinal_image via next.delta using [ba,k,KP.ord0_delta_l] reading KP.ord0_sat_l
  exact ⟨a,h.ordinal,h.source,oa,(comp.value_l fn fn' h.image).mpr ba,
    fun eq => h.moved (next.inject.2 _ _ _ (eq ▸ fix d (.inr rfl) : Rd_entry_d d a f) ba),
    fun i id' => (comp.value_l fn fn' (h.fixed _ id')).mpr (fix i (.inl id'))⟩

theoremₛ Eg_edge_d.trace_factor_l (hw : M.IsOmega ω) (sub : M.MemberSubset χ L)
    (fix : ∀ i, M.mem i χ → Rd_entry_d i i f) : Eg_trace_d ω d χ X g F := by
  intro n nw a inj x xx
  have big := (co_inj0_iff_l k).mp inj
  have old := (co_inj0_iff_l k).mpr (show M.IsSetInjectionFromTo I a n L from
    ⟨big.1.mono_target_l I sub,big.2⟩)
  obtain_dep ⟨u,uu,xu⟩ := edge.map.inject.1.2.2 x xx
  obtain_dep ⟨y,_,uy⟩ := next.inject.1.2.2 _ uu
  have xy := (comp.value_l (fn0_of_function_l k edge.map.inject.1)
    (fn0_of_function_l k next.inject.1) xu).mpr uy
  haveₛ aa := next.fixed_tuple_l via [edge.target, edge.hull.closed, inj.1]
  have test : M.mem a u ↔ M.mem a y := by
    transferₛ via next.delta using [aa,uy] reading Formula.satisfies_mem_iff
  refine (edge.trace n nw a old x xx).trans (and_congr Iff.rfl ⟨?_,?_⟩)
  · rintro ⟨v,xv,av⟩
    exact ⟨y,xy,test.mp (edge.map.inject.1.1.2 _ _ _ xv xu ▸ av)⟩
  · rintro ⟨v,xv,av⟩
    exact ⟨u,xu,test.mpr ((fn0_function_l k comp.1).1.2 _ _ _ xv xy ▸ av)⟩

theoremₛ Eg_edge_d.fork_l (hw : M.IsOmega ω)
    (other : Eg_edge_d k ω X W j' d' L' F') (last : Ra_delta_map_d k W Y f')
    (comp' : Cp0_d X W Y j' f' g)
    (fix : ∀ i, M.mem i d ∨ i = d → Rd_entry_d i i f)
    (fix' : ∀ i, M.mem i d' ∨ i = d' → Rd_entry_d i i f')
    (sub : M.MemberSubset χ L) (sub' : M.MemberSubset χ L')
    (stable : ∀ i, M.mem i χ → Rd_entry_d i i f ∧ Rd_entry_d i i f') :
    d = d' ∧ ∀ n, M.mem n ω → ∀ a, Co_inj0_d n χ a → ∀ x, M.mem x X →
      (Eg_hit_d F a x ↔ Eg_hit_d F' a x) := by
  obtain_dep ⟨_,cg⟩ := fillₛ edge.critical_factor_l via []
  obtain_dep ⟨_,cg'⟩ := fillₛ other.critical_factor_l via []
  obtain rfl := cg.unique_point_l k comp.1 cg'
  have left := edge.trace_factor_l Z next comp hw sub (fun _ h => (stable _ h).1)
  have right := other.trace_factor_l Z last comp' hw sub' (fun _ h => (stable _ h).2)
  exact ⟨rfl,fun n hn a ha x hx => (left n hn a ha x hx).trans (right n hn a ha x hx).symm⟩

end YesMetaZFC.SetTheory.LargeCardinal

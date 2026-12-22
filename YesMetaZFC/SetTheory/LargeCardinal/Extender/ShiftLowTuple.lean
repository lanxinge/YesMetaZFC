import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftSeed

/-! # 固定支撑的移位像含有所有低常值元组

把低元组 b 送入 π 取得支撑 a。单点集 {b} 在 a 处为正，
故支撑投影在大集上正好取到 b。无需先把两个商坍塌。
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
variable {F₀ σ₀ L₀ D₁ j₁ σ₁ J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

theoremₛ Eg_trace_d.tuple_l (hw : M.IsOmega ω) (src : Eg_source_d ω d V)
    (map : Ra_delta_map_d k V W π) (dz : Rd_entry_d d ζ π)
    (trace : Eg_trace_d ω d ζ V π F) (nw : M.mem n ω) (hb : Co_inj0_d n d b) :
    ∃ a, Co_inj0_d n ζ a ∧ Ew_big_d ω d ζ F (fun e => Cp0_d n ζ d a e b) := by
  obtain_dep ⟨D,dv,sp⟩ := src.space n nw
  have bv := src.transitive _ dv _ ((sp b).mpr hb.1)
  obtain_dep ⟨a,_,ba⟩ := map.inject.1.2.2 b bv
  have nn := map.natural_l Z hw src.transitive nw
    (src.closed.naturals_l Z hw (map.inject.1.input_mem_of_pairMember dz) n nw)
  have ha : Co_inj0_d n ζ a := by
    transferₛ from hb via map.delta using [nn,dz,ba,co_inj0_delta_l] reading co_inj0_sat_l
  obtain_dep ⟨P,pv,one⟩ := src.closed.exists_l k .pair bv bv bv
  obtain_dep ⟨Q,_,pq⟩ := map.inject.1.2.2 P pv
  have bp := (one b).mpr (.inl rfl)
  have aq : M.mem a Q := by
    transferₛ from bp via map.delta using [ba,pq] reading Formula.satisfies_mem_iff
  have eq u (up : M.mem u P) : u = b := ((one u).mp up).elim id id
  obtain_dep ⟨U,au,pu⟩ := (trace n nw a ha P pv).mpr ⟨fun u up => (eq u up).symm ▸ hb.1,Q,pq,aq⟩
  exact ⟨a,ha,n,a,U,P,nw,ha,au,pu,fun _ _ u cu up => eq u up ▸ cu⟩

theoremₛ Ew_motion_d.projection_l (hw : M.IsOmega ω) (src : Eg_source_d ω d X)
    (map : Ra_delta_map_d k X Y π) (dd : Rd_entry_d d d' π)
    (inj : Co_inj0_d ζ ζ s) (fixed : ∀ i, M.mem i ζ → Rd_entry_d i i s)
    (raw : Ew_raw_d ω d ζ X F G R) (motion : Ew_motion_d ζ ζ d' π s G G' L)
    (nw : M.mem n ω) (ha : Co_inj0_d n ζ a) :
    ∃ p q, Rd_entry_d p q L ∧ ∀ e t, Cp0_d n ζ d' a e t → Ew_value_d d' ζ q e t := by
  have same : Cp0_d n ζ ζ a s a := by
    refine ⟨ha.1,fun i ni => ?_⟩
    chaseₛ [ha.1.2]
  obtain_dep ⟨p,q,pq,_,read⟩ := motion.projections_l Z hw src map dd (fun _ h => h) inj raw nw ha same
  exact ⟨p,q,pq,read⟩

end YesMetaZFC.SetTheory.LargeCardinal

import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedHull

/-! # 生成表示沿因子图传递

在 X → U → Y 的分解中，原来表示 y 的函数 f 提到 U，支撑保持原样。
函数正好以指定的有限幂为域是双向的，逆向用于把上方名字取回。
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

variable (hw : M.IsOmega ω) (src : Eg_source_d ω d X)
    (map : Ra_delta_map_d k X U j) (dd : Rd_entry_d d d' j)
    (tu : M.TransitiveSet U)
include hw src map dd tu

theoremₛ Eg_source_d.function_iff_l (nw : M.mem n ω) (fg : Rd_entry_d f g j) :
    Ep_fun_d d X n f ↔ Ep_fun_d d' U n g := by
  obtain_dep ⟨D,E,_,sp,de,sq⟩ := src.spaces_l Z hw map dd nw
  have fx := map.inject.1.input_mem_of_pairMember fg
  obtain_dep ⟨R,rx,ran⟩ := src.closed.exists_l k .range fx fx fx
  obtain_dep ⟨T,tt,rt⟩ := map.inject.1.2.2 R rx
  have out : Rd_fun_d .range g g g T := by
    transferₛ from ran via map.delta using [fg,fg,fg,rt,k,rd_graph_delta_l,rd_graph_closed_l] reading rd_graph_sat_l
  have fn : Fn0_d D R f ↔ Fn0_d E T g := by
    transferₛ via map.delta using [de,rt,fg,fn0_delta_l] reading fn0_sat_l
  constructor
  · intro h
    have low := (h.at_l Z.1 sp).retarget_l (C := R) (fun u v uv => (ran v).mpr ⟨u,uv⟩)
    exact ⟨E,sq,(fn.mp low).mono_target_l (tu _ tt)⟩
  · intro h
    have high := (h.at_l Z.1 sq).retarget_l (C := T) (fun u v uv => (out v).mpr ⟨u,uv⟩)
    exact ⟨D,sp,(fn.mpr high).mono_target_l (src.transitive _ rx)⟩

omit tu in
theoremₛ Eg_hull_d.factor_l (dst : Eg_source_d ω d' U) (ty : M.TransitiveSet Y)
    (next : Ra_delta_map_d k U Y g) (step : Rd_entry_d d' ζ g)
    (comp : ∀ x y, Rd_entry_d x y π ↔ ∃ u, Rd_entry_d x u j ∧ Rd_entry_d u y g)
    (old : Eg_hull_d ω X π d χ Y) : Eg_hull_d ω U g d' χ Y := by
  refine ⟨fun y => ⟨fun yy => ?_,fun val => val.mem_l Z hw dst next step ty⟩,
    old.closed,fun _ _ h => next.inject.1.output_mem_of_pairMember h,old.low⟩
  obtain_dep ⟨n,nw,a,inj,f,_,fn,v,fv,ay⟩ := (old.read y).mp yy
  obtain_dep ⟨u,fu,uv⟩ := (comp f v).mp fv
  exact ⟨n,nw,a,inj,u,map.inject.1.output_mem_of_pairMember fu,(src.function_iff_l Z hw map dd dst.transitive nw fu).mp fn,
    v,uv,ay⟩

end YesMetaZFC.SetTheory.LargeCardinal

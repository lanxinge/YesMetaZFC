import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftApplication
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftLowTuple
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedFactor

/-! # 由生成表示推出上方移位在等价类上满射

对任意目标名字 [a,f]，先写 f = π(h)(b)。取 h 的常值代表和
表示 b 的低支撑投影，求值一次得到常值 f，再对 a 的投影求值。
即使两组支撑有重合，这两次有界求值仍在同一移位像中完成。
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

def Ew_onto_d (ω d ζ F G L : M.Domain) : Prop :=
  ∀ p, M.mem p G → ∃ u v, Rd_entry_d u v L ∧ Ew_cmp_d true ω d ζ F v p

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (base : Ew_source_d k ω d ζ X F) (map : Ra_delta_map_d k X Y π)
    (dd : Rd_entry_d d d' π) (ty : M.TransitiveSet Y) (inj : Co_inj0_d ζ ζ s)
    (fixed : ∀ i, M.mem i ζ → Rd_entry_d i i s) (push : Ew_push_d ω ζ ζ F F' π s)
    (raw : Ew_raw_d ω d ζ X F G R) (out : Ew_raw_d ω d' ζ Y F' G' R')
    (target : Ew_source_d k ω d' ζ Y F') (motion : Ew_motion_d ζ ζ d' π s G G' L)
include hw ob lx base map dd ty inj fixed push raw out target motion
variable (hull : Eg_hull_d ω X π d d' Y) (low : Eg_source_d ω d' V)
    (donor : Ra_delta_map_d k V W g) (dz : Rd_entry_d d' ζ g) (trace : Eg_trace_d ω d' ζ V g F')
include hull low donor dz trace

theoremₛ Ew_motion_d.coefficient_l (fy : M.mem f Y) :
    ∃ p q, Rd_entry_d p q L ∧ Ew_big_d ω d' ζ F' (fun e => Ew_value_d d' ζ q e f) := by
  have dx := map.inject.1.input_mem_of_pairMember dd
  have src := ja_generated_source_l Z hw ob lx dx
  obtain_dep ⟨m,mw,b,hb,h,hx,fn,v,hv,bf⟩ := (hull.read f).mp fy
  obtain_dep ⟨_,_,vf⟩ := (src.function_iff_l Z hw map dd ty mw hv).mp fn
  obtain_dep ⟨r,nr,cr⟩ := src.constant_l Z hw ζ hx
  obtain_dep ⟨r',rg,rr⟩ := motion.1.2.1 r ((raw.node r).mpr nr)
  have cv := cr.move_l Z hw src base.nonempty map dd (fun _ h => h) nr (motion.2 rr) hv
  obtain_dep ⟨a,ha,one⟩ := trace.tuple_l Z hw low donor dz mw hb
  obtain_dep ⟨z,z',zz,projection⟩ := motion.projection_l Z hw src map dd inj fixed raw mw ha
  have nz := (out.node _).mp (motion.1.bound_l zz).2
  have nv := (out.node _).mp rg
  obtain_dep ⟨p,q,pq,row⟩ := motion.apply_l Z hw ob lx base map dd (fun _ h => h) inj push raw out target
    zz rr (one.mono_l (by
      intro e fe ct x u zx ru
      obtain rfl := nz.unique_l k fe (projection e b ct) zx
      obtain rfl := nv.unique_l k fe (cv e fe) ru
      exact ⟨f,bf⟩))
  have nq := (out.node _).mp (motion.1.bound_l pq).2
  refine ⟨p,q,pq,(one.and_l Z target hw row).mono_l fun e fe h => ?_⟩
  obtain_dep ⟨y,_,qy,_⟩ := nq.value_l k fe
  have by' := h.2 b v y (projection e b h.1) (cv e fe) qy
  exact (fn0_function_l k vf).1.2 b y f by' bf ▸ qy

theoremₛ Ew_motion_d.onto_l : Ew_onto_d ω d' ζ F' G' L := by
  intro p pg
  have src := ja_generated_source_l Z hw ob lx (map.inject.1.input_mem_of_pairMember dd)
  obtain_dep ⟨n,a,f,tag,nw,ha,fy,D,sp,fn⟩ := (out.node p).mp pg
  obtain_dep ⟨r,r',rr,big⟩ := motion.coefficient_l Z hw ob lx base map dd ty inj fixed push raw out target
    hull low donor dz trace fy
  obtain_dep ⟨z,z',zz,projection⟩ := motion.projection_l Z hw src map dd inj fixed raw nw ha
  have nz := (out.node _).mp (motion.1.bound_l zz).2
  have nr := (out.node _).mp (motion.1.bound_l rr).2
  obtain_dep ⟨u,v,uv,row⟩ := motion.apply_l Z hw ob lx base map dd (fun _ h => h) inj push raw out target
    zz rr (big.mono_l (by
      intro e fe rf x t zx rt
      obtain_dep ⟨b,ct⟩ := cp0_exists_l k ha.1 fe
      obtain rfl := nz.unique_l k fe (projection e b ct) zx
      obtain rfl := nr.unique_l k fe rf rt
      exact (fn.2.1 b ((sp b).mpr ct.1)).imp fun _ h => h.2))
  refine ⟨u,v,uv,(ew_cmp_iff_l true).mpr ((big.and_l Z target hw row).mono_l ?_)⟩
  intro e fe ok x y vx py
  obtain_dep ⟨b,ct,by'⟩ := (Ew_value_d.read_l tag).mp py
  have bx := ok.2 b f x (projection e b ct) ok.1 vx
  exact (fn0_function_l k fn).1.2 _ _ _ bx by'

end YesMetaZFC.SetTheory.LargeCardinal

import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportRestriction

/-! # 支撑本身就是恒等名字的值

恒等函数属于低层。因低层限制图已经识别，支撑 a 上的恒等名字
在全商中恰好坍塌到 a。此处尚未使用 j(d)=ζ，也不需要临界点条件。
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

set_predicate Ew_identity_d / ew_identity_m (D f) in M :=
  ⟪∀ t ∈ D, rd_entry0_sat_l(t,t,f)⟫

theoremₛ ew_identity_delta_l {l} (D f : Term l) : (ew_identity_m D f).IsDelta0 :=
  .forallMem _ (rd_entry0_delta_l ..)

include Z in
theoremₛ Eg_source_d.identity_l (src : Eg_source_d ω d V) (nw : M.mem n ω)
    (dv : M.mem D V) (sp : Ep_space_d d n D) :
    ∃ f, M.mem f V ∧ Fn0_d D D f ∧ Ew_identity_d D f := by
  let φ : Delta0BinarySchema 0 := {
    code := closedₛ Formula.extensionalEq (.bound 1) .newest
    delta0 := deltaₛ .atom .. }
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => V⟩
  have read x y : φ.denote ρ x y ↔ x = y := readₛ Formula.satisfies_extensionalEq_iff_eq Z.1 ..
  obtain_dep ⟨f,fv,fn,hit⟩ := src.uniform_l Z nw sp dv φ ρ (fun i => i.elim0)
    fun t td => ⟨t,td,(read t t).mpr rfl⟩
  have id : Ew_identity_d D f := by
    intro t td
    chaseₛ
  exact ⟨f,fv,fn,id⟩

def Ew_seeds_d (ω d ζ J : M.Domain) : Prop :=
  ∀ {n a}, M.mem n ω → Co_inj0_d n ζ a →
    ∃ p, Rd_entry_d p a J ∧ ∀ e, Fn0_d ζ d e → ∀ t, Ew_value_d d ζ p e t ↔ Cp0_d n ζ d a e t

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal b) (lv : InnerModel.Ja_value_d P b V)
    (agree : Ra_agree_d d V X) (oa : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (base : Ew_source_d k ω d ζ X F) (raw : Ew_raw_d ω d ζ X F G R) (col : Wc_map_d G R Y J)
include hw ob lv agree oa lx base raw col
variable (map : Ra_delta_map_d k V W π) (dz : Rd_entry_d d ζ π)
    (old : Ew_source_d k ω d ζ V F) (trace : Eg_trace_d ω d ζ V π F)
include map dz old trace

theoremₛ Ew_raw_d.seeds_l : Ew_seeds_d ω d ζ J := by
  intro n a nw inj
  have src := ja_generated_source_l Z hw ob lv agree.index
  obtain_dep ⟨D,E,dv,sp,de,sq⟩ := src.spaces_l Z hw map dz nw
  obtain_dep ⟨f,fv,fn,id⟩ := src.identity_l Z nw dv sp
  obtain_dep ⟨g,_,fg⟩ := map.inject.1.2.2 f fv
  have lift : Ew_identity_d E g := by
    transferₛ from id via map.delta using [de,fg,ew_identity_delta_l] reading ew_identity_sat_l
  obtain_dep ⟨p,pt⟩ := pc_triple_exists_l k n a f
  have name : Eg_name_d ω V d ζ V n a f :=
    ⟨nw,inj,fv,D,sp,fn.mono_target_l (src.transitive _ dv)⟩
  have np : Ew_node_d ω d ζ V p := ⟨n,a,f,pt,name⟩
  have pa := (raw.low_l Z hw ob lv agree oa lx base col map dz old trace (x := a) np).mpr
    ⟨n,a,f,pt,name,g,fg,lift a ((sq a).mpr inj.1)⟩
  refine ⟨p,pa,fun e _ t => (Ew_value_d.read_l pt).trans ⟨?_,fun ct =>
    ⟨t,ct,id t ((sp t).mpr ct.1)⟩⟩⟩
  rintro ⟨u,cu,ut⟩
  exact (fn0_function_l k fn).1.2 u u t (id u ((sp u).mpr cu.1)) ut ▸ cu

end YesMetaZFC.SetTheory.LargeCardinal

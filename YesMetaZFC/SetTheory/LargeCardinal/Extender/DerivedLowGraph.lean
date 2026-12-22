import YesMetaZFC.SetTheory.LargeCardinal.Extender.SuccessorContinuity
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageNumbering

/-! # 整个低层的像由其中各集合的像覆盖

取目标低层中的一个有限支撑值。只保留源代表取值于低层的部分，
其图及值域都在低层内。转移这部分图的有界判据，即可将该值放入值域的像。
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

private set_predicate Eg_retain_d / eg_retain_m (D V f Q) in M :=
  ⟪∀ x ∈ D, ∀ y ∈ V, rd_entry0_sat_l(x,y,f) → rd_entry0_sat_l(x,y,Q)⟫

private theoremₛ eg_retain_delta_l {m} (D V f Q : Term m) : (eg_retain_m D V f Q).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))

theoremₛ Eg_hull_d.low_image_l (hw : M.IsOmega ω) (ld : M.IsLimitOrdinal d)
    (lb : M.IsLimitOrdinal b) (lv : InnerModel.Ja_value_d A b V) (ht : Ra_height_d b V)
    (db : M.mem d b) (num : Ra_local_size_d d b V) (cut : Ra_power_cut_d A b V d β X)
    (ty : M.TransitiveSet Y) (emb : Ra_delta_map_d k X Y j) (dz : Rd_entry_d d ζ j)
    (hull : Eg_hull_d ω X j d ζ Y) (vv : Rd_entry_d V V' j) :
    Ra_image_union_d j V V' := by
  have inc := ja_value_mono_l K cut.above lv cut.level
  have dv := ((ht d).mp db).1
  have src := ja_generated_source_l Z hw cut.ordinal cut.level (inc _ dv)
  have low := ja_generated_source_l Z hw lb.1 lv dv
  have tr := ja_value_trans_l K lv
  have tv : M.TransitiveSet V' := by
    transferₛ from tr via emb.delta using [vv] reading Formula.satisfies_isTransitive_iff
  intro y
  constructor
  · intro yv
    have yy := ty V' (emb.inject.1.output_mem_of_pairMember vv) y yv
    obtain_dep ⟨n,nw,a,inj,f,fx,fn,g,fg,ay⟩ := (hull.read y).mp yy
    obtain_dep ⟨D,dv',sp⟩ := low.space n nw
    obtain_dep ⟨D',_,dd⟩ := emb.inject.1.2.2 D (inc _ dv')
    have sp' := src.space_l Z hw emb dz nw sp dd
    obtain_dep ⟨Q,qv,_,law⟩ := cut.low_graph_l Z hw ld lb lv ht db num dv' fx (fn.at_l Z.1 sp)
    obtain_dep ⟨T,tt,ran⟩ := low.closed.exists_l k .range qv qv qv
    obtain_dep ⟨Q',_,qq⟩ := emb.inject.1.2.2 Q (inc _ qv)
    obtain_dep ⟨U,_,tu⟩ := emb.inject.1.2.2 T (inc _ tt)
    have keep : Eg_retain_d D V f Q := fun x _ v h e => (law x v).mpr ⟨e,h⟩
    have im : Eg_retain_d D' V' g Q' := by
      transferₛ from keep via emb.delta using [dd,vv,fg,qq,eg_retain_delta_l] reading eg_retain_sat_l
    have out : Rd_fun_d .range Q' Q' Q' U := by
      transferₛ from ran via emb.delta using [qq,qq,qq,tu,k,rd_graph_delta_l,rd_graph_closed_l] reading rd_graph_sat_l
    exact ⟨T,tt,U,tu,(out y).mpr ⟨a,im a ((sp' a).mpr inj.1) y yv ay⟩⟩
  · rintro ⟨T,tt,U,tu,yu⟩
    have uv : M.mem U V' := by
      transferₛ from tt via emb.delta using [tu,vv] reading Formula.satisfies_mem_iff
    exact tv U uv y yu

end YesMetaZFC.SetTheory.LargeCardinal

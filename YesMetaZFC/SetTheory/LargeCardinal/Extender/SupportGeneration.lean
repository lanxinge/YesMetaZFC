import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportSeed

/-! # 由原始商恢复生成壳及全部测度测试

在目标中用 j(f) 作用于恒等名字的值，就得到代表 ⟨n,a,f⟩ 的坍塌值。
对源内任一集合 T，在恒等名字上读出 a ∈ j(T)，恰好是支撑分量的判断。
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

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (dx : M.mem d X) (base : Ew_source_d k ω d ζ X F)
include hw ob lx dx base
variable (raw : Ew_raw_d ω d ζ X F G R) (col : Wc_map_d G R Y J)
include raw col
variable (diag : Ew_diag_d d ζ J j)
include diag
variable (emb : Ra_delta_map_d k X Y j) (seed : Ew_seeds_d ω d ζ J)
include emb seed

theoremₛ Ew_raw_d.trace_l : Eg_trace_d ω d ζ X j F := by
  have src := ja_generated_source_l Z hw ob lx dx
  intro n nw a inj T tx
  obtain_dep ⟨D,dd,sp⟩ := src.space n nw
  obtain_dep ⟨p,pa,val⟩ := seed nw inj
  obtain_dep ⟨U,_,tu⟩ := emb.inject.1.2.2 T tx
  have read (ar : Eg_arity_d d n T) : Eg_hit_d F a T ↔ M.mem a U := by
    rw [base.cylinder_l Z hw src.closed nw inj dd sp tx (fun s h => (sp s).mpr (ar s h)),
      raw.test_l Z hw ob lx dx base col diag pa tu]
    exact ⟨fun g => g.mono_l fun e fe yes t pt => yes t ((val e fe t).mp pt),
      fun g => g.mono_l fun e fe yes t ct => yes t ((val e fe t).mpr ct)⟩
  constructor
  · intro hit
    obtain_dep ⟨B,ab,tb⟩ := hit
    have ar : Eg_arity_d d n T := fun t h =>
      (sp t).mp ((base.measures.at_l Z.1 ab inj.1 sp).base.bounds _ tb t h)
    exact ⟨ar,U,tu,(read ar).mp ⟨B,ab,tb⟩⟩
  · rintro ⟨ar,E,te,ae⟩
    exact (read ar).mpr (emb.inject.1.1.2 T E U te tu ▸ ae)

theoremₛ Ew_raw_d.generate_l (co : Ra_cofinal_d Y j) : Eg_hull_d ω X j d ζ Y := by
  have src := ja_generated_source_l Z hw ob lx dx
  obtain_dep ⟨d',_,dd⟩ := emb.inject.1.2.2 d dx
  obtain_dep ⟨B,_,fin⟩ := emb.trace_l Z col.transitive A
  have cl := emb.closed_l Z ob lx col.transitive co (ja_value_closed_l K ob lx) fin
  refine ⟨fun y => ⟨?_,fun rep => rep.mem_l Z hw src emb dd col.transitive⟩,cl.1,
    fun _ _ h => emb.inject.1.output_mem_of_pairMember h,?_⟩
  · intro yy
    obtain_dep ⟨q,qg,qy⟩ := col.onto y yy
    obtain_dep ⟨n,a,f,tag,nw,inj,fx,fn⟩ := (raw.node q).mp qg
    obtain_dep ⟨p,pa,val⟩ := seed nw inj
    obtain_dep ⟨g,_,fg⟩ := emb.inject.1.2.2 f fx
    refine ⟨n,nw,a,inj,f,fx,fn,g,fg,raw.apply_l Z hw ob lx dx base col diag pa qy fg (base.all_l Z hw ?_)⟩
    intro e fe t x pt qx
    obtain_dep ⟨u,cu,ux⟩ := (Ew_value_d.read_l tag).mp qx
    exact cp0_unique_l Z.1 inj.1 fe cu ((val e fe t).mp pt) ▸ ux
  · intro i iz
    obtain_dep ⟨z,zero,zw⟩ := hw.1.1
    obtain_dep ⟨n,step,nw⟩ := hw.1.2 z zw
    obtain_dep ⟨a,inj,zi⟩ := eg_single_support_l Z (show Num_d 0 z from zero) step iz
    obtain_dep ⟨p,pa,_⟩ := seed nw inj
    exact (rd_entry_transitive_l col.transitive (col.function.bound_l pa).2 zi).2

end YesMetaZFC.SetTheory.LargeCardinal

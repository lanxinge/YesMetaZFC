import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCountableEnumeration
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedSingleton

/-! # 捕获一族枚举就能还原所有单点名字

枚举只需分别是嵌入的像。把枚举的值域同时拉回，便可在下层读出满射。
整族不需要有原像。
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

variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (map : Ra_delta_map_d k X Y j) (dz : Rd_entry_d d ζ j)
include hw oa lx map dz

theoremₛ eg_image_name_l (fh : Rd_entry_d f h j) (fn : Fn0_d ζ Y h) (it : Rd_entry_d i y h) :
    (∃ U V, Rd_entry_d U V j ∧ M.mem y V) ∧ Eg_span_d ω X j d ζ y := by
  have src := ja_generated_source_l Z hw oa lx (map.inject.1.input_mem_of_pairMember dz)
  have fx := map.inject.1.input_mem_of_pairMember fh
  obtain_dep ⟨U,ux,ran⟩ := src.closed.exists_l k .range fx fx fx
  obtain_dep ⟨V,_,uv⟩ := map.inject.1.2.2 U ux
  have image : Rd_fun_d .range h h h V := by
    transferₛ from ran via map.delta using [fh,fh,fh,uv,k,rd_graph_delta_l,rd_graph_closed_l] reading rd_graph_sat_l
  have yv := (image y).mpr ⟨i,it⟩
  have target : Fn0_d ζ V h := fn.retarget_l (fun i z iz => (image z).mpr ⟨i,iz⟩)
  have ff : Fn0_d d U f := by
    transferₛ from target via map.delta using [dz,uv,fh,fn0_delta_l] reading fn0_sat_l
  obtain_dep ⟨n,a,g,⟨nw,inj,gx,D,sp,gg⟩,val⟩ :=
    eg_single_names_l Z hw src map dz uv fx ff (fun x xu => (ran x).mp xu) yv
  exact ⟨⟨U,V,uv,yv⟩,n,nw,a,inj,g,gx,⟨D,sp,gg.mono_target_l (src.transitive U ux)⟩,val⟩

theoremₛ eg_cover_l (ty : M.TransitiveSet Y) (cy : Rd_closed_d Y)
    (cover : Ra_countable_cover_d k ω ζ Y T)
    (hit : ∀ h, M.mem h T → ∃ f, Rd_entry_d f h j) :
    Ra_cofinal_d Y j ∧ Eg_hull_d ω X j d ζ Y := by
  have src := ja_generated_source_l Z hw oa lx (map.inject.1.input_mem_of_pairMember dz)
  have point y (hy : M.mem y Y) : (∃ U V, Rd_entry_d U V j ∧ M.mem y V) ∧ Eg_span_d ω X j d ζ y := by
    obtain_dep ⟨h,ht,i,iy⟩ := cover.cover _ hy
    obtain_dep ⟨f,fh⟩ := hit h ht
    exact eg_image_name_l Z hw oa lx map dz fh (cover.row _ ht).2 iy
  exact ⟨fun y hy => (point y hy).1,fun y => ⟨fun hy => (point y hy).2,
    fun val => val.mem_l Z hw src map dz ty⟩,cy,fun _ _ h => map.inject.1.output_mem_of_pairMember h,
    ty _ (map.inject.1.output_mem_of_pairMember dz)⟩

end YesMetaZFC.SetTheory.LargeCardinal

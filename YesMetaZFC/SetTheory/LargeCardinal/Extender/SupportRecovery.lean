import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportLowCollapse
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftDiagonal

/-! # 从生成表示还原零次商及其原图

从嵌入 j 直接导出测度。若每个目标点都在 j 的一个函数像上由支撑求出，
则商的传递坍塌就是这个指定目标，常值图也恰为 j。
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

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (map : Ra_delta_map_d k X Y j) (dz : Rd_entry_d d ζ j)
    (ty : M.TransitiveSet Y) (hull : Eg_hull_d ω X j d ζ Y)
include hw ob lx map dz ty hull

omit dz in
/-- 支撑只需包含在 d 的像内，指定的目标由这些支撑生成即可。 -/
theoremₛ Ew_raw_d.recover_l (dd : Rd_entry_d d δ j) (sub : M.MemberSubset ζ δ)
    (base : Ew_source_d k ω d ζ X F)
    (trace : Eg_trace_d ω d ζ X j F) (raw : Ew_raw_d ω d ζ X X F G R) :
    ∃ J, Wc_map_d G R Y J ∧ Ew_diag_d d ζ J j ∧
      ∀ p x, Rd_entry_d p x J ↔ Eg_denote_d ω X j d ζ X p x := by
  haveₛ src := ja_generated_source_l via [map.inject.1.input_mem_of_pairMember dd]
  have inside p x (val : Eg_denote_d ω X j d ζ X p x) : M.mem x Y := by
    haveₛ⟨n,a,f,_,⟨nw,inj,fx,fn⟩,hit⟩ := val
    exact (hull.read x).mpr ⟨n,nw,a,inj,f,fx,fn,hit⟩
  have cover x (xy : M.mem x Y) : ∃ p, Eg_denote_d ω X j d ζ X p x := by
    haveₛ⟨n,nw,a,inj,f,fx,fn,hit⟩ := (hull.read x).mp xy
    haveₛ⟨p,tag⟩ := pc_triple_exists_l k n a f
    exact ⟨p,n,a,f,tag,⟨nw,inj,fx,fn⟩,hit⟩
  haveₛ⟨J,col,read⟩ := raw.present_l via []
  refine ⟨J,col,?_,read⟩
  intro x y xy
  haveₛ⟨p,⟨n,a,f,tag,name⟩,px⟩ := src.constant_l Z hw ζ (map.inject.1.input_mem_of_pairMember xy)
  haveₛ⟨u,_,fu⟩ := map.inject.1.2.2 f name.2.2.1
  exact ⟨p,(read _ _).mpr ⟨n,a,f,tag,name,u,fu,
    px.image_l Z hw src base.nonempty map dd tag name.1 name.2.1 fu xy (name.2.1.1.mono_target_l sub)⟩,px⟩

theoremₛ Eg_hull_d.recover_l (ne : ∃ x, M.mem x d) :
    ∃ S F G R J, Fseq_space_d I ω ζ S ∧ Es_family_d I j d ζ S F ∧
      Ew_source_d k ω d ζ X F ∧ Ew_raw_d ω d ζ X X F G R ∧
      Wc_map_d G R Y J ∧ Ew_diag_d d ζ J j ∧
      ∀ p x, Rd_entry_d p x J ↔ Eg_denote_d ω X j d ζ X p x := by
  haveₛ⟨S,seq⟩ := ZF.fseq_space_exists_l I Z hw ζ
  haveₛ⟨F,fam⟩ := es_family_exists_l I Z hw seq j d
  have base := fam.direct_l Z hw ob lx ne map dz seq (fun _ h => h)
  haveₛ⟨G,R,raw⟩ := ew_raw_l Z hw d ζ X X F
  haveₛ⟨J,proof⟩ := raw.recover_l Z hw ob lx map ty hull dz (fun _ h => h) base (fam.trace_l Z seq X)
  exact ⟨S,F,G,R,J,seq,fam,base,raw,proof⟩

end YesMetaZFC.SetTheory.LargeCardinal

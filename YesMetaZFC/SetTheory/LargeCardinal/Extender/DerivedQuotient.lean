import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportGeneration

/-! # 从共同低层导出零次长商

不要求给定源 X 上的嵌入。由低层嵌入 π 和两层的幂集一致性，
同时构造测度族、全部名字和原始关系。关系良基恰好给出传递商；
低层等于全层时由 π 本身保证良基。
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

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal b) (lv : InnerModel.Ja_value_d P b V)
    (agree : Ra_agree_d d V X) (oa : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (map : Ra_delta_map_d k V W π) (dz : Rd_entry_d d ζ π) (ne : ∃ x, M.mem x d)
include hw ob lv agree oa lx map dz ne

theoremₛ Ew_raw_d.derived_l (seq : Fseq_space_d I ω ζ S) (fam : Es_family_d I π d ζ S F)
    (raw : Ew_raw_d ω d ζ X F G R) (col : Wc_map_d G R Y J) :
    ∃ j, Ew_diag_d d ζ J j ∧ Ra_delta_map_d k X Y j ∧ Ra_cofinal_d Y j ∧
      Eg_hull_d ω X j d ζ Y ∧ Eg_trace_d ω d ζ X j F ∧ Rd_entry_d d ζ j ∧
      ∀ x, M.mem x V → ∀ y, Rd_entry_d x y j ↔ Rd_entry_d x y π := by
  have dx := agree.sub _ agree.index
  have src := ja_generated_source_l Z hw oa lx dx
  have same : Ra_agree_d d V V := ⟨agree.index,fun _ h => h,agree.small,fun _ h _ => h⟩
  have old := fam.supports_l Z hw ob lv ne same (ja_value_closed_l K ob lv).1 map dz seq
  have base := fam.supports_l Z hw ob lv ne agree src.closed map dz seq
  have trace := fam.trace_l Z seq V
  have seed : Ew_seeds_d ω d ζ J := raw.seeds_l Z hw ob lv agree oa lx base col map dz old trace
  obtain_dep ⟨j,diag,emb,co⟩ := raw.embedding_l Z hw oa lx dx base col
  have first := raw.trace_l Z hw oa lx dx base col diag emb seed
  have hull := raw.generate_l Z hw oa lx dx base col diag emb seed co
  obtain_dep ⟨t,_,dt⟩ := emb.inject.1.2.2 d dx
  have low := hull.agreement_l Z hw ob lv agree src emb dt map dz first trace col.transitive
  exact ⟨j,diag,emb,co,hull,first,(low d agree.index ζ).mpr dz,low⟩

theoremₛ eg_derived_quotient_l :
    ∃ S F G R, Fseq_space_d I ω ζ S ∧ Es_family_d I π d ζ S F ∧
      Ew_source_d k ω d ζ X F ∧ En_source_d ω d ζ X F ∧ Ew_raw_d ω d ζ X F G R ∧
      (Wf_rel_d G R ↔ ∃ Y J j, Wc_map_d G R Y J ∧ Ew_diag_d d ζ J j ∧
        Ra_delta_map_d k X Y j ∧ Ra_cofinal_d Y j ∧ Eg_hull_d ω X j d ζ Y ∧
        Eg_trace_d ω d ζ X j F ∧ Rd_entry_d d ζ j ∧
        ∀ x, M.mem x V → ∀ y, Rd_entry_d x y j ↔ Rd_entry_d x y π) := by
  have cl := (ja_value_closed_l K oa lx).1
  obtain_dep ⟨S,F,seq,fam,_,_,normal,_⟩ := eg_derived_family_l Z hw ob lv agree cl map dz
  obtain_dep ⟨G,R,raw⟩ := ew_raw_l Z hw d ζ X F
  refine ⟨S,F,G,R,seq,fam,fam.supports_l Z hw ob lv ne agree cl map dz seq,normal,raw,?_,
    fun ⟨_,_,_,col,_⟩ => col.well_founded_l k⟩
  intro wf
  obtain_dep ⟨Y,J,col⟩ := wc_map_exists_l Z wf
  obtain_dep ⟨j,chart⟩ := raw.derived_l Z hw ob lv agree oa lx map dz ne seq fam col
  exact ⟨Y,J,j,col,chart⟩

omit agree oa lx in
theoremₛ eg_derived_low_l (small : Ra_enumerable_d d V)
    (seq : Fseq_space_d I ω ζ S) (fam : Es_family_d I π d ζ S F) :
    ∃ G R U J, Ew_source_d k ω d ζ V F ∧ Ew_raw_d ω d ζ V F G R ∧ Wf_rel_d G R ∧ Wc_map_d G R U J ∧
      Ra_image_union_d π V U ∧ Ew_diag_d d ζ J π ∧ Ra_delta_map_d k V U π ∧
      Ra_cofinal_d U π ∧ Eg_hull_d ω V π d ζ U ∧ Eg_trace_d ω d ζ V π F := by
  have same : Ra_agree_d d V V := ⟨map.inject.1.input_mem_of_pairMember dz,fun _ h => h,small,fun _ h _ => h⟩
  have base := fam.supports_l Z hw ob lv ne same (ja_value_closed_l K ob lv).1 map dz seq
  obtain_dep ⟨G,R,raw⟩ := ew_raw_l Z hw d ζ V F
  obtain_dep ⟨U,J,low,col,_⟩ := raw.interpret_l Z hw ob lv map dz small base (fam.trace_l Z seq V)
  obtain_dep ⟨j,diag,emb,co,hull,trace,_,eq⟩ := raw.derived_l Z hw ob lv same ob lv map dz ne seq fam col
  have jp : j = π := by
    apply (fn0_of_function_l k emb.inject.1).ext_l Z.1 (fn0_of_function_l k map.inject.1)
    intro x xv
    obtain_dep ⟨y,_,xy⟩ := emb.inject.1.2.2 x xv
    exact ⟨y,xy,(eq x xv y).mp xy⟩
  subst j
  exact ⟨G,R,U,J,base,raw,col.well_founded_l k,col,low,diag,emb,co,hull,trace⟩

end YesMetaZFC.SetTheory.LargeCardinal

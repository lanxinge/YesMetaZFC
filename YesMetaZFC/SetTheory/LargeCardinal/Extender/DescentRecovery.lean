import YesMetaZFC.SetTheory.LargeCardinal.Extender.DescentExtension
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedFactor

/-! # 早站低图的零次长商恢复整个原作用段

低图 g 从 V₀ 到 V，延拓图 σ 从 X₀ 到 X。
在 X₀ 中以 d₀ 的有限幂为域的测试已在 V₀ 中。
因而恢复 X 所用的测度只由早站的 g 决定。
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

theoremₛ Es_family_d.lift_trace_l (hw : M.IsOmega ω) (ob : M.IsOrdinal b)
    (lv : InnerModel.Ja_value_d P b V) (agree : Ra_agree_d d V X) (cx : Rd_closed_d X)
    (res : M.IsRestrictionOf I π j V) (seq : Fseq_space_d I ω ζ S)
    (fam : Es_family_d I π d ζ S F) : Eg_trace_d ω d ζ X j F := by
  have src := ja_generated_source_l Z hw ob lv agree.index
  have powers := agree.powers_l Z hw ob lv cx
  intro n nw a inj T tx
  refine (fam.trace_l Z seq X n nw a inj T tx).trans ⟨?_,?_⟩
  · rintro ⟨ar,E,te,ae⟩
    exact ⟨ar,E,((res.2 T E).mp te).2,ae⟩
  · rintro ⟨ar,E,te,ae⟩
    obtain_dep ⟨D,_,sp⟩ := src.space n nw
    have tv := (powers n D T nw sp (fun y h => (sp y).mpr (ar y h))).mpr tx
    exact ⟨ar,E,(res.2 T E).mpr ⟨tv,te⟩,ae⟩

structure Ew_restored_d (l : M.Models KP) (ω A X V₀ d₀ d g X₀ A₀ σ : M.Domain) : Prop
    extends Ew_extension_d l A X V₀ d₀ g X₀ A₀ σ where
  generates : Eg_hull_d ω X₀ σ d₀ d X
  quotient : ∃ S F G R J, Fseq_space_d (kp_pair_l l) ω d S ∧ Es_family_d (kp_pair_l l) g d₀ d S F ∧
    Ew_source_d l ω d₀ d X₀ F ∧ Ew_raw_d ω d₀ d X₀ F G R ∧ Wc_map_d G R X J ∧
    Ew_diag_d d₀ d J σ ∧ ∀ p x, Rd_entry_d p x J ↔ Eg_denote_d ω X₀ σ d₀ d X₀ p x

variable (hw : M.IsOmega ω) (sample : Ew_sample_d k ω A X V d U P L Q δ j r)
    (tx : M.TransitiveSet X) (agree : Ra_agree_d d V X)
    (ow : M.IsOrdinal b₀) (lw : InnerModel.Ja_value_d B b₀ V₀)
    (donor : Ra_delta_map_d k V₀ V g) (dd : Rd_entry_d d₀ d g)
include hw sample tx agree ow lw donor dd

theoremₛ Ew_sample_d.restore_l (sub : ∀ x y, Rd_entry_d x y r → ∃ u, Rd_entry_d u y g)
    (ld : M.IsLimitOrdinal d) :
    ∃ X₀ A₀ σ, Ew_restored_d k ω A X V₀ d₀ d g X₀ A₀ σ ∧
      ∀ x y, Rd_entry_d x y j → ∃ u, Rd_entry_d u y σ := by
  have tw := ja_value_trans_l K lw
  have cw := (ja_value_closed_l K ow lw).1
  have low : M.IsLimitOrdinal δ := by
    transferₛ from ld via sample.low_map.delta using [sample.low_index,k,KP.limit0_delta_l] reading KP.limit0_sat_l
  have local' : M.IsLimitOrdinal d₀ := by
    transferₛ from ld via donor.delta using [dd,k,KP.limit0_delta_l] reading KP.limit0_sat_l
  obtain_dep ⟨X₀,A₀,σ,j₀,ext,left,_,_,step,comp⟩ := sample.extend_l Z hw tw cw donor dd sub tx agree low.2.1
  obtain_dep ⟨α,oa,lu⟩ := sample.level
  obtain_dep ⟨β,ob,lx⟩ := ext.level
  have src := ja_generated_source_l Z hw oa lu (sample.agree.sub _ sample.agree.index)
  have dst := ja_generated_source_l Z hw ob lx (ext.agree.sub _ ext.agree.index)
  have high := ((ext.restriction.2 d₀ d).mp dd).2
  have hull := sample.hull.factor_l Z hw src left step dst tx ext.map high comp
  obtain_dep ⟨S,seq⟩ := ZF.fseq_space_exists_l I Z hw d
  obtain_dep ⟨F,fam⟩ := es_family_exists_l I Z hw seq g d₀
  have base := fam.supports_l Z hw ow lw local'.2.1 ext.agree dst.closed donor dd seq
  have trace := fam.lift_trace_l Z hw ow lw ext.agree dst.closed ext.restriction seq
  obtain_dep ⟨G,R,raw⟩ := ew_raw_l Z hw d₀ d X₀ F
  obtain_dep ⟨J,col,diag,read⟩ := raw.recover_l Z hw ob lx ext.map high tx hull base trace
  exact ⟨X₀,A₀,σ,⟨ext,hull,S,F,G,R,J,seq,fam,base,raw,col,diag,read⟩,
    fun x y xy => ((comp x y).mp xy).imp fun _ h => h.2⟩

end YesMetaZFC.SetTheory.LargeCardinal

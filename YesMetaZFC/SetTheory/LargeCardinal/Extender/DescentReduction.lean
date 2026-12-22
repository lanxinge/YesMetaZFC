import YesMetaZFC.SetTheory.LargeCardinal.Extender.DescentUpper
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DescentCofinality

/-! # 第二轮不良基反例的两站还原

从原始下降列取出全部代表函数，在可数坍塌中捕获它们。
送往平稳族的低参数只需是坍塌低图的值域。
早站恢复下方的整个作用段，同时在上方给出真正的下降列。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ m u' v' w' E E' B B' J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {N₀ R₀ B₀ B₁ L₁ π₀ F₀ σ₀ L₀ D₁ j₁ σ₁ J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

open Ideal

structure Ew_reduction_d (l : M.Models KP)
    (ω μ W₀ B L U j N A σ b V d W π ζ S F X G R
     P i H₀ N₀ A₀ σ₀ τ b₀ V₀ d₀ g π₀ F₀ X₀ B₀ f G₀ R₀ s T : M.Domain) : Prop where
  station : Ew_station_d l ω μ W₀ B L U j N A σ b V d W π ζ S F P i H₀ N₀ A₀ σ₀ τ b₀ V₀ d₀ g π₀ F₀
  lower : Ew_restored_d l ω A X V₀ d₀ d g X₀ B₀ f
  upper : Ew_upper_d l ω d₀ d ζ X₀ F₀ G₀ R₀ X F G R f s T

variable (hw : M.IsOmega ω) (ld : M.IsLimitOrdinal d) (lb : M.IsLimitOrdinal b)
    (lv : InnerModel.Ja_value_d A b V) (ht : Ra_height_d b V) (db : M.mem d b)
    (num : Ra_local_size_d d b V) (cut : Ra_power_cut_d A b V d β X)
include hw ld lb lv ht db num cut
variable (map : Ra_delta_map_d k V W π) (dz : Rd_entry_d d ζ π)
    (seq : Fseq_space_d I ω ζ S) (fam : Es_family_d I π d ζ S F) (raw : Ew_raw_d ω d ζ X F G R)
    (rv : M.mem r V) (gen : Ra_generated_d k ω A X r p)
include map dz seq fam raw rv gen
variable (series : M.IsSequenceOfLength I L μ) (st : Lr_stations_d k ω μ W₀ B L U)
    (ju : M.mem j U) (acc : Oc_acc_d U j) (right : Lr_stage_d k ω μ W₀ B L j H N A σ)
    (cn : Ra_closed_d A N) (bn : M.mem b N) (vn : M.mem V N) (rest : M.IsRestrictionOf I π σ V)
include series st ju acc right cn bn vn rest

/-- 只用共同后继的可数共尾性，允许指定任意一批可数高参数。 -/
theoremₛ Ew_raw_d.reduce_l (cf : M.IsCofinality I ω b) (small : M.CardinalLessOrEqual I E ω)
    (ex : M.MemberSubset E X) :
    ∃ P i H₀ N₀ A₀ σ₀ τ b₀ V₀ d₀ g π₀ F₀ X₀ B₀ f G₀ R₀ s T,
      Ew_reduction_d k ω μ W₀ B L U j N A σ b V d W π ζ S F X G R
        P i H₀ N₀ A₀ σ₀ τ b₀ V₀ d₀ g π₀ F₀ X₀ B₀ f G₀ R₀ s T ∧
      ∀ y, M.mem y E → ∃ x, Rd_entry_d x y f := by
  have agree := cut.agree_l Z hw lb lv ht db num
  have src := ja_generated_source_l Z hw cut.ordinal cut.level (agree.sub _ agree.index)
  have base := fam.supports_l Z hw lb.1 lv ld.2.1 agree src.closed map dz seq
  obtain_dep ⟨U',A',L',Q,δ,j',h,sample,hit⟩ := eg_sample_l C hw ld lb lv ht db num cut rv gen cf small ex
  obtainₛ P,ran := ⟪ranₛ(h)⟫ via sample.low_map.inject.1
  have size := ZF.range_size_l I Z (hw.isOrdinal k) sample.small_low sample.low_map.inject.1 ran
  have pv : M.MemberSubset P V := fun y hy => ((ran y).mp hy).elim fun _ e =>
    sample.low_map.inject.1.output_mem_of_pairMember e
  obtain_dep ⟨i,H₀,N₀,A₀,σ₀,τ,b₀,V₀,d₀,g,π₀,F₀,station⟩ :=
    Lr_stage_d.pullback_l Z hw lb lv ht db num map dz seq fam series st ju acc right cn bn vn rest cf
      (fun y hy => right.2.1.1 _ vn _ (pv _ hy)) size
  have capture x y (xy : Rd_entry_d x y h) : ∃ u, Rd_entry_d u y g := by
    have yp := (ran y).mpr ⟨x,xy⟩
    exact (station.low y yp (pv y yp)).imp fun _ z => z.2
  obtain_dep ⟨X₀,B₀,f,old,part⟩ := sample.restore_l Z hw src.transitive agree
    station.limit.1 station.level station.map station.index capture ld
  have lowSrc := ja_generated_source_l Z hw lb.1 lv agree.index
  obtain_dep ⟨G₀,R₀,s,T,top⟩ := station.upper_l Z hw seq lowSrc map dz (fam.trace_l Z seq V)
    cut.ordinal cut.level old base raw
  exact ⟨P,i,H₀,N₀,A₀,σ₀,τ,b₀,V₀,d₀,g,π₀,F₀,X₀,B₀,f,G₀,R₀,s,T,⟨station,old,top⟩,
    fun y ye => (hit y ye).elim fun x xy => part x y xy⟩

theoremₛ Ew_raw_d.descend_l (line : Fn0_d ω G D) (bad : Wf_desc_d R D) :
    ∃ P i H₀ N₀ A₀ σ₀ τ b₀ V₀ d₀ g π₀ F₀ X₀ B₀ f G₀ R₀ s T D₀,
      Ew_reduction_d k ω μ W₀ B L U j N A σ b V d W π ζ S F X G R
        P i H₀ N₀ A₀ σ₀ τ b₀ V₀ d₀ g π₀ F₀ X₀ B₀ f G₀ R₀ s T ∧
      Fn0_d ω G₀ D₀ ∧ Wf_desc_d R₀ D₀ ∧ ¬ Wf_rel_d G₀ R₀ ∧
      ∀ i p q, Rd_entry_d i p D₀ → Rd_entry_d i q D → Rd_entry_d p q T := by
  have cf := raw.descent_cofinal_l Z hw ld lb lv ht db num cut map dz seq fam rv gen line bad
  obtain_dep ⟨E,ex,size,all⟩ := raw.coefficients_l Z hw line
  obtain_dep ⟨P,i,H₀,N₀,A₀,σ₀,τ,b₀,V₀,d₀,g,π₀,F₀,X₀,B₀,f,G₀,R₀,s,T,red,hit⟩ :=
    raw.reduce_l C hw ld lb lv ht db num cut map dz seq fam rv gen series st ju acc right cn bn vn rest cf size ex
  obtain_dep ⟨D₀,fn,desc,read⟩ := red.upper.pull D line bad
    (fun i p n a h ip tag => hit h (all i p n a h ip tag))
  exact ⟨P,i,H₀,N₀,A₀,σ₀,τ,b₀,V₀,d₀,g,π₀,F₀,X₀,B₀,f,G₀,R₀,s,T,D₀,red,fn,desc,
    fun wf => wf_no_desc_l Z hw wf fn desc,read⟩

end YesMetaZFC.SetTheory.LargeCardinal

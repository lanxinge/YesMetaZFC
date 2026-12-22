import YesMetaZFC.SetTheory.LargeCardinal.Extender.DescentPullback

/-! # 内部可逼近壳导出的零次商二择

从低图出发直接造出测度、原始名字和隶属关系。良基分支给出传递商。
若不良基，两个后继的共尾度都是 ω，可回拉任意可数批参数及测试。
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

open Ideal

theoremₛ eg_approach_quotient_l (hw : M.IsOmega ω) (dc : Dc_d I ω)
    (series : M.IsSequenceOfLength I L μ) (st : Lr_stations_d k ω μ W₀ B L U)
    (ju : M.mem j U) (acc : Oc_acc_d U j) (right : Lr_stage_d k ω μ W₀ B L j H N A σ)
    (tw : M.TransitiveSet W₀) (cn : Ra_closed_d A N) (bt : Rd_entry_d b θ σ) (vn : M.mem V N)
    (rest : M.IsRestrictionOf I π σ V) (map : Ra_delta_map_d k V W π) (dz : Rd_entry_d d ζ π)
    (ld : M.IsLimitOrdinal d) (lb : M.IsLimitOrdinal b)
    (lv : InnerModel.Ja_value_d A b V) (ht : Ra_height_d b V) (db : M.mem d b)
    (num : Ra_local_size_d d b V) (cut : Ra_power_cut_d A b V d β X)
    (rv : M.mem r V) (gen : Ra_generated_d k ω A X r p) :
    ∃ S F G R, Fseq_space_d I ω ζ S ∧ Es_family_d I π d ζ S F ∧
      Ew_source_d k ω d ζ X F ∧ En_source_d ω d ζ X F ∧ Ew_raw_d ω d ζ X F G R ∧
      ((∃ Y J f, Wc_map_d G R Y J ∧ Ew_diag_d d ζ J f ∧ Ra_delta_map_d k X Y f ∧
          Ra_cofinal_d Y f ∧ Eg_hull_d ω X f d ζ Y ∧ Eg_trace_d ω d ζ X f F ∧ Rd_entry_d d ζ f ∧
          ∀ x, M.mem x V → ∀ y, Rd_entry_d x y f ↔ Rd_entry_d x y π) ∨
        (¬ Wf_rel_d G R ∧ M.IsCofinality I ω b ∧ Ra_image_union_d π b θ ∧ M.IsCofinality I ω θ ∧
          ∀ P, M.MemberSubset P N → M.CardinalLessOrEqual I P ω →
            Ew_pull_d k ω μ W₀ B L U j N A σ b V d W π ζ S F P)) := by
  have agree := cut.agree_l Z hw lb lv ht db num
  obtain_dep ⟨S,F,G,R,seq,fam,base,norm,raw,quot⟩ :=
    eg_derived_quotient_l Z hw lb.1 lv agree cut.ordinal cut.level map dz ld.2.1
  refine ⟨S,F,G,R,seq,fam,base,norm,raw,?_⟩
  by_cases wf : Wf_rel_d G R
  · exact .inl (quot.mp wf)
  obtain_dep ⟨H',_,_,_,other,_,cover,_⟩ := st.realize j ju
  obtain rfl := right.1.unique_l Z other.1
  have tn := right.2.1.1
  have full := (spred_s1_of_emb_l I Z hw right.2.2.1).bounded_l k tn tw
  have bij : M.IsSetBijectionFromTo I σ N H := ⟨right.2.1.2.1,right.2.1.2.2.1⟩
  obtain ⟨cf,sup,ct⟩ := raw.continuity_l Z hw ld lb lv ht db num cut map dz seq fam rv gen dc
    tn full bij cover rest bt wf
  exact .inr ⟨wf,cf,sup,ct,fun _ sub sm => Lr_stage_d.pullback_l Z hw lb lv ht db num map dz
    seq fam series st ju acc right cn (full.inject.1.input_mem_of_pairMember bt) vn rest cf sub sm⟩

end YesMetaZFC.SetTheory.LargeCardinal

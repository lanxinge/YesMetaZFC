import YesMetaZFC.SetTheory.LargeCardinal.Extender.BoundedSection
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DescentEndpoint

/-! # 内部可逼近壳第二轮的零次商

同一站所有作用段用同一张测度表和同一低段。共同后继的共尾度决定分支。
非可数共尾度时直接得到良基商，任给第一根都能同时反射可数图表。
可数共尾度时，任给一批可数高参数都能在同一平稳族内恢复两层商。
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

structure Ew_second_d (l : M.Models KP)
    (ω μ W₀ B L U j N A σ b V d W π ζ S F ρ T₀ θ : M.Domain) : Prop where
  restriction : M.IsRestrictionOf (kp_pair_l l) π σ V
  map : Ra_delta_map_d l V W π
  passive : Ra_fin_map_d l V A W B π
  move : Rd_entry_d d ζ π
  space : Fseq_space_d (kp_pair_l l) ω ζ S
  family : Es_family_d (kp_pair_l l) π d ζ S F
  limit : M.IsLimitOrdinal ρ
  sup : Ra_image_union_d π b ρ
  union : Ra_image_union_d π V T₀
  level : InnerModel.Ja_value_d B ρ T₀
  height : Ra_height_d ρ T₀
  size : Ra_local_size_d ζ ρ T₀
  act : ∀ {β X r p}, Ra_power_cut_d A b V d β X → M.mem r V → Ra_generated_d l ω A X r p →
    ∃ G R, Ew_source_d l ω d ζ X F ∧ En_source_d ω d ζ X F ∧ Ew_raw_d ω d ζ X F G R ∧
      ((¬ M.IsCofinality (kp_pair_l l) ω b ∧ ∃ Y J f,
        Ew_section_d l ω A d b V β X σ ζ F ρ T₀ B G R Y J f ∧
        (Ra_acceptable_d l A β → ∀ {Y₀ Y'}, Rd_entry_d Y₀ Y' σ → M.TransitiveSet Y₀ →
          M.MemberSubset V Y₀ → ∃ P P' Q, Ra_cut_d A Y₀ P ∧ Ra_cut_d B Y' P' ∧ Rd_entry_d P P' σ ∧
            Ra_level_d Q Y ∧ Ra_fin_map_d l X A Y Q f ∧
            (∀ x, M.mem x T₀ → (M.mem x B ↔ M.mem x Q)) ∧
            Ew_repeat_d l ω W₀ Y₀ P Y' P' Y Q X A V T₀ d ζ)) ∨
       (M.IsCofinality (kp_pair_l l) ω b ∧ ρ = θ ∧ M.IsCofinality (kp_pair_l l) ω θ ∧
         ∀ E, M.CardinalLessOrEqual (kp_pair_l l) E ω → M.MemberSubset E X →
          ∃ P i H₀ N₀ A₀ σ₀ τ b₀ V₀ d₀ g π₀ F₀ X₀ B₀ f G₀ R₀ s T,
            Ew_reduction_d l ω μ W₀ B L U j N A σ b V d W π ζ S F X G R
              P i H₀ N₀ A₀ σ₀ τ b₀ V₀ d₀ g π₀ F₀ X₀ B₀ f G₀ R₀ s T ∧
            ∀ y, M.mem y E → ∃ x, Rd_entry_d x y f))

theoremₛ eg_second_l (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ)
    (wc : M.mem ω χ) (hh : H_d I χ W₀)
    (series : M.IsSequenceOfLength I L μ) (st : Lr_stations_d k ω μ W₀ B L U)
    (ju : M.mem j U) (acc : Oc_acc_d U j) (right : Lr_stage_d k ω μ W₀ B L j H N A σ)
    (cn : Ra_closed_d A N) (bt : Rd_entry_d b θ σ) (vv : Rd_entry_d V W σ) (step : Rd_entry_d d ζ σ)
    (ld : M.IsLimitOrdinal d) (lb : M.IsLimitOrdinal b) (lv : InnerModel.Ja_value_d A b V)
    (ht : Ra_height_d b V) (db : M.mem d b) (num : Ra_local_size_d d b V) :
    ∃ π S F ρ T₀, Ew_second_d k ω μ W₀ B L U j N A σ b V d W π ζ S F ρ T₀ θ := by
  have tn := right.2.1.1
  have tw := ZF.h_transitive_l I Z hh
  have emb := spred_s1_of_emb_l I Z hw right.2.2.1
  have full := emb.bounded_l k tn tw
  have bn := full.inject.1.input_mem_of_pairMember bt
  have vn := full.inject.1.input_mem_of_pairMember vv
  have dn := full.inject.1.input_mem_of_pairMember step
  have wn : M.mem ω N := by
    rcases KP.ordinal_trichotomy_l k (hw.isOrdinal k) ld.1 with rfl | wd | dw
    · exact dn
    · exact tn _ dn _ wd
    · exact (KP.mem_irrefl_d k d (hw.subset_limitOrdinal k ld d dw)).elim
  obtainₛ π,res := ⟪σ ↾ V⟫ using I
  obtain ⟨map,pass⟩ := emb.section_l Z tn tw vv res
  have dz := (res.2 d ζ).mpr ⟨((ht d).mp db).1,step⟩
  obtain_dep ⟨S,seq⟩ := ZF.fseq_space_exists_l I Z hw ζ
  obtain_dep ⟨F,fam⟩ := es_family_exists_l I Z hw seq π d
  obtain_dep ⟨ρ,T₀,lr,sup,lt,low⟩ := map.initial_limit_l Z pass lb.1 lv lb lv (fun _ h => h)
  have height := sup.height_l Z map pass lb lv ht (fun _ h => h) lr lt low
  have size := sup.local_size_l Z lv ht num map dz low lr.1 lt
  refine ⟨π,S,F,ρ,T₀,res,map,pass,dz,seq,fam,lr,sup,low,lt,height,size,?_⟩
  intro β X r p cut rv gen
  have agree := cut.agree_l Z hw lb lv ht db num
  have cl := (ja_value_closed_l K cut.ordinal cut.level).1
  have base := fam.supports_l Z hw lb.1 lv ld.2.1 agree cl map dz seq
  have norm := fam.normal_l Z hw lb.1 lv agree cl map dz seq
  obtain_dep ⟨G,R,raw⟩ := ew_raw_l Z hw d ζ X F
  refine ⟨G,R,base,norm,raw,?_⟩
  by_cases cf : M.IsCofinality I ω b
  · obtain_dep ⟨H',_,_,_,other,_,cover,_⟩ := st.realize j ju
    obtain rfl := right.1.unique_l Z other.1
    have bij : M.IsSetBijectionFromTo I σ N H := ⟨right.2.1.2.1,right.2.1.2.2.1⟩
    obtain ⟨sup',ct⟩ := full.internal_sup_l Z hw tn bij cover res map (fun i ib => ((ht i).mp ib).1) bt cf
    have eq := Z.1.eq_of_same_members ρ θ fun x => (sup x).trans (sup' x).symm
    exact .inr ⟨cf,eq,ct,fun _ sm ex => raw.reduce_l C hw ld lb lv ht db num cut map dz seq fam
      rv gen series st ju acc right cn bn vn res cf sm ex⟩
  have wf := raw.uncountable_l Z hw ld lb lv ht db num cut map dz seq fam rv gen (ZFC.dc_l I C hw) cf
  obtain_dep ⟨Y,J,col⟩ := wc_map_exists_l Z wf
  obtain_dep ⟨f,diag,im,co,hull,trace,_⟩ :=
    raw.derived_l Z hw lb.1 lv agree cut.ordinal cut.level map dz ld.2.1 seq fam col
  have sec := raw.section_l Z hw ld lb lv ht db num cut res map pass dz seq fam sup low base norm
    col diag im co hull trace
  exact .inl ⟨cf,Y,J,f,sec,fun ok _ _ yy ty vy => sec.bounded_l C hw ld lb lv ht db num cut
    reg wc hh tn cn wn right.2.2.1 vv res low yy ty vy ok rv gen cf⟩

end YesMetaZFC.SetTheory.LargeCardinal

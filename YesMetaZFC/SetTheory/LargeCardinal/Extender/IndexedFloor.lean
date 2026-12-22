import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedNames
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNumberedCardinal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptanceImage

/-! # 无需共尾生成元的后继索引

使用生成元上界得 χ < j(d)。在目标中 β 是 χ 之上的首个基数，
所以 β ≤ j(d)。被动载体和索引超幂在 χ 以下一致。
只要 χ 在源中不能注入 d，就能取到 b = (d⁺)ˣ ≤ χ。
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

variable (hw : M.IsOmega ω) (oy : M.IsOrdinal α) (ly : InnerModel.Ja_value_d A α Y)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
    (cb : M.mem χ β) (card : Ra_card_d β Y) (small : Ra_local_size_d χ β Y)
    (emb : Ra_delta_map_d k X Y j) (fin : Ra_fin_map_d k X A Y A j)
    (crit : Wd_crit_d I X j d d') (span : Eg_hull_d ω X j d β Y)
    (dc : M.mem d χ) (bound : Eg_bound_d ω X j d β χ)
include hw oy ly lx acc cb card small emb fin crit span dc bound

theoremₛ Eg_hull_d.indexed_floor_l :
    M.IsLimitOrdinal β ∧ Ra_height_d β X ∧ M.MemberSubset β d' ∧
    Ra_local_size_d χ β X ∧ Ra_agree_d χ X Y ∧
    ∃ C E, InnerModel.Ja_value_d A d C ∧ Rd_entry_d C E j ∧ M.MemberSubset X E := by
  have ob := card.2.1
  have db := ob.transitive χ cb d dc
  have wb := KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) crit.ordinal
    (hw.subset_limitOrdinal k (crit.limit_l Z emb)) ob.transitive db
  have lim := card.limit_l Z hw oy ly wb
  have src := ja_generated_source_l Z hw ob lx crit.source
  have co := span.cofinal_l Z hw src emb crit.image
  have ay := emb.acceptable_l Z fin co lim lx oy ly acc
  obtain_dep ⟨_,_,U,lu,hu,low,same⟩ := card.numbered_l Z hw wb oy ly cb small ay
  obtain rfl := ja_value_unique_l K lx lu
  have cd := bound.below_l Z hw src emb crit cb
  have target := emb.card_l Z src.transitive co crit.image
    (crit.card_l Z emb ob lx (fun _ h => h) crit.source)
  have bd : M.MemberSubset β d' := by
    rcases KP.ordinal_trichotomy_l k ob crit.ordinal_image with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact crit.ordinal_image.transitive _ lt
    · exact (target.2.2 χ cd (small _ gt)).elim
  obtain_dep ⟨C,lc⟩ := ja_value_exists_l K A d
  obtain_dep ⟨E,_,ce⟩ := emb.inject.1.2.2 C (ja_value_mem_l K db lc lx)
  obtain_dep ⟨_,_,_,hist,_⟩ := emb.history_l Z fin (ja_value_trans_l K lx)
      (ja_value_closed_l K ob lx) crit.ordinal lc crit.image ce
  exact ⟨lim,hu,bd,low,same,C,E,lc,ce,ja_value_mono_l K bd lx (ra_history_sound_l Z hist).1⟩

omit oy ly fin span bound small dc card in
theoremₛ Wd_crit_d.test_level_l (ob : M.IsOrdinal β) (hx : Ra_height_d β X) (gap : ¬ Ra_number_d d X χ) :
    ∃ b V, M.mem d b ∧ M.MemberSubset b χ ∧ Ra_card_d b X ∧ Ra_local_size_d d b X ∧
      M.IsLimitOrdinal b ∧ InnerModel.Ja_value_d A b V ∧ Ra_height_d b V ∧
      Ra_local_size_d d b V ∧ Ra_agree_d d V X := by
  have oc := ob.mem cb
  obtain_dep ⟨b,db,bc,bcx,size⟩ :=
    ja_internal_next_l Z ob lx crit.ordinal crit.source oc ((hx χ).mp cb).1 gap
  obtain_dep ⟨_,lb,V,lv,hv,num,s⟩ := bcx.successor_level_l Z hw (crit.limit_l Z emb) ob lx db size acc
  exact ⟨b,V,db,bc,bcx,size,lb,lv,hv,num,s.agree_l Z hw lb lv hv db num⟩

end YesMetaZFC.SetTheory.LargeCardinal

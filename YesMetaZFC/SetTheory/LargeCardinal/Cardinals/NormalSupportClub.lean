import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupport
import YesMetaZFC.SetTheory.Ideal.ClubFilterIntersection
import YesMetaZFC.SetTheory.CollectionChoice

/-! # 以闭无界集为见证的有限支撑成员关系 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Ideal
universe u
variable {M : Structure.{u}}

theorem nm_club_sample_l (Z : M.Models ZFC) {ω κ F : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) κ)
    (club : Oc_club_filter_d κ F) : Nm_sample_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) ω κ F := by
  intro P fn
  obtain_dep ⟨C, hC, meet⟩ := oc_filter_small_inter_l Z hw wκ reg wκ club fn
  obtain_dep ⟨e, he, inc⟩ := oc_club_increasing_l (ZFC.models_zf_l Z) reg hC
  exact ⟨C, κ, e, hC.1.1, reg.isCardinal, wκ, he, inc, meet⟩

/-- 对每个商类同时选择一个支撑项，把隶属沿实际选择图回拉。 -/
theorem nm_labeled_wf_l (Z : M.Models ZFC) {ω κ ℓ F X C E : M.Domain}
    (hw : M.IsOmega ω) (oℓ : M.IsOrdinal ℓ)
    (sample : Nm_sample_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) ω κ F)
    {n} (φ : BinarySchema n) (ρ : Env M n)
    (total : ∀ x, M.mem x C → ∃ t, φ.denote ρ x t)
    (arity : ∀ x t, φ.denote ρ x t → Nm_arity_d ω κ ℓ X t)
    (move : ∀ x y t u, Rd_entry_d x y E → φ.denote ρ x t → φ.denote ρ y u →
      ∃ H, M.mem H F ∧ Nm_edge_d (ZFC.models_zf_l Z) H t u) : Wf_rel_d C E := by
  let z := ZFC.models_zf_l Z
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  obtain_dep ⟨_, f, fn, pick⟩ := ZFC.collect_choice_l I Z φ ρ C total
  obtain_dep ⟨A, ran⟩ := ZF.exists_range_of_setFunction z I fn.1 fn.2.1
  have fa := (fn0_of_function_l k fn).retarget_l (C := A) (fun x t xt => (ran t).mpr ⟨x, xt⟩)
  obtain_dep ⟨R, edge⟩ := nm_edge_relation_l z (A := A) (U := F)
  have wf := nm_support_relation_wf_l Z hw oℓ (A := A) (X := X) (R := R)
    (fun t ht => ((ran t).mp ht).elim fun x xt => arity x t (pick x t xt))
    (fun t u tu => ((edge t u).mp tu).2.2) sample
  exact wf_of_map_l z wf fa fun x y t u xy xt yu => (edge t u).mpr
    ⟨(fa.bound_l xt).2, (fa.bound_l yu).2, move x y t u xy (pick x t xt) (pick y u yu)⟩

/-- 在同一 club 上逐点成立的支撑边构成良基关系，函数族可以只取背景函数空间的一部分。 -/
theorem nm_club_support_wf_l (Z : M.Models ZFC) {ω κ ℓ F S G X : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) κ)
    (oℓ : M.IsOrdinal ℓ) (club : Oc_club_filter_d κ F)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) ω κ S)
    (funs : ∀ f, M.mem f G → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) f S X) :
    let z := ZFC.models_zf_l Z
    ∃ A R, (∀ t, M.mem t A ↔ Nm_term_d z ω ℓ G t) ∧
      (∀ t u, Rd_entry_d t u R ↔ M.mem t A ∧ M.mem u A ∧ ∃ H, M.mem H F ∧ Nm_edge_d z H t u) ∧
      Wf_rel_d A R := by
  let z := ZFC.models_zf_l Z
  obtain_dep ⟨A, R, terms, edge⟩ := nm_support_edges_l z (ℓ := ℓ) (U := F) (G := G) hw
  exact ⟨A, R, terms, edge, nm_support_relation_wf_l Z hw oℓ
    (fun t ht => ((terms t).mp ht).arity_l z space funs) (fun t u h => ((edge t u).mp h).2.2) (nm_club_sample_l Z hw wκ reg club)⟩

end YesMetaZFC.SetTheory.LargeCardinal

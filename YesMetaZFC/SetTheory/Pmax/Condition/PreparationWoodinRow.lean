import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinBudget
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinLowImage
import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperNice

/-! # 由原阵列谓词在同一强目标恢复截断行 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Prep
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

private def co_wd_row_m : Formula 1 3 :=
  .forallE (.imp (spred_core_l (source_core_l (.mem .newest (.bound 2) : Formula 1 4)))
    (.forallE (.iff (wd_budget_m (.bound 2) (.bound 1) .newest)
      (spred_core_l (source_core_l (rd_entry0_m (.bound 1) .newest (.bound 4)))))))

private theorem co_wd_row_closed_l : co_wd_row_m.FreeClosed :=
  ⟨spred_core_closed_l _ (source_core_closed_l _ ⟨rfl,rfl⟩),
    wd_budget_m_freeClosed _ _ _ rfl rfl rfl,
    spred_core_closed_l _ (source_core_closed_l _ (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl))⟩

/-- 带谓词结构内的有界隶属公式读取原传递载体的关系。 -/
private theorem co_spred_delta_l {X A c R : M.Domain} (tr : M.TransitiveSet X) (h : Spred_d I c X A R)
    {n} (ρ : Env (smdl_structure_l I (R := R) h.1.2.1) n) {φ : Formula 1 n} (d : φ.IsDelta0) :
    Formula.satisfies ρ (spred_core_l (source_core_l φ)) ↔
      Formula.satisfies (image_env_l Subtype.val ρ) φ := by
  let hn : Nonempty {x : M.Domain // M.mem x X} := ⟨ρ.free 0⟩
  let ξ : Env (rt_model_l X hn) n := ⟨ρ.bound,ρ.free⟩
  exact (spred_core_sat_l I (ZF.modelsKP Z) h hn (source_core_l φ) ξ).trans
    ((source_core_sat_l φ ξ).trans (rt_model_delta_l tr hn d ξ))

private theorem co_wd_row_sat_l {X A c R : M.Domain} (tr : M.TransitiveSet X) (h : Spred_d I c X A R)
    (ρ : Env (smdl_structure_l I (R := R) h.1.2.1) 3) :
    Formula.satisfies ρ co_wd_row_m ↔
      ∀ (β : {x : M.Domain // M.mem x X}), M.mem β.val (ρ.bound 1).val →
        ∀ (τ : {x : M.Domain // M.mem x X}),
          Wd_budget_d A (ρ.bound 0).val β.val τ.val ↔ Rd_entry_d β.val τ.val (ρ.bound 2).val := by
  simp only [co_wd_row_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,Formula.satisfies_iff_iff]
  refine forall_congr' fun β => imp_congr ?_ (forall_congr' fun τ => ?_)
  · exact (co_spred_delta_l Z tr h (ρ.push β) (.mem ..)).trans (Formula.satisfies_mem_iff ..)
  · refine iff_congr (wd_budget_sat_l Z tr h ((ρ.push β).push τ) ..) ?_
    exact (co_spred_delta_l Z tr h ((ρ.push β).push τ) (rd_entry0_delta_l ..)).trans
      (rd_entry0_sat_l Z.1 ..)

/-- 原行在临界点处的实际截断一旦取像，像的每个窗口内条目恰是原阵列的条目。
    该比较覆盖临界点以上新进入像行定义域的指标。 -/
theorem co_woodin_row_image_l {ω δ L X R A V N S B i δ' η n W U : M.Domain}
    (hw : M.IsOmega ω) (rank : V_d I η X) (lim : M.IsLimitOrdinal η)
    (vL : V_d I L V) (rL : M.IsRegularCardinal I L) (δL : M.mem δ L)
    (strong : Wd_closed_strength_d Z ω δ L X R A V N S B i δ')
    (nω : M.mem n ω) (UX : M.mem U X) (restr : M.IsRestrictionOf I U W δ)
    (read : ∀ β τ t, M.mem β X → M.mem τ X → KPair_d M t ω n →
      (Wd_budget_d A t β τ ↔ M.PairMember I β τ W))
    (agree : ∀ β τ t, M.mem β V → M.mem τ V → KPair_d M t ω n →
      (Wd_budget_d B t β τ ↔ M.PairMember I β τ W)) :
    ∃ U', Rd_entry_d U U' i ∧
      ∀ β τ, M.mem β L → M.mem τ V → (M.PairMember I β τ U' ↔ M.PairMember I β τ W) := by
  have tr := v_transitive_l I rank
  have ωδ := ed_critical_omega_l I Z hw strong.embedding tr strong.transitive strong.critical
  obtain ⟨Vδ,vδ⟩ := ZF.v_exists_l I Z strong.critical.ordinal
  obtain ⟨t,ht⟩ := (I).total ω n
  have ωVδ := ZF.v_ordinal_mem_l I Z vδ ωδ
  have nVδ := (v_transitive_l I vδ) ω ωVδ n nω
  have rδ := (strong.measurable_l Z hw rank lim δL).regular_l I Z
  have tVδ := wd_pair_mem_l Z vδ rδ.isLimitOrdinal ωVδ nVδ ht
  have tf := strong.low_fixed_l Z hw rank lim vL rL.isLimitOrdinal δL vδ t tVδ
  obtain ⟨c,R₀,d,S₀,mx,mn,map⟩ := strong.embedding
  obtain ⟨U',_,ui⟩ := map.1.1.2.2 U UX
  let ρ : Env (smdl_structure_l I (R := R₀) mx.1.2.1) 3 :=
    ⟨Fin.cases ⟨t,map.1.1.input_mem_of_pairMember tf⟩
      (Fin.cases ⟨δ,strong.critical.source⟩ (fun _ => ⟨U,UX⟩)),fun _ => ⟨U,UX⟩⟩
  let ξ : Env (smdl_structure_l I (R := S₀) mn.1.2.1) 3 :=
    ⟨Fin.cases ⟨t,map.1.1.output_mem_of_pairMember tf⟩
      (Fin.cases ⟨δ',map.1.1.output_mem_of_pairMember strong.critical.image⟩
        (fun _ => ⟨U',map.1.1.output_mem_of_pairMember ui⟩)),
      fun _ => ⟨U',map.1.1.output_mem_of_pairMember ui⟩⟩
  have src : Formula.satisfies ρ co_wd_row_m := (co_wd_row_sat_l Z tr mx ρ).mpr (fun β hβ τ =>
    (read β.val τ.val t β.property τ.property ht).trans
      ⟨fun h => (restr.2 β.val τ.val).mpr ⟨hβ,h⟩,fun h => ((restr.2 β.val τ.val).mp h).2⟩)
  have moved := (smap_source_l I Z hw mx.1 mn.1 map co_wd_row_m co_wd_row_closed_l ρ ξ
    (Fin.cases tf (Fin.cases strong.critical.image (fun _ => ui)))).mp src
  have dst := (co_wd_row_sat_l Z strong.transitive mn ξ).mp moved
  refine ⟨U',ui,fun β τ βL τV => ?_⟩
  have βV := ZF.v_ordinal_mem_l I Z vL βL
  exact (dst ⟨β,strong.cover β βV⟩ (strong.above β βL) ⟨τ,strong.cover τ τV⟩).symm.trans
    (agree β τ t βV τV ht)

/-- 像行中的名称按原空顶条件进入初段行名称的像，包含临界点以上的新条目。 -/
theorem co_woodin_row_name_l {ω δ L X R A V N S B i δ' η b U U' α : M.Domain}
    (hw : M.IsOmega ω) (rank : V_d I η X) (lim : M.IsLimitOrdinal η)
    (vL : V_d I L V) (rL : M.IsRegularCardinal I L) (δL : M.mem δ L)
    (strong : Wd_closed_strength_d Z ω δ L X R A V N S B i δ')
    (empty : ∀ x, ¬ M.mem x b) (ui : Rd_entry_d U U' i) (αX : M.mem α X)
    (name : Ns_nice_fam_name_d M b δ U α) :
    ∃ α', Rd_entry_d α α' i ∧
      ∀ β τ, M.mem β L → M.mem τ V → Rd_entry_d β τ U' → Rd_entry_d τ b α' := by
  have tr := v_transitive_l I rank
  have ωδ := ed_critical_omega_l I Z hw strong.embedding tr strong.transitive strong.critical
  obtain ⟨o,eo,oω⟩ := hw.1.1
  have e₀ : o = b := Z.1.eq_of_same_members _ _ fun x =>
    ⟨fun h => (eo x h).elim,fun h => (empty x h).elim⟩
  obtain ⟨Vδ,vδ⟩ := ZF.v_exists_l I Z strong.critical.ordinal
  have bVδ := ZF.v_ordinal_mem_l I Z vδ
    (e₀ ▸ strong.critical.ordinal.transitive ω ωδ o oω : M.mem b δ)
  have bf := strong.low_fixed_l Z hw rank lim vL rL.isLimitOrdinal δL vδ b bVδ
  obtain ⟨_,_,_,_,map,_,_⟩ := strong.models
  have fi := map.1.1
  obtain ⟨α',_,ai⟩ := fi.2.2 α αX
  let hX : Nonempty {x : M.Domain // M.mem x X} := ⟨⟨δ,strong.critical.source⟩⟩
  let hN : Nonempty {x : M.Domain // M.mem x N} := ⟨⟨δ',fi.output_mem_of_pairMember strong.critical.image⟩⟩
  let ρ : Env (rt_model_l X hX) 4 :=
    ⟨Fin.cases ⟨δ,strong.critical.source⟩ (Fin.cases ⟨b,fi.input_mem_of_pairMember bf⟩
      (Fin.cases ⟨U,fi.input_mem_of_pairMember ui⟩ (fun _ => ⟨α,αX⟩))),fun _ => ⟨α,αX⟩⟩
  let ξ : Env (rt_model_l N hN) 4 :=
    ⟨Fin.cases ⟨δ',fi.output_mem_of_pairMember strong.critical.image⟩ (Fin.cases ⟨b,fi.output_mem_of_pairMember bf⟩
      (Fin.cases ⟨U',fi.output_mem_of_pairMember ui⟩ (fun _ => ⟨α',fi.output_mem_of_pairMember ai⟩))),
      fun _ => ⟨α',fi.output_mem_of_pairMember ai⟩⟩
  let φ : Formula 1 4 := .forallE (.imp (.mem .newest (.bound 1))
    (.forallE (.imp (rd_entry0_m (.bound 1) .newest (.bound 4)) (rd_entry0_m .newest (.bound 3) (.bound 5)))))
  have closed : φ.FreeClosed :=
    ⟨⟨rfl,rfl⟩,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩
  have read {T : M.Domain} {ht : Nonempty {x : M.Domain // M.mem x T}}
      (tr : M.TransitiveSet T) (ζ : Env (rt_model_l T ht) 4) :
      Formula.satisfies ζ φ ↔ ∀ (β : {x : M.Domain // M.mem x T}), M.mem β.val (ζ.bound 0).val →
        ∀ (τ : {x : M.Domain // M.mem x T}),
          Rd_entry_d β.val τ.val (ζ.bound 2).val →
          Rd_entry_d τ.val (ζ.bound 1).val (ζ.bound 3).val := by
    simp only [φ,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff]
    refine forall_congr' fun β => imp_congr Iff.rfl (forall_congr' fun τ => imp_congr ?_ ?_)
    · exact (rt_model_delta_l tr ht (rd_entry0_delta_l ..) ((ζ.push β).push τ)).trans (rd_entry0_sat_l Z.1 ..)
    · exact (rt_model_delta_l tr ht (rd_entry0_delta_l ..) ((ζ.push β).push τ)).trans (rd_entry0_sat_l Z.1 ..)
  have src := (read tr ρ).mpr (fun β hβ τ h => name.2 β.val τ.val hβ h)
  have dst := (spred_source_l I Z hw strong.embedding hX hN φ closed ρ ξ
    (Fin.cases strong.critical.image (Fin.cases bf (Fin.cases ui (fun _ => ai))))).mp src
  refine ⟨α',ai,fun β τ βL τV e => ?_⟩
  exact (read strong.transitive ξ).mp dst ⟨β,strong.cover β (ZF.v_ordinal_mem_l I Z vL βL)⟩
    (strong.above β βL) ⟨τ,strong.cover τ τV⟩ e

end YesMetaZFC.SetTheory.Pmax

import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinBudget
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinLowImage
import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperNice
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationBadHullBudget

section _merged_0_PreparationWoodinRow
/-! # 由原阵列谓词在同一强目标恢复截断行 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Prep
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private noncomputable def co_wd_row_m : Formula 1 3 :=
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
  obtain_dep ⟨t,ht⟩ := (I).total ω n
  have ωVδ := ZF.v_ordinal_mem_l I Z vδ ωδ
  have nVδ := (v_transitive_l I vδ) ω ωVδ n nω
  have rδ := (strong.measurable_l Z hw rank lim δL).regular_l I Z
  have tVδ := wd_pair_mem_l Z vδ rδ.isLimitOrdinal ωVδ nVδ ht
  have tf := strong.low_fixed_l Z hw rank lim vL rL.isLimitOrdinal δL vδ t tVδ
  obtain_dep ⟨c,R₀,d,S₀,mx,mn,map⟩ := strong.embedding
  obtain_dep ⟨U',_,ui⟩ := map.1.1.2.2 U UX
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
  obtain_dep ⟨o,eo,oω⟩ := hw.1.1
  have e₀ : o = b := Z.1.eq_of_same_members _ _ fun x =>
    ⟨fun h => (eo x h).elim,fun h => (empty x h).elim⟩
  obtain ⟨Vδ,vδ⟩ := ZF.v_exists_l I Z strong.critical.ordinal
  have bVδ := ZF.v_ordinal_mem_l I Z vδ
    (e₀ ▸ strong.critical.ordinal.transitive ω ωδ o oω : M.mem b δ)
  have bf := strong.low_fixed_l Z hw rank lim vL rL.isLimitOrdinal δL vδ b bVδ
  obtain_dep ⟨_,_,_,_,map,_,_⟩ := strong.models
  have fi := map.1.1
  obtain_dep ⟨α',_,ai⟩ := fi.2.2 α αX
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
end _merged_0_PreparationWoodinRow

section _merged_1_PreparationWoodinBudget
/-! # 共同预算与原名称阵列的 Woodin 强窗 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel LargeCardinal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

section
variable (J : kpair_convention_l.Interpretation M)

private set_predicate Co_joint_budget_d / co_joint_budget_m (F₀ F₂ F₃ ν ξ ζ) in M
    using J, (Extensional M) :=
  ⟪Formula.satisfies_isRegularCardinal_iff(ζ) ∧ Formula.satisfies_isStrongLimitCardinal_iff(ζ) ∧
    ν ∈ ζ ∧ ξ ∈ ζ ∧
    (∀ y, (Formula.satisfies_orderedPairMem_iff(ξ,y,F₀) ∨
      Formula.satisfies_orderedPairMem_iff(ξ,y,F₂) ∨ Formula.satisfies_orderedPairMem_iff(ξ,y,F₃)) → y ∈ ζ)⟫

end

/-- 地面函数逐点同时界住三类实际预算和指定起点。 -/
private theorem co_joint_budget_l {ω η F₀ F₂ F₃ ν : M.Domain}
    (hw : M.IsOmega ω) (wd : Woodin_d I η) (νη : M.mem ν η)
    (f₀ : M.IsSetFunctionFromTo I F₀ η η) (f₂ : M.IsSetFunctionFromTo I F₂ η η)
    (f₃ : M.IsSetFunctionFromTo I F₃ η η) :
    ∃ F, M.IsSetFunctionFromTo I F η η ∧
      ∀ ξ ζ, M.PairMember I ξ ζ F → Co_joint_budget_d I F₀ F₂ F₃ ν ξ ζ := by
  have rη : M.IsRegularCardinal I η := by
    obtain_dep ⟨_,_,_,_,r,_,_,_⟩ := wd
    exact r
  have ord := rη.isCardinal.1
  have upper {a b : M.Domain} (aη : M.mem a η) (bη : M.mem b η) :
      ∃ c, M.mem c η ∧ (a = c ∨ M.mem a c) ∧ (b = c ∨ M.mem b c) := by
    rcases ord.wellOrder.linear.compare a aη b bη with same | ab | ba
    · exact ⟨b,bη,.inl (Z.1.eq_of_same_members a b same),.inl rfl⟩
    · exact ⟨b,bη,.inr ab,.inl rfl⟩
    · exact ⟨a,aη,.inl rfl,.inr ba⟩
  let ρ : Env M 4 := ⟨Fin.cases F₀ (Fin.cases F₂ (Fin.cases F₃ (fun _ => ν))),fun _ => ν⟩
  let φ : BinarySchema 4 := {
    code := closedₛ co_joint_budget_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest }
  have sat ξ ζ : φ.denote ρ ξ ζ ↔ Co_joint_budget_d I F₀ F₂ F₃ ν ξ ζ :=
    readₛ co_joint_budget_sat_l I Z.1 ((ρ.push ξ).push ζ) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
  obtain_dep ⟨F,fn,read⟩ := ZFC.uniformize_formula_l I CM φ ρ (X := η) (Y := η) (fun ξ ξη => by
    obtain_dep ⟨a,aη,ea⟩ := f₀.2.2 ξ ξη
    obtain_dep ⟨b,bη,eb⟩ := f₂.2.2 ξ ξη
    obtain_dep ⟨c,cη,ec⟩ := f₃.2.2 ξ ξη
    obtain_dep ⟨u,uη,νu,ξu⟩ := upper νη ξη
    obtain_dep ⟨v,vη,av,bv⟩ := upper aη bη
    obtain_dep ⟨t,tη,ut,vt⟩ := upper uη vη
    obtain_dep ⟨s,sη,ts,cs⟩ := upper tη cη
    obtain_dep ⟨ζ,sζ,ζη,_,reg,strong⟩ := woodin_inaccessible_above_l I CM hw wd sη
    have oζ := reg.isCardinal.1
    have down {a b} (hb : M.mem b ζ) (h : a = b ∨ M.mem a b) : M.mem a ζ :=
      h.elim (fun e => e.symm ▸ hb) (oζ.transitive b hb a)
    have tζ := down sζ ts
    have uζ := down tζ ut
    have vζ := down tζ vt
    refine ⟨ζ,ζη,(sat ξ ζ).mpr ⟨reg,strong,down uζ νu,down uζ ξu,?_⟩⟩
    rintro y (ey | ey | ey)
    · exact f₀.1.2 ξ a y ea ey ▸ down vζ av
    · exact f₂.1.2 ξ b y eb ey ▸ down vζ bv
    · exact f₃.1.2 ξ c y ec ey ▸ down sζ cs)
  exact ⟨F,fn,fun ξ ζ e => (sat ξ ζ).mp (read ξ ζ e)⟩

/-- NS3 的共同强窗。临界点同时对三类预算封闭，并保留窗口内原阵列的准确条目。 -/
theorem co_woodin_array_budget_l {ω η X A F₀ F₂ F₃ ν : M.Domain}
    (hw : M.IsOmega ω) (wd : Woodin_d I η) (rank : V_d I η X) (νη : M.mem ν η)
    (f₀ : M.IsSetFunctionFromTo I F₀ η η) (f₂ : M.IsSetFunctionFromTo I F₂ η η)
    (f₃ : M.IsSetFunctionFromTo I F₃ η η) (rows : M.IsSetFunction I A) :
    ∃ δ ζ P, M.mem δ η ∧ M.mem ν δ ∧ M.IsRegularCardinal I δ ∧ M.IsStrongLimitCardinal I δ ∧
      M.mem ζ η ∧ M.IsRegularCardinal I ζ ∧ M.IsStrongLimitCardinal I ζ ∧
      (∀ ξ y, M.mem ξ δ → (M.PairMember I ξ y F₀ ∨ M.PairMember I ξ y F₂ ∨ M.PairMember I ξ y F₃) →
        M.mem y δ) ∧
      (∀ y, (M.PairMember I δ y F₀ ∨ M.PairMember I δ y F₂ ∨ M.PairMember I δ y F₃) → M.mem y ζ) ∧
      (∀ n U β τ z, M.mem n ω → M.PairMember I n U A → M.mem β X → M.mem τ X → KPair_d M z ω n →
        (Wd_budget_d P z β τ ↔ M.PairMember I β τ U)) ∧
      ∀ b, M.mem b η → ∃ L R V N S B i δ', M.mem L η ∧ M.mem δ L ∧ M.mem b L ∧ M.mem ζ L ∧
        M.IsRegularCardinal I L ∧ M.IsStrongLimitCardinal I L ∧ V_d I L V ∧
        Wd_closed_strength_d Z ω δ L X R P V N S B i δ' ∧
        ∀ n U β τ z, M.mem n ω → M.PairMember I n U A → M.mem β V → M.mem τ V → KPair_d M z ω n →
          (Wd_budget_d B z β τ ↔ M.PairMember I β τ U) := by
  obtain_dep ⟨F,fn,read⟩ := co_joint_budget_l CM hw wd νη f₀ f₂ f₃
  obtain_dep ⟨D,code⟩ := ns_array_pred_exists_l Z ω X ω A
  obtain_dep ⟨ω',X',z,P,δ,ζ,hw',rank',empty,_,_,other,δη,eζ,close,windows⟩ := woodin_budget_l CM wd fn D
  have Xeq := ZF.v_unique_l I Z rank' rank
  have weq := Z.1.eq_of_same_members ω' ω (fun x => ⟨hw'.2 ω hw.1 x,hw.2 ω' hw'.1 x⟩)
  subst X'
  subst ω'
  have limit : M.IsLimitOrdinal η := by
    obtain_dep ⟨_,_,_,_,r,_,_,_⟩ := wd
    exact r.isLimitOrdinal
  have ζη := fn.output_mem_of_pairMember eζ
  obtain_dep ⟨rζ,sζ,_,_,bound⟩ := read δ ζ eζ
  obtain_dep ⟨L,R,V,N,S,B,i,δ',Lη,δL,_,_,_,_,vL,strong,_⟩ := windows ν νη
  have measure := strong.measurable_l Z hw rank limit δL
  have ωδ := ed_critical_omega_l I Z hw strong.embedding (v_transitive_l I rank) strong.transitive strong.critical
  obtain_dep ⟨o,_,oω⟩ := hw.1.1
  have oδ := strong.critical.ordinal.transitive ω ωδ o oω
  have oη := limit.1.transitive δ δη o oδ
  obtain_dep ⟨a,aη,oa⟩ := fn.2.2 o oη
  have νa := (read o a oa).2.2.1
  have νδ := strong.critical.ordinal.transitive a (close o a oδ oa) ν νa
  refine_pack ⟨δ,ζ,P,δη,νδ,measure.regular_l I Z,measure.strong_limit_l I CM,ζη,rζ,sζ,?_,bound,?_,?_⟩
  · intro ξ y ξδ ey
    obtain_dep ⟨a,_,ξa⟩ := fn.2.2 ξ (limit.1.transitive δ δη ξ ξδ)
    exact strong.critical.ordinal.transitive a (close ξ a ξδ ξa) y ((read ξ a ξa).2.2.2.2 y ey)
  · intro n U β τ t nω nU βX τX ht
    have ωX := (v_transitive_l I rank) δ strong.critical.source ω ωδ
    have tX := wd_pair_mem_l Z rank limit ωX ((v_transitive_l I rank) ω ωX n nω) ht
    obtain_dep ⟨q,hq⟩ := (I).total β τ
    obtain_dep ⟨p,hp⟩ := (I).total t q
    have pX := wd_pair_mem_l Z rank limit tX (wd_pair_mem_l Z rank limit βX τX hq) hp
    have label : ¬ ∃ u, KPair_d M p z u := by
      rintro ⟨u,hu⟩
      have e := (kpair_injective_l M hp hu).1
      obtain_dep ⟨s,_,_,_,hs⟩ := ht
      exact empty s (e ▸ (hs s).mpr (.inl rfl))
    have e : M.mem p P ↔ M.mem p D := (other p label).trans ⟨And.right,fun h => ⟨pX,h⟩⟩
    exact (wd_budget_code_l Z.1 hp hq P).trans (e.trans
      ((wd_budget_code_l Z.1 hp hq D).symm.trans (code.read_l Z rows limit rank nω nU ht tX βX τX)))
  · intro b bη
    obtain_dep ⟨L,R,V,N,S,B,i,δ',Lη,δL,bL,ζL,reg,str,vL,strong,_⟩ := windows b bη
    refine_pack ⟨L,R,V,N,S,B,i,δ',Lη,δL,bL,ζL,reg,str,vL,strong,?_⟩
    intro n U β τ t nω nU βV τV ht
    have ωV := ZF.v_ordinal_mem_l I Z vL (reg.isCardinal.1.transitive δ δL ω ωδ)
    have tV := wd_pair_mem_l Z vL reg.isLimitOrdinal ωV ((v_transitive_l I vL) ω ωV n nω) ht
    have tz : t ≠ z := by
      intro eq
      obtain_dep ⟨s,_,_,_,hs⟩ := ht
      exact empty s (eq ▸ (hs s).mpr (.inl rfl))
    have tr := wd_budget_other_entry_l Z rank Lη vL reg.isLimitOrdinal strong other tz tV βV τV
    have sub := ZF.v_mono_l I Z vL rank (limit.1.transitive L Lη)
    exact tr.trans (code.read_l Z rows limit rank nω nU ht (sub t tV) (sub β βV) (sub τ τV))

/-- 从原坍缩的实际阵列选择同一反射首段。该首段同时得到预稠密截断和地面坏壳见证预算。 -/
theorem co_lcoll_woodin_budget_l {ω κ η X A P Q b c ν : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsHartogsNumber I κ ω) (wd : Woodin_d I η)
    (rank : V_d I η X) (νη : M.mem ν η) (col : Lcoll_d I ω κ η P Q)
    (empty : ∀ x, ¬ M.mem x b) (check : Check_d M b κ c)
    (array : Ns_nice_array_d I ω κ η X b P Q A) :
    ∃ δ χ ζ W, M.mem δ η ∧ M.mem κ δ ∧ M.mem ν δ ∧
      M.IsRegularCardinal I δ ∧ M.IsStrongLimitCardinal I δ ∧
      M.mem χ ζ ∧ M.mem ζ η ∧
      Co_lcoll_predense_window_d CM ω κ A b δ X ∧
      Co_lcoll_bad_budget_window_d I ω κ A b c δ χ ∧
      ∀ a, M.mem a η → ∃ L R V N S B i δ', M.mem L η ∧ M.mem δ L ∧ M.mem a L ∧ M.mem ζ L ∧
        M.IsRegularCardinal I L ∧ M.IsStrongLimitCardinal I L ∧ V_d I L V ∧
        Wd_closed_strength_d Z ω δ L X R W V N S B i δ' ∧
        ∀ n U U₀ α, M.mem n ω → M.PairMember I n U A → M.mem U₀ X → M.IsRestrictionOf I U₀ U δ →
          M.mem α X → Ns_nice_fam_name_d M b δ U₀ α →
          ∃ U' α', Rd_entry_d U₀ U' i ∧ Rd_entry_d α α' i ∧
            ∀ β τ, M.mem β L → M.mem τ V →
              (M.PairMember I β τ U' ↔ M.PairMember I β τ U) ∧
              (M.PairMember I β τ U → Rd_entry_d τ b α') := by
  obtain_dep ⟨_,rη,_,_,_,κη⟩ := woodin_inaccessible_above_omega1_l CM hw hκ wd
  obtain_dep ⟨σ,ση,kσ,νσ⟩ : ∃ σ, M.mem σ η ∧ (κ = σ ∨ M.mem κ σ) ∧ (ν = σ ∨ M.mem ν σ) := by
    rcases rη.isCardinal.1.wellOrder.linear.compare κ κη ν νη with eq | lt | gt
    · exact ⟨ν,νη,.inl (Z.1.eq_of_same_members κ ν eq),.inl rfl⟩
    · exact ⟨ν,νη,.inr lt,.inl rfl⟩
    · exact ⟨κ,κη,.inl rfl,.inr gt⟩
  obtain_dep ⟨F₀,F₂,F₃,f₀,f₂,f₃,pred,bad⟩ :=
    co_lcoll_bad_budget_l CM hw hκ wd rank col empty check array
  obtain_dep ⟨δ,ζ,W,δη,σδ,rδ,sδ,ζη,_,_,close,bound,read,windows⟩ :=
    co_woodin_array_budget_l CM (A := A) hw wd rank ση f₀ f₂ f₃ array.1
  have down {a} (ha : a = σ ∨ M.mem a σ) : M.mem a δ :=
    ha.elim (fun eq => eq.symm ▸ σδ) (rδ.isCardinal.1.transitive σ σδ a)
  have κδ := down kσ
  obtain_dep ⟨χ,_,eχ⟩ := f₃.2.2 δ δη
  refine_pack ⟨δ,χ,ζ,W,δη,κδ,down νσ,rδ,sδ,bound χ (.inr (.inr eχ)),ζη,?_,bad δ χ eχ κδ,?_⟩
  · exact pred δ κδ δη rδ sδ (fun x y hx h =>
      close x y hx (h.elim Or.inl (fun e => .inr (.inl e))))
  · intro a aη
    obtain_dep ⟨L,R,V,N,S,B,i,δ',Lη,δL,aL,ζL,rL,sL,vL,strong,agree⟩ := windows a aη
    refine_pack ⟨L,R,V,N,S,B,i,δ',Lη,δL,aL,ζL,rL,sL,vL,strong,?_⟩
    intro n U U₀ α nω edge U₀X restriction αX name
    obtain_dep ⟨U',ui,exactRow⟩ := co_woodin_row_image_l Z hw rank rη.isLimitOrdinal vL rL δL strong nω U₀X restriction
      (read n U · · · nω edge) (agree n U · · · nω edge)
    obtain_dep ⟨α',ai,hit⟩ := co_woodin_row_name_l Z hw rank rη.isLimitOrdinal vL rL δL strong empty ui αX name
    exact ⟨U',α',ui,ai,fun β τ βL τV =>
      let e := exactRow β τ βL τV
      ⟨e,fun h => hit β τ βL τV (e.mpr h)⟩⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_PreparationWoodinBudget

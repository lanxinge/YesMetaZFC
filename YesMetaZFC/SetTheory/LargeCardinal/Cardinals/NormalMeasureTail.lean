import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalMeasure
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.LargeMeasureOrder
import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import YesMetaZFC.SetTheory.Ord.DefinableMinimum

/-! # 正规测度下同值的两段有限尾列 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

private set_predicate Nm_tail_value_native_d / nm_tail_value_m (S R o x y) in M satisfies nm_tail_value_read_l :=
  ⟪y ∈ x ∧ (∃ t ∈ S, esp_entry(o, x, t) ∧ esp_entry(t, y, R))⟫

private theorem nm_tail_value_sat_l (hE : Extensional M) {d} (σ : Env M d) (S R o x y : Term d) :
    Formula.satisfies σ (nm_tail_value_m S R o x y) ↔ M.mem (y.eval σ) (x.eval σ) ∧
      ∃ t, M.mem t (S.eval σ) ∧ Rd_entry_d (o.eval σ) (x.eval σ) t ∧ Rd_entry_d t (y.eval σ) (R.eval σ) := by
  simp (disch := assumption) only [nm_tail_value_read_l, Nm_tail_value_native_d]

/-- 在每个首坐标处取实际可用的最小回归值。正规性给出同值纤维；其中可把第二段
    放到第一段全部坐标之后。尾列的长度只要求模型内部有限。 -/
theorem nm_equal_separated_l (z : M.Models ZF) {ω κ U H S R o : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ)
    (hU : FilterZF.Maximal_d (ℳ := M) κ U) (nonprincipal : Ed_nonprincipal_d U)
    (complete : Ed_complete_d κ κ U) (normal : Nm_normal_d κ U) (hH : M.mem H U)
    (finite : ∀ t, M.mem t S → ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) t n κ)
    (ready : ∀ x, M.mem x H → ∃ t y, M.mem t S ∧ Rd_entry_d o x t ∧ Rd_entry_d t y R ∧ M.mem y x) :
    ∃ a b s t y, M.mem a H ∧ M.mem b H ∧ M.mem s S ∧ M.mem t S ∧
      Rd_entry_d o a s ∧ Rd_entry_d o b t ∧ Rd_entry_d s y R ∧ Rd_entry_d t y R ∧ M.mem y a ∧
      ∀ i v, Rd_entry_d i v s → M.mem v b := by
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  have subH := hU.1.1 H hH
  obtain ⟨b₀,hb₀⟩ := hU.2.1 H hH
  have bκ := subH b₀ hb₀
  let σ : Env M 5 := ⟨fun i => [S,R,o,H,b₀].get i,fun _ => H⟩
  let φ : BinarySchema 5 := {
    code := closedₛ .disj
      (.conj (.mem (.bound 1) (.bound 5)) (.conj
        (nm_tail_value_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest)
        (Formula.forallMem .newest (.neg (nm_tail_value_m (.bound 3) (.bound 4) (.bound 5) (.bound 2) .newest)))))
      (.conj (.neg (.mem (.bound 1) (.bound 5))) (Formula.extensionalEq .newest (.bound 6))) }
  let P x y := M.mem y x ∧ ∃ t, M.mem t S ∧ Rd_entry_d o x t ∧ Rd_entry_d t y R
  have sat x y : φ.denote σ x y ↔
      (M.mem x H ∧ P x y ∧ ∀ v, M.mem v y → ¬ P x v) ∨ (¬ M.mem x H ∧ y = b₀) := by
    simp only [φ,schema_eval,Formula.satisfies_disj_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_forallMem_iff,Formula.satisfies_neg_iff,Formula.satisfies_mem_iff,
      nm_tail_value_sat_l z.1,Formula.satisfies_extensionalEq_iff_eq z.1,P]
    rfl
  have total x (_ : M.mem x κ) : ∃ y, φ.denote σ x y := by
    by_cases hx : M.mem x H
    · obtain_dep ⟨t,y,ht,tx,ty,yx⟩ := ready x hx
      let ψ : UnarySchema 4 := { code := closedₛ nm_tail_value_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest }
      let ρ : Env M 4 := ⟨fun i => [S,R,o,x].get i,fun _ => x⟩
      have read y : ψ.denote ρ y ↔ P x y := readₛ nm_tail_value_sat_l z.1 ..
      obtain_dep ⟨v,_,hv,min⟩ := ZF.ordinal_min_l z ψ ρ ((hκ.mem (subH x hx)).mem yx)
        ((read y).mpr ⟨yx,t,ht,tx,ty⟩)
      exact ⟨v,(sat x v).mpr (Or.inl ⟨hx,(read v).mp hv,fun w hw h => min w hw ((read w).mpr h)⟩)⟩
    · exact ⟨b₀,(sat x b₀).mpr (Or.inr ⟨hx,rfl⟩)⟩
  have unique x (_ : M.mem x κ) y v (hy : φ.denote σ x y) (hv : φ.denote σ x v) : y = v := by
    rcases (sat x y).mp hy with hy | hy <;> rcases (sat x v).mp hv with hv | hv
    · rcases (hκ.mem (subH x hy.1)).wellOrder.linear.compare y hy.2.1.1 v hv.2.1.1 with eq | lt | gt
      · exact z.1.eq_of_same_members y v eq
      · exact (hv.2.2 y lt hy.2.1).elim
      · exact (hy.2.2 v gt hv.2.1).elim
    · exact (hv.1 hy.1).elim
    · exact (hy.1 hv.1).elim
    · exact hy.2.trans hv.2.symm
  obtain_dep ⟨f,hf,read⟩ := ZF.exists_setFunctionFromTo_of_denote z I φ σ (source := κ) (target := κ) total unique (by
    intro x y hx hy
    rcases (sat x y).mp hy with hy | hy
    · exact hκ.transitive x hx y hy.2.1.1
    · exact hy.2.symm ▸ bκ)
  have reg x y (hx : M.mem x H) (xy : Rd_entry_d x y f) : P x y := by
    rcases (sat x y).mp ((read x y).mp xy).2 with h | h
    · exact h.2.1
    · exact (h.1 hx).elim
  obtain_dep ⟨y,B,_,hB,fiber⟩ := normal H f hH (fn0_of_function_l k hf) (fun x y hx xy => (reg x y hx xy).1)
  obtain_dep ⟨a,ha⟩ := hU.2.1 B hB
  obtain_dep ⟨aH,ay⟩ := (fiber a).mp ha
  obtain_dep ⟨ya,s,hs,os,sy⟩ := reg a y aH ay
  obtain_dep ⟨n,hn,fs⟩ := finite s hs
  obtain_dep ⟨A,range⟩ := ZF.exists_range_of_setFunction z I fs.1 fs.2.1
  have fA : M.IsSetFunctionFromTo I s n A :=
    ⟨fs.1,fs.2.1,fun i hi => (fs.2.2 i hi).imp fun v hv => ⟨(range v).mpr ⟨i,hv.2⟩,hv.2⟩⟩
  have hA : Finite_d I ω A := ZF.finite_image_l I z hw
    ⟨n,hn,ZF.exists_inclusionInjection z I (source := n) (fun _ h => h)⟩ fA (fun x hx => by
      obtain_dep ⟨i,ix⟩ := (range x).mp hx
      exact ⟨i,fs.input_mem_of_pairMember ix,ix⟩)
  have Aκ : M.MemberSubset A κ := fun x hx => ((range x).mp hx).elim fun _ h => fs.output_mem_of_pairMember h
  obtain_dep ⟨c,hc,max⟩ := ZF.finite_max_l I z hw hκ hA Aκ ⟨a,(range a).mpr ⟨o,os⟩⟩
  obtain_dep ⟨b,hb,cb⟩ := nm_large_unbounded_l z hκ hU nonprincipal complete hB c (Aκ c hc)
  obtain ⟨bH,by₀⟩ := (fiber b).mp hb
  obtain_dep ⟨_,t,ht,ot,ty⟩ := reg b y bH by₀
  refine_pack ⟨a,b,s,t,y,aH,bH,hs,ht,os,ot,sy,ty,ya,fun i v iv => ?_⟩
  rcases max v ((range v).mpr ⟨i,iv⟩) with h | eq
  · exact (hκ.mem (subH b bH)).transitive c cb v h
  · exact eq.symm ▸ cb

end YesMetaZFC.SetTheory.LargeCardinal

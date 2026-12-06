import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredTailLimit
import YesMetaZFC.SetTheory.Ord.Recursion

/-! # 沿同一正规种子列递归构造源侧返回像 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在末模型内，旧函数像在当前正规种子处的全部取值。 -/
set_predicate Nm_tail_eval_d / nm_tail_eval_m (Y K a P H) in M :=
  ⟪∀ y, y ∈ H ↔ y ∈ Y ∧ ∃ f ∈ P, (∃ C ∈ Y, fn0_sat_l(K,C,f)) ∧ esp_entry(a,y,f)⟫

private set_predicate Nm_tail_last_d / nm_tail_last_m (s i) in M :=
  ⟪(∃ P, esp_entry(i,P,s)) ∧ ∀ j P, esp_entry(j,P,s) → (j ∈ i ∨ esp_eq(j,i))⟫

private set_predicate Nm_tail_data_d / nm_tail_data_m (A s) in M :=
  ⟪∃ i P a, Nm_tail_last_d(s,i) ∧ esp_entry(i,P,s) ∧ esp_entry(i,a,A)⟫

private set_predicate Nm_tail_op_d / nm_tail_op_m (A Y K H₀ s H) in M :=
  ⟪((∀ i P, ¬ esp_entry(i,P,s)) ∧ esp_eq(H,H₀)) ∨
    (∃ i P a, Nm_tail_last_d(s,i) ∧ esp_entry(i,P,s) ∧ esp_entry(i,a,A) ∧ Nm_tail_eval_d(Y,K,a,P,H)) ∨
    ((∃ i P, esp_entry(i,P,s)) ∧ ¬ Nm_tail_data_d(A,s) ∧
      ∀ y, y ∈ H ↔ ∃ i P, esp_entry(i,P,s) ∧ y ∈ P)⟫

private theorem nm_tail_op_l {A Y K H₀ : M.Domain} (fa : M.IsSetFunction I A) :
    M.IsClassFunctionOnTransfiniteSequences I (Nm_tail_op_d A Y K H₀) := by
  intro s ⟨α,oa,fs,ds⟩
  have empty : (∀ i P, ¬ Rd_entry_d i P s) ∨ ∃ i P, Rd_entry_d i P s := by
    classical
    exact (Classical.em _).elim Or.inr fun h => Or.inl fun i P ip => h ⟨i,P,ip⟩
  rcases empty with none | nonempty
  · exact ⟨H₀,Or.inl ⟨none,rfl⟩,fun H h => by
      rcases h with ⟨_,eq⟩ | ⟨i,P,a,_,ip,_,_⟩ | ⟨⟨i,P,ip⟩,_,_⟩
      · exact eq
      · exact (none i P ip).elim
      · exact (none i P ip).elim⟩
  by_cases hd : Nm_tail_data_d A s
  · obtain ⟨i,P,a,li,ip,ia⟩ := hd
    let φ : UnarySchema 4 := {
      code := closedₛ (Formula.existsMem (.bound 1) (.conj
        (Formula.existsMem (.bound 5) (fn0_m (.bound 5) .newest (.bound 1)))
        (rd_entry0_m (.bound 3) (.bound 1) .newest))) }
    let ρ : Env M 4 := ⟨fun i => [P,a,K,Y].get i,fun _ => P⟩
    have sat y : φ.denote ρ y ↔ ∃ f, M.mem f P ∧ (∃ C, M.mem C Y ∧ Fn0_d K C f) ∧ Rd_entry_d a y f := by
      simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,fn0_sat_l Z.1,rd_entry0_sat_l Z.1]
      rfl
    obtain ⟨H,hH⟩ := ZF.separation_exists_d Z φ ρ Y
    have ev : Nm_tail_eval_d Y K a P H := fun y => (hH y).trans (and_congr_right fun _ => sat y)
    have same : ∀ j Q b, Nm_tail_last_d s j → Rd_entry_d j Q s → Rd_entry_d j b A → j = i ∧ Q = P ∧ b = a := by
      intro j Q b lj jq jb
      have ji : j = i := by
        rcases li.2 j Q jq with h | h
        · rcases lj.2 i P ip with h' | h'
          · exact (KP.mem_irrefl_d (ZF.modelsKP Z) j ((oa.mem ((ds j).mpr ⟨Q,jq⟩)).transitive i h' j h)).elim
          · exact (KP.mem_irrefl_d (ZF.modelsKP Z) j (h' ▸ h)).elim
        · exact h
      subst j
      exact ⟨rfl,fs.2 i Q P jq ip,fa.2 i b a jb ia⟩
    refine ⟨H,Or.inr (Or.inl ⟨i,P,a,li,ip,ia,ev⟩),fun H' hh => ?_⟩
    rcases hh with ⟨none,_⟩ | ⟨j,Q,b,lj,jq,jb,e⟩ | ⟨_,no,_⟩
    · exact (none i P ip).elim
    · obtain ⟨rfl,rfl,rfl⟩ := same j Q b lj jq jb
      exact Z.1.eq_of_same_members H' H fun y => (e y).trans (ev y).symm
    · exact (no ⟨i,P,a,li,ip,ia⟩).elim
  · obtain ⟨D,ran⟩ := ZF.exists_range_of_setFunction Z I fs ds
    obtain ⟨H,hh⟩ := KP.exists_union (ZF.modelsKP Z) D
    have ru y : M.mem y H ↔ ∃ i P, Rd_entry_d i P s ∧ M.mem y P := (hh y).trans
      ⟨fun ⟨P,hP,yP⟩ => ((ran P).mp hP).imp fun i ip => ⟨P,ip,yP⟩,
        fun ⟨i,P,ip,yP⟩ => ⟨P,(ran P).mpr ⟨i,ip⟩,yP⟩⟩
    refine ⟨H,Or.inr (Or.inr ⟨nonempty,hd,ru⟩),fun H' h => ?_⟩
    rcases h with ⟨none,_⟩ | ⟨i,P,a,li,ip,ia,_⟩ | ⟨_,_,r⟩
    · obtain ⟨i,P,ip⟩ := nonempty
      exact (none i P ip).elim
    · exact (hd ⟨i,P,a,li,ip,ia⟩).elim
    · exact Z.1.eq_of_same_members H' H fun y => (r y).trans (ru y).symm

/-- 源侧返回像具有实际集合图，末指标也包含在图的定义域内。 -/
theorem nm_tail_ranges_l {A Y K H₀ ℓ : M.Domain} (fa : M.IsSetFunctionFromTo I A ℓ Y)
    (ol : M.IsOrdinal ℓ) :
    ∃ β F, M.SuccessorOf β ℓ ∧ M.IsSequenceOfLength I F β ∧
      (∀ o H, (∀ x, ¬ M.mem x o) → Rd_entry_d o H F → H = H₀) ∧
      (∀ i j a P H, M.SuccessorOf j i → Rd_entry_d i a A → Rd_entry_d i P F → Rd_entry_d j H F →
        Nm_tail_eval_d Y K a P H) ∧
      ∀ α H, M.IsLimitOrdinal α → Rd_entry_d α H F →
        ∀ y, M.mem y H ↔ ∃ i P, M.mem i α ∧ Rd_entry_d i P F ∧ M.mem y P := by
  let kp := ZF.modelsKP Z
  obtain ⟨β,succ⟩ := KP.exists_successor kp ℓ
  let ρ : Env M 4 := ⟨fun i => [A,Y,K,H₀].get i,fun _ => H₀⟩
  let φ : BinarySchema 4 := {
    code := closedₛ (nm_tail_op_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest)}
  have sat s H : φ.denote ρ s H ↔ Nm_tail_op_d A Y K H₀ s H := readₛ nm_tail_op_sat_l Z.1 ..
  have det : M.IsClassFunctionOnTransfiniteSequences I (φ.denote ρ) := by
    intro s hs
    obtain ⟨H,hH,un⟩ := nm_tail_op_l Z fa.1 s hs
    exact ⟨H,(sat s H).mpr hH,fun H' h => un H' ((sat s H').mp h)⟩
  obtain ⟨F,seq,rec⟩ := ZF.recursiveSequence_exists Z I ρ φ det (KP.successor_isOrdinal kp ol succ)
  have row i H (ih : Rd_entry_d i H F) : ∃ s, M.IsRestrictionOf I s F i ∧ Nm_tail_op_d A Y K H₀ s H := by
    obtain ⟨s,cut,h⟩ := rec i ((seq.2.2 i).mpr ⟨H,ih⟩) H ih
    exact ⟨s,cut,(sat s H).mp h⟩
  refine ⟨β,F,succ,seq,?_,?_,?_⟩
  · intro o H empty oh
    obtain ⟨s,cut,hs⟩ := row o H oh
    rcases hs with ⟨_,eq⟩ | ⟨i,P,a,_,ip,_,_⟩ | ⟨⟨i,P,ip⟩,_,_⟩
    · exact eq
    · exact (empty i ((cut.2 i P).mp ip).1).elim
    · exact (empty i ((cut.2 i P).mp ip).1).elim
  · intro i j a P H js ia iP jH
    obtain ⟨s,cut,hs⟩ := row j H jH
    have ip := (cut.2 i P).mpr ⟨js.predecessor_mem,iP⟩
    have li : Nm_tail_last_d s i := ⟨⟨P,ip⟩,fun v B vb =>
      ((js v).mp ((cut.2 v B).mp vb).1).elim Or.inl (fun e => Or.inr (Z.1.eq_of_same_members v i e))⟩
    rcases hs with ⟨no,_⟩ | ⟨v,Q,b,lv,vq,vb,eval⟩ | ⟨_,no,_⟩
    · exact (no i P ip).elim
    · have eq : v = i := by
        rcases li.2 v Q vq with lt | eq
        · rcases lv.2 i P ip with gt | eq
          · exact (KP.mem_irrefl_d kp v
              (((seq.1.mem ((seq.2.2 j).mpr ⟨H,jH⟩)).mem ((cut.2 v Q).mp vq).1).transitive i gt v lt)).elim
          · exact (KP.mem_irrefl_d kp i (eq.symm ▸ lt)).elim
        · exact eq
      subst v
      exact (seq.2.1.2 i Q P ((cut.2 i Q).mp vq).2 iP) ▸ (fa.1.2 i b a vb ia) ▸ eval
    · exact (no ⟨i,P,a,li,ip,ia⟩).elim
  · intro α H lim αH y
    obtain ⟨s,cut,hs⟩ := row α H αH
    rcases hs with ⟨none,_⟩ | ⟨i,P,a,li,ip,_,_⟩ | ⟨_,_,r⟩
    · obtain ⟨i,iα⟩ := lim.2.1
      obtain ⟨P,iP⟩ := (seq.2.2 i).mp (seq.1.transitive α ((seq.2.2 α).mpr ⟨H,αH⟩) i iα)
      exact (none i P ((cut.2 i P).mpr ⟨iα,iP⟩)).elim
    · have iα := ((cut.2 i P).mp ip).1
      obtain ⟨j,jα,ij⟩ := lim.2.2 i iα
      obtain ⟨Q,jQ⟩ := (seq.2.2 j).mp (seq.1.transitive α ((seq.2.2 α).mpr ⟨H,αH⟩) j jα)
      rcases li.2 j Q ((cut.2 j Q).mpr ⟨jα,jQ⟩) with ji | eq
      · exact (KP.mem_irrefl_d kp i ((lim.1.mem iα).transitive j ji i ij)).elim
      · exact (KP.mem_irrefl_d kp i (eq ▸ ij)).elim
    · exact (r y).trans (exists_congr fun i => ⟨fun ⟨P,ip,h⟩ => ⟨P,((cut.2 i P).mp ip).1,((cut.2 i P).mp ip).2,h⟩,
        fun ⟨P,hi,ip,h⟩ => ⟨P,(cut.2 i P).mpr ⟨hi,ip⟩,h⟩⟩)

end YesMetaZFC.SetTheory.LargeCardinal

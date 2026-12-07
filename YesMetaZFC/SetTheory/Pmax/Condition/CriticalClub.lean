import YesMetaZFC.SetTheory.Ideal.Club
import YesMetaZFC.SetTheory.Card.Cofinality.Basic
import YesMetaZFC.SetTheory.Ord.DefinableMinimum
import YesMetaZFC.SetTheory.Ord.Arithmetic.Recursion
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Construction

/-! # 连续临界点列的实际闭无界值域 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Ideal
universe u
variable {M : Structure.{u}}

section KP
variable (kp : M.Models KP)
local_alias "I" => kp_pair_l kp

/-- 用内部首达指标从实际连续共尾列取得闭无界集。 -/
theorem co_critical_club_kp_l {Ω F : M.Domain}
    (seq : M.IsCofinalOrdinalSequence I F Ω Ω) (cont : M.IsContinuousOrdinalSequence I F Ω) :
    ∃ C, M.IsRangeOf I C F ∧ Oc_club_d Ω C := by
  classical
  have fs := seq.isIncreasing.1.1
  have oΩ := seq.isLimitOrdinal.1
  obtain ⟨C,range⟩ := rd_fun_exists_l kp .range F F F
  have cof := seq.range_isCofinalSubset kp.1 range
  refine ⟨C,range,⟨cof.2.1,?_⟩,fun a => (cof.2.2 a).mp⟩
  intro a aΩ acc
  let ρ : Env M 3 := ⟨fun i => [Ω,F,a].get i,fun _ => Ω⟩
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 1) (.conj (rd_entry0_m (.bound 1) .newest (.bound 3))
      (.neg (.mem .newest (.bound 4))))
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (.neg (.mem ..))) }
  have sat i : φ.toUnarySchema.denote ρ i ↔ ∃ v, M.mem v Ω ∧ Rd_entry_d i v F ∧ ¬ M.mem v a := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_existsMem_iff,Formula.satisfies_neg_iff,rd_entry0_sat_l kp.1]
    rfl
  obtain ⟨A,cut⟩ := KP.separation_exists_d kp φ ρ Ω
  have read i : M.mem i A ↔ M.mem i Ω ∧ ∃ v, M.mem v Ω ∧ Rd_entry_d i v F ∧ ¬ M.mem v a :=
    (cut i).trans (and_congr_right fun _ => sat i)
  obtain_dep ⟨v,vC,av⟩ := (cof.2.2 a).mp aΩ
  obtain ⟨i,iv⟩ := (range v).mp vC
  have iΩ := (fs.2.2 i).mpr ⟨v,iv⟩
  obtain_dep ⟨k,hk,first⟩ := oΩ.wellOrder.least A (fun i hi => ((read i).mp hi).1)
    ⟨i,(read i).mpr ⟨iΩ,v,seq.value_mem iΩ iv,iv,fun va => KP.mem_irrefl_d kp a ((oΩ.mem aΩ).transitive v va a av)⟩⟩
  obtain_dep ⟨kΩ,b,_,kb,ba⟩ := (read k).mp hk
  have ok := oΩ.mem kΩ
  have earlier {j v} (jk : M.mem j k) (jv : Rd_entry_d j v F) : M.mem v a :=
    Classical.byContradiction fun h => by
      have jΩ := oΩ.transitive k kΩ j jk
      rcases first j ((read j).mpr ⟨jΩ,v,seq.value_mem jΩ jv,jv,h⟩) with eq | kj
      · exact KP.mem_irrefl_d kp j ((eq j).mp jk)
      · exact KP.mem_irrefl_d kp k ((oΩ.mem kΩ).transitive j jk k kj)
  have low_index {j v} (jv : Rd_entry_d j v F) (va : M.mem v a) : M.mem j k := by
    have jΩ := (fs.2.2 j).mpr ⟨v,jv⟩
    rcases oΩ.wellOrder.linear.compare j jΩ k kΩ with eq | jk | kj
    · have eq' := kp.1.eq_of_same_members j k eq
      exact (ba (fs.2.1.2 k v b (eq' ▸ jv) kb ▸ va)).elim
    · exact jk
    · exact (ba ((oΩ.mem aΩ).transitive v va b (seq.isIncreasing.2 k kΩ j jΩ kj b v kb jv))).elim
  rcases oΩ.wellOrder.linear.compare a aΩ b (seq.value_mem kΩ kb) with eq | ab | hba
  · exact (kp.1.eq_of_same_members a b eq).symm ▸ (range b).mpr ⟨k,kb⟩
  · rcases ok.classify kp.1 with zero | ⟨j,_,succ⟩ | lim
    · obtain_dep ⟨v,va,vC⟩ := acc.1
      obtain ⟨i,iv⟩ := (range v).mp vC
      exact (zero i (low_index iv va)).elim
    · have jΩ := oΩ.transitive k kΩ j succ.predecessor_mem
      obtain ⟨v,jv⟩ := (fs.2.2 j).mp jΩ
      obtain_dep ⟨w,wa,vw,wC⟩ := acc.2 v (earlier succ.predecessor_mem jv)
      obtain ⟨i,iw⟩ := (range w).mp wC
      rcases (succ i).mp (low_index iw wa) with ij | eq
      · have wv := seq.isIncreasing.2 i ((fs.2.2 i).mpr ⟨w,iw⟩) j jΩ ij w v iw jv
        exact (KP.mem_irrefl_d kp v ((oΩ.mem (seq.value_mem jΩ jv)).transitive w wv v vw)).elim
      · have eq' := kp.1.eq_of_same_members i j eq
        exact (KP.mem_irrefl_d kp v (fs.2.1.2 j w v (eq' ▸ iw) jv ▸ vw)).elim
    · obtain_dep ⟨g,V,cut,rng,uni⟩ := cont.2 k kΩ b ⟨lim,kb⟩
      obtain_dep ⟨v,vV,av⟩ := (uni a).mp ab
      obtain ⟨j,jv⟩ := (rng v).mp vV
      obtain ⟨jk,jf⟩ := (cut.2 j v).mp jv
      exact (KP.mem_irrefl_d kp a ((oΩ.mem aΩ).transitive v (earlier jk jf) a av)).elim
  · exact (ba hba).elim

end KP

theorem co_critical_club_l (Z : M.Models ZF) {Ω F : M.Domain}
    (seq : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) F Ω Ω)
    (cont : M.IsContinuousOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) F Ω) :
    ∃ C, M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) C F ∧ Oc_club_d Ω C :=
  co_critical_club_kp_l (ZF.modelsKP Z) seq cont

end YesMetaZFC.SetTheory.Pmax

import YesMetaZFC.SetTheory.Ord.Arithmetic.Comparison
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Branch

/-! # 实际序数区间的尾段编号 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

structure Il_tail_index_d (α k z β F : M.Domain) : Prop where
  ordinal : M.IsOrdinal β
  graph : Fn0_d β α F
  root : Rd_entry_d z k F
  later : ∀ u j, Rd_entry_d u j F → k = j ∨ M.mem k j
  cover : ∀ j, M.mem j α → (k = j ∨ M.mem k j) → ∃ u, M.mem u β ∧ Rd_entry_d u j F
  order : ∀ u v i j, Rd_entry_d u i F → Rd_entry_d v j F → (M.mem u v ↔ M.mem i j)
  injective : ∀ u v j, Rd_entry_d u j F → Rd_entry_d v j F → u = v
  successor : ∀ u v i j, Rd_entry_d u i F → Rd_entry_d v j F → M.SuccessorOf v u → M.SuccessorOf j i
  limit : ∀ u j, Rd_entry_d u j F → M.IsLimitOrdinal u → M.IsLimitOrdinal j

/-- 从指定阶段到末阶段（含末阶段）的编号是实际序数加法图。
    尾史末阶段的编号至多是原末阶段的序数。 -/
theorem il_ordinal_tail_l (Z : M.Models ZF) {α γ k z : M.Domain} (oγ : M.IsOrdinal γ)
    (ender : M.SuccessorOf α γ) (hk : M.mem k γ) (hz : ∀ x, ¬ M.mem x z) :
    ∃ β δ F, M.SuccessorOf β δ ∧ (δ = γ ∨ M.mem δ γ) ∧ Il_tail_index_d α k z β F ∧ Rd_entry_d δ γ F := by
  let kp := ZF.modelsKP Z
  let I := kp_pair_l kp
  have ok := oγ.mem hk
  have oα := KP.successor_isOrdinal kp oγ ender
  obtain ⟨δ,addδ,_⟩ := ZF.ordinalAddition_existsUnique_rightRemainder Z I ok oγ hk
  have oδ : M.IsOrdinal δ := by
    obtain ⟨_,h,_⟩ := addδ
    exact h.1.1
  obtain ⟨β,endβ⟩ := KP.exists_successor kp δ
  have oβ := KP.successor_isOrdinal kp oδ endβ
  have addβ : M.IsOrdinalAddition I α k β := (ZF.ordinalAddition_successor_iff Z I oδ endβ).mpr ⟨γ,addδ,ender⟩
  have leδ := ZF.ordinalAddition_right_eq_or_mem Z I ok oδ addδ
  let ρ : Env M 1 := ⟨fun _ => k,fun _ => k⟩
  let φ := BinarySchema.ordinalAddition kpair_convention_l
  have sat u j : φ.denote ρ u j ↔ M.IsOrdinalAddition I j k u :=
    BinarySchema.denote_ordinalAddition_iff I Z.1 ρ u j
  have add u (hu : M.mem u β) j (h : M.IsOrdinalAddition I j k u) : M.mem j α :=
    (ZF.ordinalAddition_values_mem_iff Z I ok (oβ.mem hu) oβ h addβ).mpr hu
  obtain ⟨F,hF,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := β) (target := α)
    (fun u hu => (ZF.ordinalAddition_existsUnique Z I k (oβ.mem hu)).imp fun _ h => (sat u _).mpr h.1)
    (fun u hu i j hi hj => by
      obtain ⟨_,_,unique⟩ := ZF.ordinalAddition_existsUnique Z I k (oβ.mem hu)
      exact (unique i ((sat u i).mp hi)).trans (unique j ((sat u j).mp hj)).symm)
    (fun u j hu hj => add u hu j ((sat u j).mp hj))
  have fn := fn0_of_function_l kp hF
  have val u j : Rd_entry_d u j F ↔ M.mem u β ∧ M.IsOrdinalAddition I j k u :=
    (read u j).trans (and_congr Iff.rfl (sat u j))
  have order u v i j (ui : Rd_entry_d u i F) (vj : Rd_entry_d v j F) :
      M.mem u v ↔ M.mem i j :=
    (ZF.ordinalAddition_values_mem_iff Z I ok (oβ.mem (fn.bound_l ui).1) (oβ.mem (fn.bound_l vj).1)
       ((val _ _).mp ui).2 ((val _ _).mp vj).2).symm
  have root : Rd_entry_d z k F := by
    have zβ := oβ.empty_mem_of_nonempty kp ⟨δ,endβ.predecessor_mem⟩ hz
    exact (val z k).mpr ⟨zβ,(ZF.ordinalAddition_zero_iff Z I hz).mpr rfl⟩
  refine ⟨β,δ,F,endβ,leδ,⟨oβ,fn,root,?_,?_,order,?_,?_,?_⟩,
    (val δ γ).mpr ⟨endβ.predecessor_mem,addδ⟩⟩
  · intro u j uj
    obtain ⟨hu,hj⟩ := (val u j).mp uj
    exact ZF.ordinalAddition_left_eq_or_mem Z I (oβ.mem hu) hj
  · intro j hj later
    rcases later with rfl | h
    · exact ⟨z,(fn.bound_l root).1,root⟩
    · obtain ⟨u,hu,_⟩ := ZF.ordinalAddition_existsUnique_rightRemainder Z I ok (oα.mem hj) h
      have ou : M.IsOrdinal u := by
        obtain ⟨_,H,_⟩ := hu
        exact H.1.1
      have uβ := (ZF.ordinalAddition_values_mem_iff Z I ok ou oβ hu addβ).mp hj
      exact ⟨u,uβ,(val _ _).mpr ⟨uβ,hu⟩⟩
  · intro u v j uj vj
    exact ZF.ordinalAddition_right_injective Z I ok (oβ.mem (fn.bound_l uj).1) (oβ.mem (fn.bound_l vj).1)
      ((val _ _).mp uj).2 ((val _ _).mp vj).2
  · intro u v i j ui vj s
    have ou := oβ.mem (fn.bound_l ui).1
    obtain ⟨t,at',st⟩ := (ZF.ordinalAddition_successor_iff Z I ou s).mp ((val _ _).mp vj).2
    obtain ⟨_,_,unique⟩ := ZF.ordinalAddition_existsUnique Z I k ou
    exact ((unique t at').trans (unique i ((val _ _).mp ui).2).symm) ▸ st
  · intro u j uj lu
    obtain ⟨S,range,union⟩ := (ZF.ordinalAddition_limit_iff Z I lu).mp ((val _ _).mp uj).2
    have oj := oα.mem (fn.bound_l uj).2
    have zu := lu.1.empty_mem_of_nonempty kp lu.2.1 hz
    refine ⟨oj,⟨k,(order z u k j root uj).mp zu⟩,?_⟩
    intro x xj
    obtain ⟨y,yS,xy⟩ := (union x).mp xj
    obtain ⟨v,vu,yadd⟩ := (range y).mp yS
    exact ⟨y,(ZF.ordinalAddition_values_mem_iff Z I ok (lu.1.mem vu) lu.1 yadd
      ((val _ _).mp uj).2).mpr vu,xy⟩

end YesMetaZFC.SetTheory.Pmax

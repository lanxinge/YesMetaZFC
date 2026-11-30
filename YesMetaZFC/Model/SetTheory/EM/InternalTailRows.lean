import YesMetaZFC.Model.SetTheory.EM.InternalTailHomogeneity
import YesMetaZFC.SetTheory.Card.Cofinality.OmegaAddition
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.LargeMeasureOrder

/-! # 内部尾列的序数运算 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 实际拼接保留两段的递增性，并精确读取首段、尾段的坐标。 -/
theorem ep_join_l (z : M.Models ZF) {ω H h n a v : M.Domain}
    (hw : M.IsOmega ω) (hh : M.mem h ω) (hn : M.mem n ω)
    (ha : Ep_tuple_d (kp_pair_l (ZF.modelsKP z)) h H a)
    (hv : Ep_tuple_d (kp_pair_l (ZF.modelsKP z)) n H v)
    (sep : ∀ i j x y, Rd_entry_d i x a → Rd_entry_d j y v → M.mem x y) :
    ∃ k s, M.mem k ω ∧ M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP z)) k h n ∧
      Ep_tuple_d (kp_pair_l (ZF.modelsKP z)) k H s ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP z)) a s h ∧ Fs_tail_d (kp_pair_l (ZF.modelsKP z)) h n s v := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  have fa := fn0_function_l kp ha.1
  have fv := fn0_function_l kp hv.1
  have ho := hw.members_areOrdinals kp h hh
  have no := hw.members_areOrdinals kp n hn
  obtain ⟨k,s,hk,add,fs,head,tail⟩ := ZF.fseq_join_l I z hw hh hn fa fv
  have parts {i x} (ix : Rd_entry_d i x s) : Rd_entry_d i x a ∨
      ∃ j, Rd_entry_d j x v ∧ M.IsOrdinalAddition I i h j := by
    rcases (ZF.ordinalAddition_mem_iff z I no add).mp (fs.input_mem_of_pairMember ix) with hi | ⟨j,hj,ij⟩
    · exact Or.inl ((head.2 i x).mpr ⟨hi,ix⟩)
    · exact Or.inr ⟨j,(tail.2 j x).mpr ⟨hj,i,ij,ix⟩,ij⟩
  refine ⟨k,s,hk,add,⟨fn0_of_function_l kp fs,⟨⟨⟨hw.members_areOrdinals kp k hk,fs.1,fs.2.1⟩,?_⟩,?_⟩⟩,head,tail⟩
  · intro i _ x ix
    exact (parts ix).elim (fun ix => ha.2.1.2 i (fa.input_mem_of_pairMember ix) x ix)
      (fun ⟨j,jx,_⟩ => hv.2.1.2 j (fv.input_mem_of_pairMember jx) x jx)
  · intro i _ j _ ij x y ix jy
    rcases parts ix with ix | ⟨i',ix',ia⟩ <;> rcases parts jy with jy | ⟨j',jy',ja⟩
    · exact ha.2.2 i (fa.input_mem_of_pairMember ix) j (fa.input_mem_of_pairMember jy) ij x y ix jy
    · exact sep i j' x y ix jy'
    · have ji := ZF.ordinalAddition_left_member_mem_value z I ho (no.mem (fv.input_mem_of_pairMember ix'))
          (fa.input_mem_of_pairMember jy) ia
      exact (KP.mem_irrefl_d kp i (((hw.members_areOrdinals kp k hk).mem (fs.input_mem_of_pairMember ix)).transitive
        j ji i ij)).elim
    · have ih := fv.input_mem_of_pairMember ix'
      have jh := fv.input_mem_of_pairMember jy'
      have lt : M.mem i' j' := by
        rcases no.wellOrder.linear.compare i' ih j' jh with eq | lt | gt
        · have e := z.1.eq_of_same_members i' j' eq
          obtain ⟨_,_,unique⟩ := ZF.ordinalAddition_existsUnique z I h (no.mem jh)
          have same := (unique i (e ▸ ia)).trans (unique j ja).symm
          exact (KP.mem_irrefl_d kp j (same ▸ ij)).elim
        · exact lt
        · have ji := (ZF.ordinalAddition_isNormalOrdinalFunction z I ho).2.1 j' i' (no.mem jh)
              (no.mem ih) gt j i ja ia
          exact (KP.mem_irrefl_d kp i (((hw.members_areOrdinals kp k hk).mem (fs.input_mem_of_pairMember ix)).transitive
            j ji i ij)).elim
      exact hv.2.2 i' ih j' jh lt x y ix' jy'

/-- 在极限序数内取实际长度为 n 的区间，随后沿任一递增图读出序数列。 -/
theorem ep_run_l (z : M.Models ZF) {ω κ β H e δ n : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal β) (sub : M.MemberSubset β κ)
    (hd : M.mem δ β) (hn : M.mem n ω)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) e κ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP z)) e κ) :
    ∃ t, Ep_tuple_d (kp_pair_l (ZF.modelsKP z)) n H t ∧ ∀ i x,
      Rd_entry_d i x t ↔ M.mem i n ∧ ∃ j, M.mem j β ∧
        M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP z)) j δ i ∧ Rd_entry_d j x e := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  let φ : BinarySchema 1 := { code := closedₛ Formula.isOrdinalAddition kpair_convention_l .newest (.bound 2) (.bound 1) }
  let ρ : Env M 1 := ⟨fun _ => δ,fun _ => δ⟩
  have sat i j : φ.denote ρ i j ↔ M.IsOrdinalAddition I j δ i :=
    readₛ Formula.satisfies_isOrdinalAddition_iff I z.1 ..
  have io i (hi : M.mem i n) := (hw.members_areOrdinals kp n hn).mem hi
  obtain ⟨f,ff,graph⟩ := ZF.exists_setFunctionFromTo_of_denote z I φ ρ (source := n) (target := β)
    (fun i hi => (ZF.ordinalAddition_existsUnique z I δ (io i hi)).imp fun j hj => (sat i j).mpr hj.1)
    (fun i hi x y hx hy => by
      obtain ⟨_,_,u⟩ := ZF.ordinalAddition_existsUnique z I δ (io i hi)
      exact (u x ((sat i x).mp hx)).trans (u y ((sat i y).mp hy)).symm)
    (fun i x hi hx => ZF.oa_finite_bound_l z I hw lim hd
      ((hw.isOrdinal kp).transitive n hn i hi) ((sat i x).mp hx))
  obtain ⟨t,ft,comp⟩ := ZF.exists_compositionFunction z I (ff.mono_target_l I sub) en
  have read i x : Rd_entry_d i x t ↔ M.mem i n ∧ ∃ j, M.mem j β ∧ M.IsOrdinalAddition I j δ i ∧ Rd_entry_d j x e := by
    refine (comp i x).trans ⟨?_,?_⟩
    · rintro ⟨_,j,ij,jx⟩
      have h := (graph i j).mp ij
      exact ⟨h.1,j,ff.output_mem_of_pairMember ij,(sat i j).mp h.2,jx⟩
    · rintro ⟨hi,j,_,add,jx⟩
      exact ⟨hi,j,(graph i j).mpr ⟨hi,(sat i j).mpr add⟩,jx⟩
  refine ⟨t,⟨fn0_of_function_l kp ft,⟨⟨⟨hw.members_areOrdinals kp n hn,ft.1,ft.2.1⟩,?_⟩,?_⟩⟩,read⟩
  · intro i _ x ix
    obtain ⟨_,j,hj,_,jx⟩ := (read i x).mp ix
    exact inc.1.2 j (sub j hj) x jx
  · intro i hi j hj ij x y ix jy
    obtain ⟨_,a,ha,ia,ax⟩ := (read i x).mp ix
    obtain ⟨_,b,hb,jb,by₀⟩ := (read j y).mp jy
    have ab := (ZF.ordinalAddition_isNormalOrdinalFunction z I (lim.1.mem hd)).2.1 i j (io i hi) (io j hj) ij a b ia jb
    exact inc.2 a (sub a ha) b (sub b hb) ab x y ax by₀

end YesMetaZFC.SetTheory.Internal

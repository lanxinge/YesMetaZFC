import YesMetaZFC.SetTheory.Descriptive.Tree.TreeTail
import YesMetaZFC.SetTheory.Ord.Normal

/-! # 内部有限递增列的首尾分解

首元及重新编号的尾列直接由实际有限列构造取得。长度在模型内部恢复，
因此同时覆盖全部内部自然数；不以外部标准长度归纳替代内部有限元。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 后继长度的递增列实际拆为首元和指定长度的递增尾列。 -/
theorem increasing_cons_tail_l {ω z n m H t : M.Domain} (hω : M.IsOmega ω)
    (hz : ∀ x, ¬ M.mem x z) (hn : M.mem n ω) (hm : M.SuccessorOf m n)
    (ht : Fn0_d m H t) (hi : M.IsIncreasingOrdinalSequence I t m) :
    ∃ α s, M.mem α H ∧ Fn0_d n H s ∧ M.IsIncreasingOrdinalSequence I s n ∧
      Cons_d I z α s t ∧ ∀ i x, Rd_entry_d i x s → M.mem α x := by
  have hKP := ZF.modelsKP hZF
  have no := hω.members_areOrdinals hKP n hn
  obtain ⟨m', hm', hmω⟩ := hω.1.2 n hn
  have e := Structure.SuccessorOf.eq hZF.1 hm' hm
  subst m'
  have ft := fn0_function_l hKP ht
  obtain ⟨A, hA⟩ := ZF.fseq_space_exists_l I hZF hω H
  rcases cons_cases_l I hZF hω hA hz ((hA t).mpr ⟨m, hmω, ft⟩) with e | ⟨α, s, hα, hs, hc⟩
  · subst t
    obtain ⟨x, _, p, _, hp⟩ := ht.2.1 n hm.predecessor_mem
    exact (hz p hp).elim
  obtain ⟨l, hl, fs⟩ := (hA s).mp hs
  -- 由同一原列的定义域唯一性和后继单射性，恢复题设指定的尾长 n。
  obtain ⟨k, _, hkl, fk⟩ := cons_type_l I hZF hω hz hα hl fs hc
  have e := fk.2.1.eq hZF.1 ft.2.1
  subst k
  have e := Structure.SuccessorOf.predecessor_eq hZF.1 no hm hkl
  subst l
  have tail := fn0_of_function_l hKP fs
  have next i (hin : M.mem i n) : ∃ j, M.mem j m ∧ M.SuccessorOf j i := by
    obtain ⟨j, hj, _⟩ := hω.1.2 i (hω.transitive hKP n hn i hin)
    refine ⟨j, ?_, hj⟩
    exact (tree_successor_le_l hZF hω hn hin hj).elim
      (fun e => e.symm ▸ hm.predecessor_mem) (fun hjn => (hm j).mpr (Or.inl hjn))
  have lift i j x (hji : M.SuccessorOf j i) (hx : Rd_entry_d i x s) : Rd_entry_d j x t :=
    (hc.2 j x).mpr (Or.inr ⟨i, hx, hji⟩)
  have inc : M.IsIncreasingOrdinalSequence I s n := by
    refine ⟨⟨⟨no, fs.1, fs.2.1⟩, ?_⟩, ?_⟩
    · intro i hin x hx
      obtain ⟨j, hj, hji⟩ := next i hin
      exact hi.1.2 j hj x (lift i j x hji hx)
    · intro i hin j hjn hij x y hix hjy
      obtain ⟨k, hk, hki⟩ := next i hin
      obtain ⟨l, hl, hlj⟩ := next j hjn
      have hkl : M.mem k l :=
        (tree_successor_le_l hZF hω (hω.transitive hKP n hn j hjn) hij hki).elim
          (fun e => e.symm ▸ hlj.predecessor_mem) (fun hkj => (hlj k).mpr (Or.inl hkj))
      exact hi.2 k hk l hl hkl x y (lift i k x hki hix) (lift j l y hlj hjy)
  refine ⟨α, s, hα, tail, inc, hc, fun i x hx => ?_⟩
  obtain ⟨j, hj, hji⟩ := next i (tail.bound_l hx).1
  have jω := hω.transitive hKP m hmω j hj
  have hzj := Structure.IsOrdinal.empty_mem_of_nonempty hKP
    (hω.members_areOrdinals hKP j jω) ⟨i, hji.predecessor_mem⟩ hz
  have hzm := (hω.members_areOrdinals hKP m hmω).transitive j hj z hzj
  exact hi.2 z hzm j hj hzj α x ((hc.2 z α).mpr (Or.inl ⟨rfl, rfl⟩)) (lift i j x hji hx)

/-- 在递增尾列前插入严格较小的序数，实际得到后继长度的递增列。 -/
theorem increasing_cons_exists_l {ω z n H α s : M.Domain} (hω : M.IsOmega ω)
    (hz : ∀ x, ¬ M.mem x z) (hn : M.mem n ω) (hα : M.mem α H) (hαo : M.IsOrdinal α)
    (hs : Fn0_d n H s) (hi : M.IsIncreasingOrdinalSequence I s n)
    (above : ∀ i x, Rd_entry_d i x s → M.mem α x) :
    ∃ m t, M.mem m ω ∧ M.SuccessorOf m n ∧ Fn0_d m H t ∧
      M.IsIncreasingOrdinalSequence I t m ∧ Cons_d I z α s t := by
  have hKP := ZF.modelsKP hZF
  obtain ⟨m, t, hm, hmn, ft, hc⟩ := cons_exists_l I hZF hω hz hα hn (fn0_function_l hKP hs)
  refine ⟨m, t, hm, hmn, fn0_of_function_l hKP ft, ?_, hc⟩
  refine ⟨⟨⟨hω.members_areOrdinals hKP m hm, ft.1, ft.2.1⟩, ?_⟩, ?_⟩
  · intro j _ x hx
    rcases (hc.2 j x).mp hx with ⟨_, rfl⟩ | ⟨i, hi', _⟩
    · exact hαo
    · exact hi.1.2 i (hs.bound_l hi').1 x hi'
  · intro j _ k _ hjk x y hjx hky
    rcases (hc.2 j x).mp hjx with ⟨rfl, rfl⟩ | ⟨i, hix, hji⟩
    · rcases (hc.2 k y).mp hky with ⟨rfl, _⟩ | ⟨l, hly, _⟩
      · exact (hz _ hjk).elim
      · exact above l y hly
    · rcases (hc.2 k y).mp hky with ⟨rfl, _⟩ | ⟨l, hly, hkl⟩
      · exact (hz j hjk).elim
      · have hil : M.mem i l := by
          rcases (hkl j).mp hjk with hjl | eq
          · exact (hi.1.1.1.mem (hs.bound_l hly).1).transitive j hjl i hji.predecessor_mem
          · exact hZF.1.eq_of_same_members j l eq ▸ hji.predecessor_mem
        exact hi.2 i (hs.bound_l hix).1 l (hs.bound_l hly).1 hil x y hix hly

end YesMetaZFC.SetTheory.LargeCardinal

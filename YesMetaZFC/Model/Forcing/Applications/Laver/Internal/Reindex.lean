import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Spectrum

/-! # 由内部共尾列拉回新鲜读数 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset
variable {I : kpair_convention_l.Interpretation M} {ω κ B X C p : M.Domain}

variable (I) in
set_predicate Lr_inverse_d / lr_inverse_m (f R e i j) in M using I :=
  ⟪Formula.satisfies_orderedPairMem_iff(j, i, f) ∨ (i ∉ R ∧ Formula.satisfies_extensionalEq_iff_eq(j, e))⟫

/-- 共尾列的像上取逆，其余位置取零。这个满射把每段真前缀送入一个内部有限段。 -/
theoremₛ cofinal_index_l (z : M.Models ZF) (o : M.IsOmega ω) (cf : M.IsCofinality I ω κ) :
    ∃ r, M.IsSetFunctionFromTo I r κ ω ∧ M.IsSetSurjectiveOnto I r κ ω ∧
      ∀ a, M.mem a κ → ∃ n, M.mem n ω ∧ ∀ i j, M.mem i a → M.PairMember I i j r → M.mem j n := by
  obtain ⟨f, h⟩ := cf.hasCofinalSequence
  have inj := h.isSetInjectionFromTo z I
  obtain ⟨R, ranges, cover⟩ := h.isLimit.2.2
  obtain ⟨e, empty, zero⟩ := o.1.1
  letₛ (point) r := ⟪i ∈ κ ↦ j ∈ ω | Lr_inverse_d(f, R, e, i, j)⟫ using I with fn, graph
  case value =>
    intro i _
    by_cases b : M.mem i R
    · obtain ⟨j, g⟩ := (ranges i).mp b
      refine ⟨j, inj.1.input_mem_of_pairMember g, Or.inl g, ?_⟩
      intro l u
      exact inj.2 j l i g (u.resolve_right fun a => a.1 b)
    · refine ⟨e, zero, Or.inr ⟨b, rfl⟩, ?_⟩
      intro l u
      exact (u.resolve_left fun g => b ((ranges i).mpr ⟨l, g⟩)).2.symm
  refine ⟨r, fn, ?_, ?_⟩
  · intro j m
    obtain ⟨i, a, y⟩ := inj.1.2.2 j m
    exact ⟨i, a, (graph i j).mpr ⟨a, Or.inl y⟩⟩
  · intro a m
    obtain ⟨v, g, av⟩ := (cover a).mp m
    obtain ⟨n, y⟩ := (ranges v).mp g
    have wn := inj.1.input_mem_of_pairMember y
    obtain ⟨b, sn, wb⟩ := o.1.2 n wn
    refine ⟨b, wb, ?_⟩
    intro i j ia ij
    have wj := fn.output_mem_of_pairMember ij
    have ow := o.isOrdinal (ZF.modelsKP z)
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) (ow.mem wj) (ow.mem wn) with rfl | jn | nj
    · exact succ_mem_l sn
    · exact succ_sub_l sn _ jn
    rcases ((graph i j).mp ij).2 with x | ⟨_, rfl⟩
    · have iv := (h.1.1.mem (inj.1.output_mem_of_pairMember y)).transitive a av i ia
      exact (KP.mem_irrefl_d (ZF.modelsKP z) i
        ((h.1.1.mem (inj.1.output_mem_of_pairMember x)).transitive v
          (h.isIncreasing.2 n wn j wj nj _ _ y x) i iv)).elim
    · exact (empty n nj).elim

/-- 经一个读数满射重编号。正则性逐位反射，整张图的决定性由满性反射。 -/
theoremₛ Lv_fresh_d.reindex_l {r} (z : M.Models ZF) (a : Lv_fresh_d M B ω X C p)
    (fn : M.IsSetFunctionFromTo I r κ ω) (onto : M.IsSetSurjectiveOnto I r κ ω)
    (bounded : ∀ d, M.mem d κ → ∃ n, M.mem n ω ∧
      ∀ i j, M.mem i d → M.PairMember I i j r → M.mem j n)
    (ord : M.IsOrdinal κ) : ∃ Y, Lv_fresh_d M B κ X Y p := by
  let K := kpair_interpretation_l M z.1 (KP.exists_pair (ZF.modelsKP z))
  letₛ D := ⟪κ × X⟫ using K
  letₛ Y := ⟪Q, u ∈ (B ∪ D as W) | Q ∈ B ∧ u ∈ D ∧
    ∃ i x, kpair_sat_l(u, i, x) ∧ ∃ j,
      Formula.satisfies_orderedPairMem_iff[I] (i, j, r) ∧ Lc_val_d(C, Q, j, x)⟫ using K with hY, g
  have label := table_l z (P := fun Q i x => ∃ j, M.PairMember I i j r ∧ Lc_val_d M C Q j x)
    hD hW g
  have read {T i j x} (m : M.mem T B) (u : T ⊑ p) (y : M.PairMember I i j r) :
      Lc_val_d M Y T i x ↔ Lc_val_d M C T j x := by
    rw [label]
    constructor
    · rintro ⟨_, _, _, l, f, h⟩
      exact fn.1.2 i l j f y ▸ h
    · intro h
      exact ⟨m, fn.input_mem_of_pairMember y, ((a.1.2.2 T m u).1 j x h).2, j, y, h⟩
  refine ⟨Y, ⟨a.1.1, ?_, ?_⟩, ?_, ?_⟩
  · intro T t Q q v i x h
    obtain ⟨_, b, c, j, l, f⟩ := (label T i x).mp h
    exact (label Q i x).mpr ⟨q, b, c, j, l, a.1.down t q v f⟩
  · intro T t u
    have row := a.1.2.2 T t u
    refine ⟨fun i x h => ⟨((label T i x).mp h).2.1, ((label T i x).mp h).2.2.1⟩, ?_, ?_, ?_⟩
    · intro i x y f g
      obtain ⟨_, _, _, j, e, v⟩ := (label T i x).mp f
      exact row.2.1 j x y v ((read t u e).mp g)
    · intro i m
      obtain ⟨j, n, e⟩ := fn.2.2 i m
      obtain ⟨Q, q, v, x, h⟩ := row.2.2.1 j n
      exact ⟨Q, q, v, x, (read q (sub_trans_l v u) e).mpr h⟩
    · intro i m x l d
      obtain ⟨j, n, e⟩ := fn.2.2 i m
      apply (read t u e).mpr
      apply row.2.2.2 j n x l
      intro P b v
      obtain ⟨Q, q, w, h⟩ := d P b v
      exact ⟨Q, q, w, (read q (sub_trans_l w (sub_trans_l v u)) e).mp h⟩
  · intro d m T t v
    obtain ⟨n, w, g⟩ := bounded d m
    obtain ⟨Q, q, u, h⟩ := a.2.1 n w T t v
    refine ⟨Q, q, u, ?_⟩
    intro i l
    obtain ⟨j, _, y⟩ := fn.2.2 i (ord.transitive d m i l)
    exact (h j (g _ _ l y)).imp fun x v' => (read q (sub_trans_l u v) y).mpr v'
  · intro T t u det
    apply a.2.2 T t u
    intro j w
    obtain ⟨i, m, e⟩ := onto j w
    exact (det i m).imp fun x h => (read t u e).mp h

end YesMetaZFC.Model.Forcing.Internal.Laver

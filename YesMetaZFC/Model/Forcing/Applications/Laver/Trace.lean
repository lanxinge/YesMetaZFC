import YesMetaZFC.Model.Forcing.Applications.Laver.Upper

/-! # 从一个实数读出的集合

对地面族 A，取那些与新实数只有有限交的指标。若读到的集合被迫为新，
可先缩到一棵子树，再用固定的一批地面可数指标见证新信息。
-/

namespace YesMetaZFC.Model.Forcing.PO_pre
universe u v
variable {P : Type u} (R : PO_pre P) {D : Type v}

/-- 把一族成员布尔值看作特征函数。 -/
noncomputable def bits_l (U : D → R.RO_l) : R.Matrix_l D Bool :=
  fun i b => if b then U i else R.ro_algebra_l.neg (U i)

theoremₛ bits_fn_l (U : D → R.RO_l) (p : P) : R.Function_l (R.bits_l U) p := by
  constructor
  · intro i q _
    by_cases a : ∃ s, R.le s q ∧ (U i).mem s
    · obtain ⟨s, e, h⟩ := a
      exact ⟨s, e, true, h⟩
    · exact ⟨q, R.le_refl q, false, fun s e h => a ⟨s, e, h⟩⟩
  · intro q _ i y z m n
    cases y <;> cases z
    · rfl
    · exact False.elim (m q (R.le_refl _) n)
    · exact False.elim (n q (R.le_refl _) m)
    · rfl

/-- 第 i 位的真值是“存在界 n，界以上的 Aᵢ 坐标全不在 r 中”。 -/
noncomputable def finite_trace_l (A : D → Nat → Prop) (r : Nat → R.RO_l) : D → R.RO_l :=
  fun i => R.ro_algebra_l.iSup fun n : Nat =>
    R.ro_algebra_l.iInf fun k : {k // n ≤ k ∧ A i k} => R.ro_algebra_l.neg (r k.val)

theoremₛ finite_trace_iff_l (A : D → Nat → Prop) (r : Nat → R.RO_l) (i : D) (p : P) :
    (R.finite_trace_l A r i).mem p ↔ R.Dense_below_l
      (fun q => ∃ n, ∀ k, n ≤ k → A i k → R.ro_neg_l (r k).mem q) p := by
  rw [finite_trace_l, R.ro_some_l]
  constructor
  · intro h q l
    obtain ⟨s, e, n, m⟩ := h q l
    exact ⟨s, e, n, fun k u v => (R.ro_all_l _ _).mp m ⟨k, u, v⟩⟩
  · intro h q l
    obtain ⟨s, e, n, m⟩ := h q l
    exact ⟨s, e, n, (R.ro_all_l _ _).mpr (fun k => m _ k.property.1 k.property.2)⟩

end YesMetaZFC.Model.Forcing.PO_pre

namespace YesMetaZFC.Model.Forcing.Laver.Tree
universe v
variable {I : Ideal} {D : Type v}

theoremₛ bits_read_l (U : Queries I D) (J : D → Prop) (T : Tree I) :
    (order_l I).Read_l ((order_l I).bits_l U) J T ↔ T.Dec U J := by
  constructor
  · intro h i j
    obtain ⟨b, m⟩ := h i j
    cases b with
    | true => exact fix_yes_l m
    | false => exact fun S s => iff_of_false (m S s) (m T (.refl _))
  · intro h i j
    by_cases a : (U i).mem T
    · exact ⟨true, a⟩
    · exact ⟨false, fun S s e => a ((h i j S s).mp e)⟩

/-- 若整个集合被迫为新，则某个加强迫使一个地面可数限制已为新。
量词次序为先取一棵树和一批指标，再考虑这棵树的全部加强。 -/
theoremₛ new_restriction_l (U : Queries I D) (p : Tree I)
    (h : ((order_l I).ro_algebra_l.neg
      ((order_l I).old_l ((order_l I).bits_l U) (fun _ => True))).mem p) :
    ∃ Q : Tree I, Q.Sub p ∧ ∃ J, Small J ∧
      ((order_l I).ro_algebra_l.neg ((order_l I).old_l ((order_l I).bits_l U) J)).mem Q := by
  have n : p.New U := by
    intro S s d
    apply h S s
    apply ((order_l I).old_iff_l _ _ _).mpr
    intro R r
    exact ⟨R, .refl _, (bits_read_l _ _ _).mpr (d.down r)⟩
  obtain ⟨Q, q, J, cj, b⟩ := n.obstruction_l
  refine ⟨Q, q, J, cj, ?_⟩
  intro R r m
  obtain ⟨S, s, d⟩ := ((order_l I).old_iff_l _ _ _).mp m R (.refl _)
  exact b S (Sub.trans s r) ((bits_read_l _ _ _).mp d)

/-- 解码后的集合无法在所有有界前缀上同时保持旧值。 -/
theoremₛ trace_segment_l {lt : D → D → Prop} (c : Bounded_l lt)
    (A : D → Nat → Prop) (r : Nat → (order_l I).RO_l) (p : Tree I)
    (h : ((order_l I).ro_algebra_l.neg ((order_l I).old_l
      ((order_l I).bits_l ((order_l I).finite_trace_l A r)) (fun _ => True))).mem p) :
    ∃ d, ∃ Q : Tree I, Q.Sub p ∧ ((order_l I).ro_algebra_l.neg ((order_l I).old_l
      ((order_l I).bits_l ((order_l I).finite_trace_l A r)) (fun i => lt i d))).mem Q := by
  let U := (order_l I).finite_trace_l A r
  let F := (order_l I).bits_l U
  apply Classical.byContradiction
  intro n
  have seg (d : D) : ((order_l I).old_l F (fun i => lt i d)).mem p := by
    apply PO_pre.RO_l.regular
    exact fun Q q m => n ⟨d, Q, q, m⟩
  exact h p (.refl _) (old_of_segments_l c ((order_l I).bits_fn_l U p) seg)

end YesMetaZFC.Model.Forcing.Laver.Tree

import YesMetaZFC.Model.Forcing.Boolean.Completion

/-! # 地面值函数的正则开名称

矩阵第 i 行、第 y 列为“第 i 项取地面值 y”的布尔值。全定义性、
单值性、各前缀为旧函数及整体为新函数都在同一完备布尔代数中求值。
上确界遍历地面函数，不把地面逐点选择与扩张中的函数混同。
-/

namespace YesMetaZFC.Model.Forcing.PO_pre
universe u v w
variable {P : Type u} (R : PO_pre P) {D : Type v} {Y : Type w}

theoremₛ ro_all_l (a : D → R.RO_l) (p : P) :
    (R.ro_algebra_l.iInf a).mem p ↔ ∀ i, (a i).mem p := by
  rw [← R.ro_principal_le_iff_l, R.ro_algebra_l.le_iInf_iff]
  exact ⟨fun h i => (R.ro_principal_le_iff_l _ _).mp (h i),
    fun h i => (R.ro_principal_le_iff_l _ _).mpr (h i)⟩

theoremₛ ro_some_l (a : D → R.RO_l) (p : P) :
    (R.ro_algebra_l.iSup a).mem p ↔ R.Dense_below_l (fun q => ∃ i, (a i).mem q) p := by
  change R.ro_reg_l (fun q => ∃ U : R.RO_l, (∃ i, a i = U) ∧ U.mem q) p ↔ _
  rw [R.ro_reg_dense_iff_l]
  constructor
  · intro h q l
    obtain ⟨r, hr, U, ⟨i, rfl⟩, m⟩ := h q l
    exact ⟨r, hr, i, m⟩
  · intro h q l
    obtain ⟨r, hr, i, m⟩ := h q l
    exact ⟨r, hr, _, ⟨i, rfl⟩, m⟩

abbrev Matrix_l (D : Type v) (Y : Type w) := D → Y → R.RO_l

variable (a : R.Matrix_l D Y)

/-- 每一行的并为真，且不等值的交为假。 -/
def Function_l (p : P) : Prop :=
  (∀ i, R.Dense_below_l (fun q => ∃ y, (a i y).mem q) p) ∧
  ∀ q, R.le q p → ∀ i y z, (a i y).mem q → (a i z).mem q → y = z

def Read_l (A : D → Prop) (p : P) : Prop :=
  ∀ i, A i → ∃ y, (a i y).mem p

/-- 对子域上的每一条地面函数，逐坐标取交，再对这些函数取并。 -/
noncomputable def old_l (A : D → Prop) : R.RO_l :=
  R.ro_algebra_l.iSup (fun f : {i // A i} → Y =>
    R.ro_algebra_l.iInf (fun i => a i.val (f i)))

theoremₛ old_iff_l (A : D → Prop) (p : P) :
    (R.old_l a A).mem p ↔ R.Dense_below_l (R.Read_l a A) p := by
  rw [old_l, R.ro_some_l]
  constructor
  · intro h q l
    obtain ⟨t, k, f, m⟩ := h q l
    exact ⟨t, k, fun i e => ⟨f ⟨i, e⟩, (R.ro_all_l _ t).mp m ⟨i, e⟩⟩⟩
  · intro h q l
    obtain ⟨t, k, m⟩ := h q l
    obtain ⟨f, g⟩ := Classical.axiomOfChoice fun i : {i // A i} => m i.val i.property
    exact ⟨t, k, f, (R.ro_all_l _ t).mpr g⟩

noncomputable def fresh_value_l (lt : D → D → Prop) : R.RO_l :=
  R.ro_meet_l (R.ro_algebra_l.iInf (fun d => R.old_l a (fun i => lt i d)))
    (R.ro_algebra_l.neg (R.old_l a (fun _ => True)))

theoremₛ fresh_iff_l (lt : D → D → Prop) (p : P) :
    (R.fresh_value_l a lt).mem p ↔
      (∀ d, (R.old_l a (fun i => lt i d)).mem p) ∧
      ∀ q, R.le q p → ¬ R.Read_l a (fun _ => True) q := by
  change (_ ∧ R.ro_neg_l (R.old_l a (fun _ => True)).mem p) ↔ _
  constructor
  · rintro ⟨h, n⟩
    refine ⟨(R.ro_all_l _ p).mp h, ?_⟩
    intro q l r
    apply n q l
    apply (R.old_iff_l _ _ _).mpr
    intro t k
    refine ⟨t, R.le_refl _, ?_⟩
    intro i e
    obtain ⟨y, m⟩ := r i e
    exact ⟨y, (a i y).lower k m⟩
  · rintro ⟨h, n⟩
    refine ⟨(R.ro_all_l _ p).mpr h, ?_⟩
    intro q l m
    obtain ⟨t, k, r⟩ := (R.old_iff_l _ _ q).mp m q (R.le_refl _)
    exact n t (R.le_trans k l) r

/-- 单值性的反例由同一行两个不同列同时为真给出。 -/
noncomputable def function_value_l : R.RO_l :=
  R.ro_meet_l (R.ro_algebra_l.iInf fun i => R.ro_algebra_l.iSup (a i))
    (R.ro_algebra_l.iInf fun t : {z : D × Y × Y // z.2.1 ≠ z.2.2} =>
      R.ro_algebra_l.neg (R.ro_meet_l (a t.val.1 t.val.2.1) (a t.val.1 t.val.2.2)))

theoremₛ function_iff_l (p : P) : (R.function_value_l a).mem p ↔ R.Function_l a p := by
  constructor
  · rintro ⟨t, b⟩
    refine ⟨fun i => (R.ro_some_l _ _).mp ((R.ro_all_l _ _).mp t i), ?_⟩
    intro q h i y z m n
    apply Classical.byContradiction
    intro ne
    have e := (R.ro_all_l _ _).mp b ⟨(i, y, z), ne⟩
    exact e q h ⟨m, n⟩
  · rintro ⟨t, b⟩
    refine ⟨(R.ro_all_l _ _).mpr (fun i => (R.ro_some_l _ _).mpr (t i)), (R.ro_all_l _ _).mpr ?_⟩
    rintro ⟨⟨i, y, z⟩, ne⟩ q h ⟨m, n⟩
    exact ne (b q h i y z m n)

/-- 一个 fresh 函数的完整布尔值。 -/
noncomputable def fn_fresh_l (lt : D → D → Prop) : R.RO_l :=
  R.ro_meet_l (R.function_value_l a) (R.fresh_value_l a lt)

theoremₛ fn_fresh_pos_l (lt : D → D → Prop) :
    R.fn_fresh_l a lt ≠ R.ro_algebra_l.bot ↔
      ∃ p, R.Function_l a p ∧ (R.fresh_value_l a lt).mem p := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    apply h
    apply PO_pre.RO_l.ext_l
    intro p
    exact ⟨fun u => False.elim (n ⟨p, (R.function_iff_l _ _).mp u.1, u.2⟩), fun z => False.elim z⟩
  · rintro ⟨p, f, g⟩ e
    have m : (R.fn_fresh_l a lt).mem p := ⟨(R.function_iff_l a p).mpr f, g⟩
    rw [e] at m
    exact m

/-- 给定输出域的 fresh 名称在某个条件上成立。输出域不要求可数。 -/
def AddsFresh_l (lt : D → D → Prop) (Y : Type w) : Prop :=
  ∃ (a : R.Matrix_l D Y) (p : P), R.Function_l a p ∧ (R.fresh_value_l a lt).mem p

end YesMetaZFC.Model.Forcing.PO_pre

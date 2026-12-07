import YesMetaZFC.Model.Forcing.Order.Tree
import YesMetaZFC.Model.Boolean.Algebra
import YesMetaZFC.Model.Forcing.Boolean.Conditions

section _merged_0_RegularOpen
/-! # 预序上的正则开完备布尔代数

向下集的伪补表示其下没有成员的条件；正则性由双重伪补的不动点刻画。
交与蕴含直接按谓词定义，上确界正则化集合并。所有运算及代数律均不使用选择；
载体 `RO_l` 与原条件域处于同一 universe，也不要求条件域非空或分离。
-/

namespace YesMetaZFC.Model.Forcing.PO_pre
open Boolean
universe u
variable {P : Type u} (R : PO_pre P)

noncomputable def ro_neg_l (D : P → Prop) (p : P) : Prop := ∀ q, R.le q p → ¬ D q

noncomputable def ro_reg_l (D : P → Prop) : P → Prop := R.ro_neg_l (R.ro_neg_l D)

theorem ro_neg_lower_l (D : P → Prop) : R.Lower_l (R.ro_neg_l D) :=
  fun h k r hr => k r (R.le_trans hr h)

theorem ro_neg_antitone_l {D E : P → Prop} (h : ∀ p, D p → E p) :
    ∀ p, R.ro_neg_l E p → R.ro_neg_l D p :=
  fun _ k q hq hd => k q hq (h q hd)

theorem ro_reg_mono_l {D E : P → Prop} (h : ∀ p, D p → E p) :
    ∀ p, R.ro_reg_l D p → R.ro_reg_l E p :=
  R.ro_neg_antitone_l (R.ro_neg_antitone_l h)

theorem ro_reg_lower_l (D : P → Prop) : R.Lower_l (R.ro_reg_l D) :=
  R.ro_neg_lower_l (R.ro_neg_l D)

/-- 正则化扩张向下集；对任意谓词不作这一断言。 -/
theorem ro_reg_intro_l {D : P → Prop} (hD : R.Lower_l D) {p : P} (h : D p) :
    R.ro_reg_l D p := fun q hq k => k q (R.le_refl q) (hD hq h)

theorem ro_reg_idem_l (D : P → Prop) (p : P) :
    R.ro_reg_l (R.ro_reg_l D) p ↔ R.ro_reg_l D p :=
  ⟨fun h q hq k => h q hq (R.ro_reg_intro_l (R.ro_neg_lower_l D) k),
   R.ro_reg_intro_l (R.ro_reg_lower_l D)⟩

structure RO_l where
  mem : P → Prop
  lower : R.Lower_l mem
  regular : ∀ p, R.ro_reg_l mem p → mem p

theorem RO_l.ext_l {U V : R.RO_l} (h : ∀ p, U.mem p ↔ V.mem p) : U = V := by
  cases U; cases V
  congr
  exact funext (fun p => propext (h p))

@[simp] theorem ro_regular_iff_l (U : R.RO_l) (p : P) :
    R.ro_reg_l U.mem p ↔ U.mem p :=
  ⟨U.regular p, R.ro_reg_intro_l U.lower⟩

noncomputable def ro_regularize_l (D : P → Prop) : R.RO_l where
  mem := R.ro_reg_l D
  lower := R.ro_reg_lower_l D
  regular p := (R.ro_reg_idem_l D p).mp

/-- 包含原谓词的正则开集也包含其正则化。 -/
theorem ro_regularize_le_l {D : P → Prop} (U : R.RO_l) (h : ∀ p, D p → U.mem p) :
    ∀ p, (R.ro_regularize_l D).mem p → U.mem p :=
  fun p k => U.regular p (R.ro_reg_mono_l h p k)

noncomputable def ro_bot_l : R.RO_l where
  mem _ := False
  lower _ h := h
  regular p h := h p (R.le_refl p) (fun _ _ k => k)

noncomputable def ro_meet_l (U V : R.RO_l) : R.RO_l where
  mem p := U.mem p ∧ V.mem p
  lower h k := ⟨U.lower h k.1, V.lower h k.2⟩
  regular p h :=
    ⟨U.regular p (R.ro_reg_mono_l (fun _ k => k.1) p h),
     V.regular p (R.ro_reg_mono_l (fun _ k => k.2) p h)⟩

/-- 剩余运算沿所有加强解释；目标正则性保证结果正则。 -/
noncomputable def ro_imp_l (U V : R.RO_l) : R.RO_l where
  mem p := ∀ q, R.le q p → U.mem q → V.mem q
  lower h k r hr := k r (R.le_trans hr h)
  regular _ h q hq hu := V.regular q (fun r hr n =>
    h r (R.le_trans hr hq) (fun s hs hi =>
      n s hs (hi s (R.le_refl s) (U.lower (R.le_trans hs hr) hu))))

noncomputable def ro_sup_l (S : R.RO_l → Prop) : R.RO_l :=
  R.ro_regularize_l (fun p => ∃ U, S U ∧ U.mem p)

theorem ro_sup_le_iff_l (S : R.RO_l → Prop) (U : R.RO_l) :
    (∀ p, (R.ro_sup_l S).mem p → U.mem p) ↔
      ∀ V, S V → ∀ p, V.mem p → U.mem p := by
  constructor
  · intro h V hV p hp
    apply h p
    exact R.ro_reg_intro_l
      (fun k ⟨W, hW, hw⟩ => ⟨W, hW, W.lower k hw⟩) ⟨V, hV, hp⟩
  · intro h
    exact R.ro_regularize_le_l U (fun p ⟨V, hV, hp⟩ => h V hV p hp)

/-- 任意预序的正则开完备布尔代数；所有字段由上面的实际运算与证明填充。 -/
noncomputable def ro_algebra_l : CB_alg R.RO_l where
  le U V := ∀ p, U.mem p → V.mem p
  bot := R.ro_bot_l
  le_refl _ _ := id
  le_trans h k p hp := k p (h p hp)
  le_antisymm h k := RO_l.ext_l R (fun p => ⟨h p, k p⟩)
  bot_le _ _ h := False.elim h
  meet := R.ro_meet_l
  imp := R.ro_imp_l
  le_meet_iff _ _ _ := ⟨fun h => ⟨fun p hp => (h p hp).1,
    fun p hp => (h p hp).2⟩, fun ⟨h, k⟩ p hp => ⟨h p hp, k p hp⟩⟩
  le_imp_iff U _ _ := ⟨fun h p hp => h p hp.1 p (R.le_refl p) hp.2,
    fun h _ hp q hq k => h q ⟨U.lower hq hp, k⟩⟩
  double_neg U := RO_l.ext_l R (fun p => R.ro_regular_iff_l U p)
  sup := R.ro_sup_l
  sup_le_iff := R.ro_sup_le_iff_l

/-- 与已有正向稠密量词的对应；经典反证仅用于命题中的见证存在性。 -/
theorem ro_reg_dense_iff_l (D : P → Prop) (p : P) :
    R.ro_reg_l D p ↔ R.Dense_below_l D p := by
  constructor
  · intro h q hq
    apply Classical.byContradiction
    intro n
    exact h q hq (fun r hr hd => n ⟨r, hr, hd⟩)
  · intro h q hq n
    obtain_dep ⟨r, hr, hd⟩ := h q hq
    exact n r hr hd

end YesMetaZFC.Model.Forcing.PO_pre
end _merged_0_RegularOpen

section _merged_1_Completion
/-! # 条件到正则开代数的规范稠密映射

条件映为其主向下集的正则化。包含关系精确恢复分离预序，相容性由非零交识别。
映射和非零性直接构造；像稠密的经典证明只在 Prop 内从非空谓词取得存在见证。
-/

namespace YesMetaZFC.Model.Forcing
namespace PO_pre
universe u
variable {P : Type u} (R : PO_pre P)

noncomputable def ro_principal_l (p : P) : R.RO_l := R.ro_regularize_l (fun q => R.le q p)

theorem ro_principal_self_l (p : P) : (R.ro_principal_l p).mem p :=
  R.ro_reg_intro_l (fun h k => R.le_trans h k) (R.le_refl p)

/-- 主正则开集以下的比较归结为一个条件的成员判断。 -/
@[simp] theorem ro_principal_le_iff_l (p : P) (U : R.RO_l) :
    R.ro_algebra_l.le (R.ro_principal_l p) U ↔ U.mem p :=
  ⟨fun h => h p (R.ro_principal_self_l p),
   fun h => R.ro_regularize_le_l U (fun _ k => U.lower k h)⟩

theorem ro_principal_mono_l {p q : P} (h : R.le p q) :
    R.ro_algebra_l.le (R.ro_principal_l p) (R.ro_principal_l q) :=
  R.ro_reg_mono_l (fun _ k => R.le_trans k h)

theorem ro_principal_mem_l (p q : P) :
    (R.ro_principal_l p).mem q ↔ R.Sep_le_l q p :=
  (R.ro_reg_dense_iff_l _ _).trans (R.sep_le_iff_l q p).symm

theorem ro_principal_order_l (p q : P) :
    R.ro_algebra_l.le (R.ro_principal_l p) (R.ro_principal_l q) ↔ R.Sep_le_l p q :=
  (R.ro_principal_le_iff_l p _).trans (R.ro_principal_mem_l q p)

theorem ro_order_iff_l (h : R.Separative_l) (p q : P) :
    R.ro_algebra_l.le (R.ro_principal_l p) (R.ro_principal_l q) ↔ R.le p q :=
  (R.ro_principal_order_l p q).trans
    ⟨(R.separative_iff_l.mp h) p q, R.sep_of_le_l⟩

theorem ro_principal_ne_bot_l (p : P) : R.ro_principal_l p ≠ R.ro_algebra_l.bot := by
  intro h
  have k := R.ro_principal_self_l p
  rw [h] at k
  exact k

/-- 两个不相容主向下集的正则化仍不相交；此方向不使用排中律。 -/
theorem ro_meet_eq_bot_l {p q : P} (h : R.Inc_l p q) :
    R.ro_algebra_l.meet (R.ro_principal_l p) (R.ro_principal_l q) =
      R.ro_algebra_l.bot := by
  apply RO_l.ext_l R
  intro r
  constructor
  · rintro ⟨hp, hq⟩
    exact hp r (R.le_refl r) (fun s hs hsp =>
      hq s hs (fun t ht htq => h ⟨t, R.le_trans ht hsp, htq⟩))
  · exact False.elim

noncomputable def ro_condition_l (p : P) : Pos_l R.ro_algebra_l.toBA_alg :=
  ⟨R.ro_principal_l p, R.ro_principal_ne_bot_l p⟩

noncomputable def ro_map_l : PO_compat R (positive_order_l R.ro_algebra_l.toBA_alg).toPO_pre where
  map := R.ro_condition_l
  mono := R.ro_principal_mono_l
  incompat h k := ((positive_cmp_l R.ro_algebra_l.toBA_alg _ _).mp k)
    (R.ro_meet_eq_bot_l h)

/-- 非零正则开集含有某个主正则开集；见证只在存在命题中取得。 -/
noncomputable def ro_dense_l : PO_dense R (positive_order_l R.ro_algebra_l.toBA_alg).toPO_pre where
  toPO_compat := R.ro_map_l
  dense U := by
    have he : ∃ p, U.1.mem p := by
      apply Classical.byContradiction
      intro n
      apply U.2
      exact RO_l.ext_l R (fun p => ⟨fun h => n ⟨p, h⟩, False.elim⟩)
    obtain ⟨p, hp⟩ := he
    exact ⟨p, (R.ro_principal_le_iff_l p U.1).mpr hp⟩

theorem ro_cmp_iff_l (p q : P) :
    R.ro_algebra_l.meet (R.ro_principal_l p) (R.ro_principal_l q) ≠
      R.ro_algebra_l.bot ↔ R.Cmp_l p q :=
  (positive_cmp_l R.ro_algebra_l.toBA_alg _ _).symm.trans (R.ro_map_l.cmp_iff_l p q)

theorem ro_nontrivial_l : R.ro_algebra_l.bot ≠ R.ro_algebra_l.top ↔ Nonempty P := by
  constructor
  · intro h
    obtain ⟨U⟩ := (positive_nonempty_l R.ro_algebra_l.toBA_alg).mpr h
    obtain ⟨p, _⟩ := R.ro_dense_l.dense U
    exact ⟨p⟩
  · rintro ⟨p⟩ h
    have hp := R.ro_algebra_l.le_top (R.ro_principal_l p)
    rw [← h] at hp
    exact R.ro_principal_ne_bot_l p
      (R.ro_algebra_l.le_antisymm hp (R.ro_algebra_l.bot_le _))

end PO_pre

/-- 只有需要单射性时，才同时消费分离性与原偏序的反对称性。 -/
theorem PO_ord.ro_injective_l {P : Type u} (R : PO_ord P)
    (h : R.toPO_pre.Separative_l) {p q : P}
    (e : R.toPO_pre.ro_principal_l p = R.toPO_pre.ro_principal_l q) : p = q := by
  apply R.le_antisymm
  · apply (R.toPO_pre.ro_order_iff_l h p q).mp
    rw [e]
    exact R.toPO_pre.ro_algebra_l.le_refl _
  · apply (R.toPO_pre.ro_order_iff_l h q p).mp
    rw [e]
    exact R.toPO_pre.ro_algebra_l.le_refl _

end YesMetaZFC.Model.Forcing
end _merged_1_Completion

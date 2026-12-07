import YesMetaZFC.Model.SetTheory.Reflection.ZfcTransfer
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut.Spill

/-! # 观察模型中的世界与公式

世界是观察模型中的有序对 (X,R)。可定义类用该观察模型自己的公式码、
自然数与赋值解释。换观察者时同一套定义可以直接在解码结构上求值。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project Internal
universe u v
variable {H : Structure.{u}} {I : kpair_convention_l.Interpretation H}

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
/-- 一个集合结构的码、载体和隶属图均属于同一背景。 -/
structure Mv_code_m {H : Structure.{u}} (I : kpair_convention_l.Interpretation H) where
  code : H.Domain
  carrier : H.Domain
  rel : H.Domain
  spec : Smdl_d I code carrier rel

namespace Mv_code_m
variable (M : Mv_code_m I)

noncomputable abbrev native_l := smdl_structure_l I (R := M.rel) M.spec.2.1
noncomputable abbrev zfc_d (ω : H.Domain) := Zc_model_d I ω M.code M.carrier M.rel

/-- 在可指定的有限个坐标上填入参数，其余坐标取同一个默认值。 -/
noncomputable def holds_d (ω φ a : H.Domain) (v : List H.Domain) : Prop :=
  ∃ f, H.IsSetFunctionFromTo I f ω M.carrier ∧
    (∀ (k : Fin v.length) i, Num_d (M := H) k.val i → H.PairMember I i (v.get k) f) ∧
    (∀ i, H.mem i ω → (∀ k : Fin v.length, ¬ Num_d (M := H) k.val i) → H.PairMember I i a f) ∧
    Satisfies_d I ω M.code φ f

/-- 公式码可由背景内部的非标准有限程序给出。 -/
noncomputable def formula_d (ω φ : H.Domain) : Prop := ∃ n F k, Sformula_d I ω φ n F k

/-- 单参数可定义类；任意有限参数列可在世界中编码为一个集合。 -/
noncomputable def defines_d (ω A : H.Domain) : Prop :=
  ∃ φ a, formula_d (I := I) ω φ ∧ H.mem a M.carrier ∧
    ∀ x, H.mem x A ↔ H.mem x M.carrier ∧ M.holds_d ω φ a [x, a]

noncomputable def defines_rel_d (ω R : H.Domain) : Prop :=
  H.IsSetRelation I R ∧ ∃ φ a, formula_d (I := I) ω φ ∧ H.mem a M.carrier ∧
    ∀ x y, H.PairMember I x y R ↔
      H.mem x M.carrier ∧ H.mem y M.carrier ∧ M.holds_d ω φ a [x, y, a]

/-- 图在背景中给出两个世界的实际隶属同构。 -/
noncomputable def iso_map_d (N : Mv_code_m I) (j : H.Domain) : Prop :=
  H.IsSetBijectionFromTo I j M.carrier N.carrier ∧ ∀ x y a b,
    H.PairMember I x a j → H.PairMember I y b j →
    (H.PairMember I x y M.rel ↔ H.PairMember I a b N.rel)

noncomputable def iso_d (N : Mv_code_m I) : Prop := ∃ j, M.iso_map_d N j

/-- 把内层世界的集合码逐点读到外层，再用外层的集合图比较隶属。 -/
noncomputable def reads_d (J : kpair_convention_l.Interpretation M.native_l)
    (K : Mv_code_m J) (N : Mv_code_m I) : Prop :=
  ∃ X f, (∀ x, H.mem x X ↔ ∃ a : M.native_l.Domain, a.val = x ∧ M.native_l.mem a K.carrier) ∧
    H.IsSetBijectionFromTo I f X N.carrier ∧
    ∀ a b : M.native_l.Domain, ∀ x y, H.PairMember I a.val x f → H.PairMember I b.val y f →
      (M.native_l.PairMember J a b K.rel ↔ H.PairMember I x y N.rel)

/-- 观察者内部的一条 ω 长下降链，取值于被观察世界自己的自然数。 -/
noncomputable def ill_omega_d (ω : H.Domain) : Prop :=
  ∃ w : M.native_l.Domain, M.native_l.IsOmega w ∧
    ∃ f, H.IsSetFunctionFromTo I f ω M.carrier ∧
      (∀ i x, H.PairMember I i x f → H.PairMember I x w.val M.rel) ∧
      ∀ i j x y, H.SuccessorOf j i → H.PairMember I i x f → H.PairMember I j y f →
        H.PairMember I y x M.rel

/-- 全隶属关系上的非良基性，供复复宇宙公理在观察者内部使用。 -/
noncomputable def ill_founded_d (ω : H.Domain) : Prop :=
  ∃ f, H.IsSetFunctionFromTo I f ω M.carrier ∧
    ∀ i j x y, H.SuccessorOf j i → H.PairMember I i x f → H.PairMember I j y f →
      H.PairMember I y x M.rel

/-- 自然数中的下降链本身就是全隶属关系的下降链，此方向不需要可数性。 -/
theorem ill_founded_of_omega_l {ω : H.Domain} (h : M.ill_omega_d ω) : M.ill_founded_d ω := by
  obtain_dep ⟨_, _, f, hf, _, descend⟩ := h
  exact ⟨f, hf, descend⟩

noncomputable def countable_d (ω : H.Domain) : Prop := H.CardinalLessOrEqual I M.carrier ω

end Mv_code_m

/-- 商的呈现由一个背景集合图给出，同时核对等号、隶属和覆盖性。 -/
structure Mv_quotient_d {A : Type v} (N : Mv_code_m I) (q : H.Domain)
    (key : A → H.Domain) (eq mem : A → A → Prop) : Prop where
  total : ∀ a, ∃ x : N.native_l.Domain, H.PairMember I (key a) x.val q
  onto : ∀ x : N.native_l.Domain, ∃ a, H.PairMember I (key a) x.val q
  atoms : ∀ a b (x y : N.native_l.Domain), H.PairMember I (key a) x.val q →
    H.PairMember I (key b) y.val q → (x = y ↔ eq a b) ∧ (N.native_l.mem x y ↔ mem a b)

end YesMetaZFC.SetTheory.Multiverse

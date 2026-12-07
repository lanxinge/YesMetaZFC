import YesMetaZFC.SetTheory.Filter.Logic
import YesMetaZFC.Model.FirstOrder.Morphism

section _merged_0_Germ
/-! # 滤子模下的依赖截面商

商的映射和谓词直接下降，不抽取代表元。函数空间和商保持 `max` 指定的原层；
一阶超幂入口会约束指标层级，使此 `max` 不提升模型载体。
-/

namespace YesMetaZFC.Model
open SetTheory
universe u v w x
variable {I : Type u} (U : Filter I) {A : I → Type v}

noncomputable def germSetoid_l (A : I → Type v) : Setoid ((i : I) → A i) where
  r a b := U.sets (fun i => a i = b i)
  iseqv := ⟨fun _ => U.upward U.univ_mem (fun _ _ => rfl),
    fun h => U.upward h (fun _ hi => hi.symm),
    fun h k => U.upward (U.inter_mem h k) (fun _ hi => hi.1.trans hi.2)⟩

noncomputable def Germ_l (A : I → Type v) : Type (max u v) := Quotient (germSetoid_l U A)

namespace Germ_l

noncomputable def class_l (a : (i : I) → A i) : Germ_l U A := Quotient.mk _ a

theorem class_eq_l (a b : (i : I) → A i) :
    class_l U a = class_l U b ↔ U.sets (fun i => a i = b i) :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := germSetoid_l U A) h⟩

theorem induction_l {P : Germ_l U A → Prop} (q : Germ_l U A)
    (h : ∀ a, P (class_l U a)) : P q := Quotient.inductionOn q h

/-- 仅在 Prop 中消去商；不提供抽取代表元的数据函数。 -/
theorem exists_rep_l (q : Germ_l U A) : ∃ a, class_l U a = q :=
  induction_l U (P := fun q => ∃ a, class_l U a = q) q (fun a => ⟨a, rfl⟩)

noncomputable def map_l {B : I → Type w} (f : (i : I) → A i → B i) (q : Germ_l U A) : Germ_l U B :=
  Quotient.liftOn q (fun a => class_l U (fun i => f i (a i)))
    (fun _ _ h => Quotient.sound (U.upward h (fun i hi => congrArg (f i) hi)))

noncomputable def map₂_l {B : I → Type w} {C : I → Type x}
    (f : (i : I) → A i → B i → C i) (q : Germ_l U A) (r : Germ_l U B) : Germ_l U C :=
  Quotient.liftOn₂ q r (fun a b => class_l U (fun i => f i (a i) (b i)))
    (fun _ _ _ _ h k => Quotient.sound
      (U.upward (U.inter_mem h k) (fun i hi => by
        dsimp at hi ⊢
        rw [hi.1, hi.2])))

noncomputable def pred_l (P : (i : I) → A i → Prop) (q : Germ_l U A) : Prop :=
  Quotient.liftOn q (fun a => U.sets (fun i => P i (a i))) (fun _ _ h =>
    propext (U.congr_l (U.upward h (fun i hi => congrArg (P i) hi ▸ Iff.rfl))))

@[simp] theorem map_class_l {B : I → Type w} (f : (i : I) → A i → B i)
    (a : (i : I) → A i) : map_l U f (class_l U a) = class_l U (fun i => f i (a i)) := rfl

@[simp] theorem map₂_class_l {B : I → Type w} {C : I → Type x}
    (f : (i : I) → A i → B i → C i) (a : (i : I) → A i) (b : (i : I) → B i) :
    map₂_l U f (class_l U a) (class_l U b) = class_l U (fun i => f i (a i) (b i)) := rfl

@[simp] theorem pred_class_l (P : (i : I) → A i → Prop) (a : (i : I) → A i) :
    pred_l U P (class_l U a) ↔ U.sets (fun i => P i (a i)) := Iff.rfl

end Germ_l
end YesMetaZFC.Model
end _merged_0_Germ

section _merged_1_Structure
/-! # 同层多排序约化积

指标 `I : Type x`，原结构预先位于 `max x y` 层；截面、商载体和结果结构均不升层。
独立参数 `y` 允许载体原本就比指标大，不必提升较小指标或改变原结构。
变化的结构族须显式给出各排序截面空间非空的 Prop 证书，不能从逐点非空偷选截面。
恒定结构族的超幂不需要这个额外假设，见 `Ultrapower`。
-/

namespace YesMetaZFC.Logic.FirstOrder.ReducedProduct
open Model SetTheory
universe u v w x y
variable {σ : Signature.{u, v, w}} {I : Type x}
variable (ℳ : I → Structure.{u, v, w, max x y} σ) (U : Filter I)

/-- 仅要求每个排序的截面空间非空，不选定全排序基点族。 -/
noncomputable def Nonempty_m : Prop := ∀ s, Nonempty ((i : I) → (ℳ i).Carrier s)

/-- 截面结构；其关系只用于提供一般一阶结构，商关系仍按滤子直接解释。 -/
@[implicit_reducible] noncomputable def product_m (h : Nonempty_m ℳ) : Structure.{u, v, w, max x y} σ where
  Carrier s := (i : I) → (ℳ i).Carrier s
  nonempty := h
  funcInterp r ts i := (ℳ i).funcInterp r (ts.map (fun _ a => a i))
  relInterp r ts := ∀ i, (ℳ i).relInterp r (ts.map (fun _ a => a i))

/-- 有限异质列的商装配；逐坐标商消去，不选取一个代表元族。 -/
noncomputable def values_m : {ss : List σ.SortSymbol} →
    Values (fun s => Germ_l U (fun i => (ℳ i).Carrier s)) ss →
      Germ_l U (fun i => Values (ℳ i).Carrier ss)
  | _, .nil => Germ_l.class_l U (fun _ => .nil)
  | _, .cons a ts => Germ_l.map₂_l U (fun _ => Values.cons) a (values_m ts)

theorem values_class_m {ss} (ts : Values (fun s => (i : I) → (ℳ i).Carrier s) ss) :
    values_m ℳ U (ts.map (fun _ => Germ_l.class_l U)) =
      Germ_l.class_l U (fun i => ts.map (fun _ a => a i)) := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
      change Germ_l.map₂_l U _ _ (values_m ℳ U _) = _
      rw [ih]
      rfl

/-- 任意滤子的实际约化积；超滤性质仅在 Łoś 定理中需要。 -/
@[implicit_reducible] noncomputable def structure_m (h : Nonempty_m ℳ) : Structure.{u, v, w, max x y} σ where
  Carrier s := Germ_l U (fun i => (ℳ i).Carrier s)
  nonempty s := by
    obtain ⟨a⟩ := h s
    exact ⟨Germ_l.class_l U a⟩
  funcInterp r ts := Germ_l.map_l U (fun i => (ℳ i).funcInterp r) (values_m ℳ U ts)
  relInterp r ts := Germ_l.pred_l U (fun i => (ℳ i).relInterp r) (values_m ℳ U ts)

noncomputable def projection_m (h : Nonempty_m ℳ) (i : I) : Fn_map (product_m ℳ h) (ℳ i) where
  map _ a := a i
  function_eq _ _ := rfl

noncomputable def quotient_m (h : Nonempty_m ℳ) : Fn_map (product_m ℳ h) (structure_m ℳ U h) where
  map _ := Germ_l.class_l U
  function_eq r ts := by
    change Germ_l.class_l U _ = Germ_l.map_l U _ (values_m ℳ U _)
    rw [values_class_m]
    rfl

theorem relation_class_m (h : Nonempty_m ℳ) (r : σ.RelSymbol)
    (ts : Values (product_m ℳ h).Carrier (σ.relDomain r)) :
    (structure_m ℳ U h).relInterp r (ts.map (quotient_m ℳ U h).map) ↔
      U.sets (fun i => (ℳ i).relInterp r (ts.map (projection_m ℳ h i).map)) := by
  change Germ_l.pred_l U _ (values_m ℳ U (ts.map (fun _ => Germ_l.class_l U))) ↔ _
  rw [values_class_m]
  rfl

/-- 有限参数赋值在 Prop 中逐项回拉；不是为所有商类选择代表元。 -/
theorem assignment_surjective_m (h : Nonempty_m ℳ) {ss}
    (a : Assignment (structure_m ℳ U h) ss) :
    ∃ b : Assignment (product_m ℳ h) ss, ∀ {s} (i : Variable ss s),
      (quotient_m ℳ U h).map s (b i) = a i := by
  induction ss with
  | nil => exact ⟨Assignment.empty, fun i => nomatch i⟩
  | cons s ss ih =>
      obtain_dep ⟨b, hb⟩ := ih (fun i => a (.there i))
      obtain_dep ⟨c, hc⟩ := Germ_l.exists_rep_l U (A := fun i => (ℳ i).Carrier s) (a .here)
      refine ⟨Assignment.push c b, ?_⟩
      intro t i
      cases i with
      | here => exact hc
      | there i => exact hb i

/-- 任意有限商环境都有截面环境，故 Łoś 接口覆盖全部商结构参数。 -/
theorem env_surjective_m (h : Nonempty_m ℳ) {b f} (ρ : Env (structure_m ℳ U h) b f) :
    ∃ τ : Env (product_m ℳ h) b f, τ.map (quotient_m ℳ U h).map = ρ := by
  obtain_dep ⟨a, ha⟩ := assignment_surjective_m ℳ U h ρ.boundVal
  obtain_dep ⟨b, hb⟩ := assignment_surjective_m ℳ U h ρ.freeVal
  exact ⟨⟨a, b⟩, Env.ext ha hb⟩

end YesMetaZFC.Logic.FirstOrder.ReducedProduct
end _merged_1_Structure

section _merged_2_Los
/-! # 带显式见证拼接条件的 Łoś 定理

一般 ZF 背景下不能把逐点存在无条件变成一个全域截面。`Witness_m` 只要求在滤子
意义下拼接原公式的见证，保留最弱的实际消费边界。`WitnessData_m` 是可供调用的
显式充分条件；此文件不从存在命题构造该数据，也不假装超滤性质本身蕴含选择。
-/

namespace YesMetaZFC.Logic.FirstOrder.ReducedProduct
open Model SetTheory
universe u v w x y
variable {σ : Signature.{u, v, w}} {I : Type x}
variable (ℳ : I → Structure.{u, v, w, max x y} σ) (U : Filter I)

/-- 存在公式在大集上有见证时，可由某个截面在大集上见证；仅为 Prop 合同。 -/
noncomputable def Witness_m (h : Nonempty_m ℳ) : Prop :=
  ∀ {b f s} (φ : Formula σ (s :: b) f) (ρ : Env (product_m ℳ h) b f),
    U.sets (fun i => ∃ a, Formula.satisfies ((ρ.map (projection_m ℳ h i).map).pushBound a) φ) →
      ∃ a : (i : I) → (ℳ i).Carrier s,
        U.sets (fun i => Formula.satisfies ((ρ.map (projection_m ℳ h i).map).pushBound (a i)) φ)

/-- 给定的全域见证运算；只有存在成立时要求返回见证，数据由调用者显式提供。 -/
structure WitnessData_m where
  value : ∀ (i : I) {b f s}, Formula σ (s :: b) f → Env (ℳ i) b f → (ℳ i).Carrier s
  satisfies : ∀ (i : I) {b f s} (φ : Formula σ (s :: b) f) (ρ : Env (ℳ i) b f),
    (∃ a, Formula.satisfies (ρ.pushBound a) φ) →
      Formula.satisfies (ρ.pushBound (value i φ ρ)) φ

theorem witness_of_data_m (F : WitnessData_m ℳ) (h : Nonempty_m ℳ) : Witness_m ℳ U h := by
  intro b f s φ ρ hφ
  exact ⟨fun i => F.value i φ (ρ.map (projection_m ℳ h i).map),
    U.upward hφ (fun i hi => F.satisfies i φ _ hi)⟩

/-- 仅针对本指标及排序载体的关系选择原则；不是库自动假定的公理。 -/
noncomputable def Choice_m : Prop :=
  ∀ s (P : (i : I) → (ℳ i).Carrier s → Prop),
    (∀ i, ∃ a, P i a) → ∃ a : (i : I) → (ℳ i).Carrier s, ∀ i, P i (a i)

theorem witness_of_choice_m (hC : Choice_m ℳ) (h : Nonempty_m ℳ) : Witness_m ℳ U h := by
  intro b f s φ ρ hφ
  let P i a := Formula.satisfies ((ρ.map (projection_m ℳ h i).map).pushBound a) φ
  obtain ⟨d⟩ := h s
  have he (i : I) : ∃ a, (∃ b, P i b) → P i a := by
    rcases Classical.em (∃ a, P i a) with hi | hi
    · obtain_dep ⟨a, ha⟩ := hi
      exact ⟨a, fun _ => ha⟩
    · exact ⟨d i, fun ha => False.elim (hi ha)⟩
  obtain_dep ⟨a, ha⟩ := hC s (fun i a => (∃ b, P i b) → P i a) he
  exact ⟨a, U.upward hφ (fun i hi => ha i hi)⟩

theorem los_m (h : Nonempty_m ℳ) (hU : U.IsUltrafilter) (hW : Witness_m ℳ U h)
    {b f} (φ : Formula σ b f) (ρ : Env (product_m ℳ h) b f) :
    Formula.satisfies (ρ.map (quotient_m ℳ U h).map) φ ↔
      U.sets (fun i => Formula.satisfies (ρ.map (projection_m ℳ h i).map) φ) := by
  induction φ with
  | falsum => exact (U.const_iff_l hU.1 False).symm
  | truth => exact (U.const_iff_l hU.1 True).symm
  | rel r ts =>
      change (structure_m ℳ U h).relInterp r _ ↔ _
      rw [← (quotient_m ℳ U h).arguments_eval_eq]
      exact (relation_class_m ℳ U h r (ts.eval ρ)).trans
        (U.pointwise_l (fun i => by rw [(projection_m ℳ h i).arguments_eval_eq]; rfl))
  | equal t t' =>
      change t.eval _ = t'.eval _ ↔ _
      rw [← (quotient_m ℳ U h).term_eval_eq, ← (quotient_m ℳ U h).term_eval_eq]
      exact (Germ_l.class_eq_l U (t.eval ρ) (t'.eval ρ)).trans
        (U.pointwise_l (fun i => by
          change (projection_m ℳ h i).map _ _ = (projection_m ℳ h i).map _ _ ↔ _
          rw [(projection_m ℳ h i).term_eval_eq, (projection_m ℳ h i).term_eval_eq]
          rfl))
  | neg φ ih => exact (not_congr (ih _)).trans (U.neg_iff_l hU _).symm
  | conj φ ψ ih jh => exact (and_congr (ih _) (jh _)).trans (U.and_iff_l _ _).symm
  | disj φ ψ ih jh => exact (or_congr (ih _) (jh _)).trans (U.or_iff_l hU _ _).symm
  | imp φ ψ ih jh => exact (imp_congr (ih _) (jh _)).trans (U.imp_iff_l hU _ _).symm
  | iff φ ψ ih jh => exact (iff_congr (ih _) (jh _)).trans (U.iff_iff_l hU _ _).symm
  | existsE s φ ih =>
      have k (a : (i : I) → (ℳ i).Carrier s) :
          Formula.satisfies ((ρ.map (quotient_m ℳ U h).map).pushBound (Germ_l.class_l U a)) φ ↔
            U.sets (fun i => Formula.satisfies
              ((ρ.map (projection_m ℳ h i).map).pushBound (a i)) φ) := by
        simpa only [Env.map_pushBound] using! ih (ρ.pushBound a)
      constructor
      · rintro ⟨a, ha⟩
        revert ha
        refine Germ_l.induction_l U (A := fun i => (ℳ i).Carrier s)
          (P := fun a => Formula.satisfies ((ρ.map (quotient_m ℳ U h).map).pushBound a) φ →
            U.sets (fun i => Formula.satisfies (ρ.map (projection_m ℳ h i).map) (.existsE s φ))) a ?_
        intro a ha
        exact U.upward ((k a).mp ha) (fun i hi => ⟨a i, hi⟩)
      · intro hφ
        obtain_dep ⟨a, ha⟩ := hW φ ρ hφ
        exact ⟨Germ_l.class_l U a, (k a).mpr ha⟩
  | forallE s φ ih =>
      have k (a : (i : I) → (ℳ i).Carrier s) :
          Formula.satisfies ((ρ.map (quotient_m ℳ U h).map).pushBound (Germ_l.class_l U a)) φ ↔
            U.sets (fun i => Formula.satisfies
              ((ρ.map (projection_m ℳ h i).map).pushBound (a i)) φ) := by
        simpa only [Env.map_pushBound] using! ih (ρ.pushBound a)
      constructor
      · intro hφ
        apply Classical.byContradiction
        intro hn
        have hn := (U.neg_iff_l hU _).mpr hn
        have he := U.upward hn (fun _ hi => Classical.not_forall.mp hi)
        obtain_dep ⟨a, ha⟩ := hW (.neg φ) ρ he
        exact (U.neg_iff_l hU _).mp ha ((k a).mp (hφ (Germ_l.class_l U a)))
      · intro hφ a
        refine Germ_l.induction_l U (A := fun i => (ℳ i).Carrier s)
          (P := fun a => Formula.satisfies ((ρ.map (quotient_m ℳ U h).map).pushBound a) φ) a ?_
        intro a
        exact (k a).mpr (U.upward hφ (fun i hi => hi (a i)))

/-- 见证拼接恰好是完整 Łoś 所需条件，不只是一个方便但过强的充分假设。 -/
theorem los_iff_witness_m (h : Nonempty_m ℳ) (hU : U.IsUltrafilter) :
    (∀ {b f} (φ : Formula σ b f) (ρ : Env (product_m ℳ h) b f),
      Formula.satisfies (ρ.map (quotient_m ℳ U h).map) φ ↔
        U.sets (fun i => Formula.satisfies (ρ.map (projection_m ℳ h i).map) φ)) ↔
      Witness_m ℳ U h := by
  refine ⟨?_, fun hW => los_m ℳ U h hU hW⟩
  intro hL b f s φ ρ hφ
  obtain_dep ⟨a, ha⟩ := (hL (.existsE s φ) ρ).mpr hφ
  revert ha
  refine Germ_l.induction_l U (A := fun i => (ℳ i).Carrier s)
    (P := fun a => Formula.satisfies ((ρ.map (quotient_m ℳ U h).map).pushBound a) φ →
      ∃ c : (i : I) → (ℳ i).Carrier s, U.sets (fun i =>
        Formula.satisfies ((ρ.map (projection_m ℳ h i).map).pushBound (c i)) φ)) a ?_
  intro a ha
  refine ⟨a, ?_⟩
  have k := (hL φ (ρ.pushBound a)).mp (by simpa only [Env.map_pushBound] using! ha)
  simpa only [Env.map_pushBound] using! k

/-- 若大集上的每个因子满足理论，则超积满足该理论；不要求理论可数。 -/
theorem models_m (h : Nonempty_m ℳ) (hU : U.IsUltrafilter) (hW : Witness_m ℳ U h)
    (T : Theory σ) (hT : ∀ φ, T φ → U.sets (fun i => φ.TrueIn (ℳ i))) :
    Theory.Models (structure_m ℳ U h) T := by
  intro φ hφ
  have k := (los_m ℳ U h hU hW φ Env.empty).mpr
  simpa only [Env.map_empty, Formula.TrueIn] using!
    k (by simpa only [Env.map_empty, Formula.TrueIn] using hT φ hφ)

end YesMetaZFC.Logic.FirstOrder.ReducedProduct
end _merged_2_Los

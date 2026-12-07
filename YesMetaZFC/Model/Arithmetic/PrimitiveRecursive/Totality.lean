import YesMetaZFC.Logic.Arithmetic.PrimitiveRecursive.Formula
import YesMetaZFC.Model.Arithmetic.PA.HistoryUniqueness
import YesMetaZFC.Model.Arithmetic.PA.Unpairing

section _merged_0_Relation
/-! # 原始递归图的任意模型解释

关系解释不预设标准数域；递归分支读取内部 β 历史。存在与唯一性另行证明。
-/
namespace YesMetaZFC.Model.Arithmetic.PrimitiveRecursive
open Logic FirstOrder Logic.Arithmetic Logic.Arithmetic.PrimitiveRecursive
set_option autoImplicit false
universe u
variable {ℳ : Structure.{0, 0, 0, u} signature_m}

/-- 递归步的两个配对见证保持为关系，不选择任何内部数。 -/
noncomputable def iteration_l (R : num_l ℳ → num_l ℳ → Prop) (a i v w : num_l ℳ) : Prop :=
  ∃ p q, Pairing.graph_l i v p ∧ Pairing.graph_l a p q ∧ R q w

noncomputable def relation_l : code_m → num_l ℳ → num_l ℳ → Prop
  | .zero => fun _ y => zero_l ℳ = y
  | .succ => fun x y => succ_l x = y
  | .left => fun x y => ∃ z, Pairing.graph_l y z x
  | .right => fun x y => ∃ z, Pairing.graph_l z y x
  | .pair c d => fun x y => ∃ a b, relation_l c x a ∧ relation_l d x b ∧ Pairing.graph_l a b y
  | .comp c d => fun x y => ∃ a, relation_l d x a ∧ relation_l c a y
  | .prec c d => fun x y => ∃ a n, Pairing.graph_l a n x ∧
      PA.History.graph_l (relation_l c)
        (iteration_l (relation_l d)) a n y

theorem iteration_sat_m (G : History.binary_m) (R : num_l ℳ → num_l ℳ → Prop)
    (hG : ∀ {Γ Δ} (η : Env ℳ Γ Δ) (s t : Term signature_m Γ Δ .num),
      (G s t).satisfies η ↔ R (s.eval η) (t.eval η))
    {Γ Δ : SortContext signature_m} (η : Env ℳ Γ Δ) (x i a d : Term signature_m Γ Δ .num) :
    (iteration_m G x i a d).satisfies η ↔
      iteration_l R (x.eval η) (i.eval η) (a.eval η) (d.eval η) := by
  simp only [iteration_m, Formula.satisfies, Pairing.graph_sat_m, hG, Term.eval_weakenBound]
  rfl

theorem graph_sat_m (c : code_m) {Γ Δ : SortContext signature_m}
    (η : Env ℳ Γ Δ) (s t : Term signature_m Γ Δ .num) :
    (graph_m c s t).satisfies η ↔ relation_l c (s.eval η) (t.eval η) := by
  induction c generalizing Γ Δ with
  | zero => rfl
  | succ => rfl
  | left =>
      simp only [graph_m, Logic.Arithmetic.Pairing.left_m, Formula.satisfies,
        Pairing.graph_sat_m, Term.eval_weakenBound]
      rfl
  | right =>
      simp only [graph_m, Logic.Arithmetic.Pairing.right_m, Formula.satisfies,
        Pairing.graph_sat_m, Term.eval_weakenBound]
      rfl
  | pair c d hc hd =>
      simp only [graph_m, pair_m, Formula.satisfies, hc, hd,
        Pairing.graph_sat_m, Term.eval_weakenBound]
      rfl
  | comp c d hc hd =>
      simp only [graph_m, comp_m, Formula.satisfies, hc, hd, Term.eval_weakenBound]
      rfl
  | prec c d hc hd =>
      simp only [graph_m, prec_m, Formula.satisfies, Pairing.graph_sat_m,
        PA.History.graph_sat_m (graph_m c) (iteration_m (graph_m d)) (relation_l c)
          (iteration_l (relation_l d))
          hc (iteration_sat_m (graph_m d) (relation_l d) hd), Term.eval_weakenBound]
      rfl

end YesMetaZFC.Model.Arithmetic.PrimitiveRecursive
end _merged_0_Relation

section _merged_1_Totality
/-! # 每个给定原始递归程序在 PA 模型中的总性与唯一性

外层只对宿主有限程序语法归纳；递归指令的内部步数由已验证的历史公式归纳处理。
这不是模型内部所有程序码的统一全称断言。
-/
namespace YesMetaZFC.Model.Arithmetic.PrimitiveRecursive
open Logic FirstOrder Logic.Arithmetic Logic.Arithmetic.PrimitiveRecursive
set_option autoImplicit false
universe u
variable {ℳ : Structure.{0, 0, 0, u} signature_m}
variable (hPA : Theory.Models ℳ Logic.Arithmetic.PA.theory_m)
include hPA

theorem exists_unique_m (c : code_m) (x : num_l ℳ) :
    ∃ y, relation_l c x y ∧ ∀ z, relation_l c x z → z = y := by
  induction c generalizing x with
  | zero => exact ⟨zero_l ℳ, rfl, fun _ h => h.symm⟩
  | succ => exact ⟨succ_l x, rfl, fun _ h => h.symm⟩
  | left =>
      obtain_dep ⟨a, b, h⟩ := PA.Pairing.surjective_m (PA.delta_models_m hPA) x
      refine ⟨a, ⟨b, h⟩, ?_⟩
      rintro z ⟨w, hw⟩
      exact (PA.Pairing.injective_m (PA.delta_models_m hPA) z w a b hw h).1
  | right =>
      obtain_dep ⟨a, b, h⟩ := PA.Pairing.surjective_m (PA.delta_models_m hPA) x
      refine ⟨b, ⟨a, h⟩, ?_⟩
      rintro z ⟨w, hw⟩
      exact (PA.Pairing.injective_m (PA.delta_models_m hPA) w z a b hw h).2
  | pair c d hc hd =>
      obtain_dep ⟨a, ha, hca⟩ := hc x
      obtain_dep ⟨b, hb, hdb⟩ := hd x
      obtain ⟨p, hp⟩ := Pairing.total_m a b
      refine ⟨p, ⟨a, b, ha, hb, hp⟩, ?_⟩
      rintro z ⟨v, w, hv, hw, hz⟩
      obtain rfl := hca v hv
      obtain rfl := hdb w hw
      exact Pairing.unique_m hz hp
  | comp c d hc hd =>
      obtain_dep ⟨a, ha, hda⟩ := hd x
      obtain_dep ⟨b, hb, hcb⟩ := hc a
      refine ⟨b, ⟨a, ha, hb⟩, ?_⟩
      rintro z ⟨v, hv, hz⟩
      exact hcb z (hda v hv ▸ hz)
  | prec c d hc hd =>
      let R := relation_l (ℳ := ℳ) c
      let S := iteration_l (relation_l (ℳ := ℳ) d)
      have hR (a : num_l ℳ) : ∃ v, R a v := let ⟨v, h, _⟩ := hc a; ⟨v, h⟩
      have hS (a i v : num_l ℳ) : ∃ w, S a i v w := by
        obtain ⟨p, hp⟩ := Pairing.total_m i v
        obtain ⟨q, hq⟩ := Pairing.total_m a p
        obtain_dep ⟨w, hw, _⟩ := hd q
        exact_pack ⟨w, p, q, hp, hq, hw⟩
      have hRu (a v w : num_l ℳ) (hv : R a v) (hw : R a w) : v = w := by
        obtain_dep ⟨z, _, hz⟩ := hc a
        exact (hz v hv).trans (hz w hw).symm
      have hSu (a i v w z : num_l ℳ) (hw : S a i v w) (hz : S a i v z) : w = z := by
        obtain_dep ⟨p, q, hp, hq, hw⟩ := hw
        obtain_dep ⟨r, s, hr, hs, hz⟩ := hz
        obtain rfl := Pairing.unique_m hp hr
        obtain rfl := Pairing.unique_m hq hs
        obtain_dep ⟨t, _, ht⟩ := hd q
        exact (ht w hw).trans (ht z hz).symm
      obtain_dep ⟨a, n, hx⟩ := PA.Pairing.surjective_m (PA.delta_models_m hPA) x
      obtain ⟨y, hy⟩ := PA.History.total_m (graph_m c) (iteration_m (graph_m d)) R S
        (graph_sat_m c) (iteration_sat_m (graph_m d) (relation_l d) (graph_sat_m d)) hPA hR hS a n
      refine ⟨y, ⟨a, n, hx, hy⟩, ?_⟩
      rintro z ⟨v, j, hpair, hz⟩
      obtain ⟨rfl, rfl⟩ := PA.Pairing.injective_m (PA.delta_models_m hPA) v j a n hpair hx
      exact PA.History.unique_m hPA hRu hSu hz hy

theorem total_m (c : code_m) (x : num_l ℳ) : ∃ y, relation_l c x y := by
  obtain_dep ⟨y, h, _⟩ := exists_unique_m hPA c x
  exact ⟨y, h⟩

theorem unique_m (c : code_m) {x y z : num_l ℳ} (hy : relation_l c x y) (hz : relation_l c x z) : y = z := by
  obtain_dep ⟨a, _, h⟩ := exists_unique_m hPA c x
  exact (h y hy).trans (h z hz).symm

end YesMetaZFC.Model.Arithmetic.PrimitiveRecursive
end _merged_1_Totality

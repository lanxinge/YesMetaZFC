import YesMetaZFC.Model.Arithmetic.RCA0.NormalForm
import YesMetaZFC.Model.Arithmetic.ACA0.Tree
import YesMetaZFC.Logic.Arithmetic.RCA0.Pairing
import YesMetaZFC.Model.Interpretation.RelationalEnvironment
import YesMetaZFC.Model.Arithmetic.Z2.Pairing
import YesMetaZFC.Model.Arithmetic.PA.StandardWalk
import YesMetaZFC.Logic.Arithmetic.Recursive.Oracle

section _merged_0_OracleFormula
/-! # 带 oracle 的计算图公式

图模板的三个自由槽依次为输出、输入和 oracle 集。配对直接代入原算术配对图
的双排序译像，递归步复用模型内 β 步行。每个构造都保持正存在片段。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0.OracleFormula
open Logic FirstOrder Logic.Arithmetic.RCA0 Logic.Arithmetic.ACA0.Tree
open Automation.RelationalTranslation (applyTemplate)
open Logic.Arithmetic.Z2.Pairing (pair_m pair_body_m)
set_option autoImplicit false
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.Z2.sort_m.num
local_alias "S" => Logic.Arithmetic.Z2.sort_m.set
noncomputable abbrev Graph_m := OpenFormula τ [N, N, S]
variable {Γ Δ : SortContext τ}

noncomputable abbrev input_m : Num_m Γ [N, N, S] := .fvar (.there .here)
noncomputable abbrev output_m : Num_m Γ [N, N, S] := .fvar .here
noncomputable abbrev oracle_m : Term τ Γ [N, N, S] S := .fvar (.there (.there .here))
noncomputable abbrev one_m : Num_m Γ Δ := Logic.Arithmetic.Z2.succ_m Logic.Arithmetic.Z2.zero_m

noncomputable def call_m (p : Graph_m) (A : Term τ Γ Δ S) (x y : Num_m Γ Δ) : Formula τ Γ Δ :=
  applyTemplate p (.cons y (.cons x (.cons A .nil)))

theorem call_pos_m {p : Graph_m} (hp : Positive_m p) (A : Term τ Γ Δ S) (x y : Num_m Γ Δ) :
    Positive_m (call_m p A x y) := hp.subst_m _ _


noncomputable def pair_g (p q : Graph_m) : Graph_m :=
  .existsE N (.existsE N (.conj (call_m p oracle_m input_m (.bvar (.there .here)))
    (.conj (call_m q oracle_m input_m (.bvar .here))
      (pair_m (.bvar (.there .here)) (.bvar .here) output_m))))

noncomputable def comp_g (p q : Graph_m) : Graph_m :=
  .existsE N (.conj (call_m q oracle_m input_m (.bvar .here)) (call_m p oracle_m (.bvar .here) output_m))

noncomputable def bit_g : Graph_m :=
  let read := Logic.Arithmetic.Z2.mem_m input_m oracle_m
  .disj (.conj read (.equal one_m output_m)) (.conj (.neg read) (.equal Logic.Arithmetic.Z2.zero_m output_m))


noncomputable def next_m (g : Graph_m) (X : Variable Δ S) (a : Variable Δ N) : Step_m Δ := fun i v d =>
  .existsE N (.existsE N (.conj
    (pair_m ((i.weakenBound N).weakenBound N) ((v.weakenBound N).weakenBound N) (.bvar (.there .here)))
    (.conj (pair_m (.fvar a) (.bvar (.there .here)) (.bvar .here))
      (call_m g (.fvar X) (.bvar .here) ((d.weakenBound N).weakenBound N)))))

/-- 先拆输入为 (a,n)，再从 f(a) 沿 g(a,(i,v)) 走 n 步。 -/
noncomputable def prec_g (p q : Graph_m) : Graph_m :=
  let X : Variable [N,N,N,S] S := .there (.there (.there .here))
  let x : Variable [N,N,N,S] N := .there (.there .here)
  let y : Variable [N,N,N,S] N := .there .here
  (Formula.existsE N (.conj (pair_m (.fvar .here) (.bvar .here) (.fvar x))
    (.existsE N (.conj (call_m p (.fvar X) (.fvar .here) (.bvar .here))
      (walk_m (next_m q X .here) (.bvar .here) (.bvar (.there .here)) (.fvar y)))))).existsFreeTop N

theorem pair_pos_m {p q : Graph_m} (hp : Positive_m p) (hq : Positive_m q) : Positive_m (pair_g p q) :=
  .ex (.ex (.conj (call_pos_m hp _ _ _) (.conj (call_pos_m hq _ _ _) (.bounded (pair_bound_m _ _ _)))))

theorem comp_pos_m {p q : Graph_m} (hp : Positive_m p) (hq : Positive_m q) : Positive_m (comp_g p q) :=
  .ex (.conj (call_pos_m hq _ _ _) (call_pos_m hp _ _ _))

theorem bit_pos_m : Positive_m bit_g :=
  .bounded (.disj (.conj (.mem _ _) (.eq _ _)) (.conj (.neg (.mem _ _)) (.eq _ _)))

private theorem beta_pos_m (b c i a : Num_m Γ Δ) : Positive_m (Logic.Arithmetic.Z2.Beta.graph_m b c i a) :=
  .ex (.bounded (.conj (.eq _ _) (.lt _ _)))

theorem walk_pos_m (E : Step_m Δ) (h : ∀ {A} (i a d : Num_m A Δ), Positive_m (E i a d))
    (a n d : Num_m Γ Δ) : Positive_m (walk_m E a n d) :=
  .ex (.ex (.conj (beta_pos_m _ _ _ _) (.conj (beta_pos_m _ _ _ _)
    (.all _ (.ex (.ex (.conj (beta_pos_m _ _ _ _) (.conj (beta_pos_m _ _ _ _) (h _ _ _)))))))))

theorem prec_pos_m {p q : Graph_m} (hp : Positive_m p) (hq : Positive_m q) : Positive_m (prec_g p q) := by
  apply Positive_m.exists_free_m
  refine .ex (.conj (.bounded (pair_bound_m _ _ _)) (.ex (.conj (call_pos_m hp _ _ _) (walk_pos_m _ ?_ _ _ _))))
  intro Γ i a d
  exact .ex (.ex (.conj (.bounded (pair_bound_m _ _ _))
    (.conj (.bounded (pair_bound_m _ _ _)) (call_pos_m hq _ _ _))))

end YesMetaZFC.Model.Arithmetic.RCA0.OracleFormula
end _merged_0_OracleFormula

section _merged_1_OracleRepresentation
/-! # 相对原始递归图的正存在表示

配对和复合的中间值用存在量词表示。原始递归只量化一次 β 历史，
由初值和逐步方程确定末项。图模板对标准数域上的所有集族通用。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0.OracleFormula
open Logic FirstOrder Logic.Arithmetic.RCA0 Logic.Arithmetic.ACA0.Tree
open Logic.Arithmetic.NatPairing Logic.Arithmetic.PrimitiveRecursive
open Automation.RelationalTranslation (templateEnv applyTemplate_satisfies)
open Logic.Arithmetic.Z2.Pairing (pair_m)
set_option autoImplicit false
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.Z2.sort_m.num
local_alias "S" => Logic.Arithmetic.Z2.sort_m.set
variable {C : (Nat → Prop) → Prop} {hC : Nonempty {P // C P}} {Γ Δ : SortContext τ}
local_alias "𝒩" => Z2.set_structure_l standard_m C hC
local_alias "ℳ₀" => Z2.reduct_m 𝒩

noncomputable def Holds_d (p : Graph_m) (A : Z2.set_l 𝒩) (x y : Nat) : Prop :=
  p.satisfies (templateEnv (M := 𝒩) (sorts := [N, N, S]) (.cons y (.cons x (.cons A .nil))))

theorem call_sat_m (p : Graph_m) (η : Env 𝒩 Γ Δ) (A : Term τ Γ Δ S) (x y : Num_m Γ Δ) :
    (call_m p A x y).satisfies η ↔ Holds_d (hC := hC) p (A.eval η) (x.eval η) (y.eval η) :=
  applyTemplate_satisfies η _ _

theorem pair_sat_m (η : Env 𝒩 Γ Δ) (x y z : Num_m Γ Δ) :
    (pair_m x y z).satisfies η ↔ pair_l (x.eval η) (y.eval η) = z.eval η := by
  apply (Z2.Pairing.graph_m η x y z).trans
  let a : Nat := x.eval η
  let b : Nat := y.eval η
  let c : Nat := z.eval η
  change ((Z2.lt_l (ℳ := 𝒩) a b ∧ b*b+a = c) ∨ (¬Z2.lt_l (ℳ := 𝒩) a b ∧ a*a+a+b = c)) ↔ pair_l a b = c
  rw [lt_nat_m]
  by_cases h : a < b <;> simp [pair_l, h]

private theorem next_sat_m (p : Graph_m) (X : Variable Δ S) (a : Variable Δ N) (η : Env 𝒩 Γ Δ)
    (i u v : Num_m Γ Δ) : (next_m p X a i u v).satisfies η ↔
      Holds_d (hC := hC) p (η.freeVal X) (pair_l (η.freeVal a) (pair_l (i.eval η) (u.eval η))) (v.eval η) := by
  simp only [next_m, Formula.satisfies, pair_sat_m, call_sat_m, Term.eval_weakenBound]
  change (∃ k l : Nat, pair_l (i.eval η) (u.eval η) = k ∧ pair_l (η.freeVal a) k = l ∧
    Holds_d (hC := hC) p (η.freeVal X) l (v.eval η)) ↔ _
  simp

noncomputable def Graphs_d (p : Graph_m) (A : Z2.set_l 𝒩) (f : Nat → Nat) : Prop :=
  ∀ x y, Holds_d (hC := hC) p A x y ↔ f x = y

variable {f g : Nat → Nat} {p q : Graph_m}

private theorem pair_spec_m {A : Z2.set_l 𝒩} (hp : Graphs_d (hC := hC) p A f) (hq : Graphs_d (hC := hC) q A g) :
    Graphs_d (hC := hC) (pair_g p q) A (fun x => pair_l (f x) (g x)) := by
  intro x y
  unfold Holds_d
  simp only [pair_g, Formula.satisfies, call_sat_m, pair_sat_m]
  change (∃ u v : Nat, Holds_d (hC := hC) p A x u ∧ Holds_d (hC := hC) q A x v ∧ pair_l u v = y) ↔ _
  constructor
  · rintro ⟨u, v, hu, hv, h⟩
    rwa [(hp x u).mp hu, (hq x v).mp hv]
  · exact fun h => ⟨f x, g x, (hp _ _).mpr rfl, (hq _ _).mpr rfl, h⟩

private theorem comp_spec_m {A : Z2.set_l 𝒩} (hp : Graphs_d (hC := hC) p A f) (hq : Graphs_d (hC := hC) q A g) :
    Graphs_d (hC := hC) (comp_g p q) A (fun x => f (g x)) := by
  intro x y
  unfold Holds_d
  simp only [comp_g, Formula.satisfies, call_sat_m]
  change (∃ u : Nat, Holds_d (hC := hC) q A x u ∧ Holds_d (hC := hC) p A u y) ↔ _
  constructor
  · rintro ⟨u, hu, h⟩
    rw [(hq x u).mp hu]
    exact (hp _ _).mp h
  · exact fun h => ⟨g x, (hq _ _).mpr rfl, (hp _ _).mpr h⟩

private theorem run_walk_m (a n y : Nat) :
    PA.Walk.walk_l (ℳ := ℳ₀) (fun i v d => g (pair_l a (pair_l i v)) = d) (f a) n y ↔
      run_l f g a n = y := by
  exact PA.Walk.standard_iff_m (hC := hC) (fun k => run_l f g a k) (fun _ _ => Iff.rfl) n y

private theorem prec_spec_m {A : Z2.set_l 𝒩} (hp : Graphs_d (hC := hC) p A f) (hq : Graphs_d (hC := hC) q A g) :
    Graphs_d (hC := hC) (prec_g p q) A (fun x => run_l f g (fst_l x) (snd_l x)) := by
  intro x y
  let R (v : Assignment 𝒩 [N,N,N,S]) (i u d : Nat) :=
    Holds_d (hC := hC) q (v (.there (.there (.there .here)))) (pair_l (v .here) (pair_l i u)) d
  have step := ACA0.Tree.walk_sat_m (Γ := [N,N]) (next_m q (.there (.there (.there .here))) .here) R
    (fun η i u d => next_sat_m _ _ _ η i u d)
  unfold Holds_d
  simp only [prec_g, Formula.satisfies_existsFreeTop, Formula.satisfies, pair_sat_m, call_sat_m, step]
  change (∃ a n : Nat, pair_l a n = x ∧ ∃ z : Nat, Holds_d (hC := hC) p A a z ∧
    PA.Walk.walk_l (ℳ := ℳ₀) (fun i u d => Holds_d (hC := hC) q A (pair_l a (pair_l i u)) d) z n y) ↔ _
  have E (a : Nat) : (fun (i u d : num_l ℳ₀) => Holds_d (hC := hC) q A (pair_l a (pair_l i u)) d) =
      (fun i u d => g (pair_l a (pair_l i u)) = d) := by
    funext i u d; exact propext (hq _ _)
  constructor
  · rintro ⟨a, n, rfl, z, hz, hw⟩
    cases (hp a z).mp hz
    rw [E a] at hw
    simpa only [fst_pair_l, snd_pair_l] using (run_walk_m (hC := hC) a n y).mp hw
  · intro h
    refine_pack ⟨fst_l x, snd_l x, pair_unpair_l x, f (fst_l x), (hp _ _).mpr rfl, ?_⟩
    rw [E (fst_l x)]
    exact (run_walk_m (hC := hC) _ _ _).mpr h

/-- 同一个图公式在所有包含指定 oracle 的标准数域扩张中计算同一函数。 -/
noncomputable def Rep_d (X : Nat → Bool) (f : Nat → Nat) : Prop :=
  ∃ p : Graph_m, Positive_m p ∧
    ∀ {C : (Nat → Prop) → Prop} {hC : Nonempty {P // C P}} (A : Z2.set_l (Z2.set_structure_l standard_m C hC)),
      (∀ i, A.val i ↔ X i = true) → Graphs_d (hC := hC) p A f

namespace Rep_d
variable {X : Nat → Bool}

private theorem pair_m (hf : Rep_d X f) (hg : Rep_d X g) : Rep_d X (fun i => pair_l (f i) (g i)) := by
  obtain_dep ⟨p, hp, ep⟩ := hf
  obtain_dep ⟨q, hq, eq⟩ := hg
  exact ⟨pair_g p q, pair_pos_m hp hq, fun A h => pair_spec_m (ep A h) (eq A h)⟩

private theorem comp_m (hf : Rep_d X f) (hg : Rep_d X g) : Rep_d X (fun i => f (g i)) := by
  obtain_dep ⟨p, hp, ep⟩ := hf
  obtain_dep ⟨q, hq, eq⟩ := hg
  exact ⟨comp_g p q, comp_pos_m hp hq, fun A h => comp_spec_m (ep A h) (eq A h)⟩

private theorem prec_m (hf : Rep_d X f) (hg : Rep_d X g) :
    Rep_d X (fun i => run_l f g (fst_l i) (snd_l i)) := by
  obtain_dep ⟨p, hp, ep⟩ := hf
  obtain_dep ⟨q, hq, eq⟩ := hg
  exact ⟨prec_g p q, prec_pos_m hp hq, fun A h => prec_spec_m (ep A h) (eq A h)⟩

private theorem pure_m (hf : primitive_l f) : Rep_d X f := by
  induction hf with
  | zero => exact ⟨.equal Logic.Arithmetic.Z2.zero_m output_m, .bounded (.eq _ _), fun _ _ _ _ => Iff.rfl⟩
  | succ => exact ⟨.equal (Logic.Arithmetic.Z2.succ_m input_m) output_m, .bounded (.eq _ _), fun _ _ _ _ => Iff.rfl⟩
  | left =>
    refine ⟨.existsE N (Logic.Arithmetic.Z2.Pairing.pair_m output_m (.bvar .here) input_m), .ex (.bounded (pair_bound_m _ _ _)), ?_⟩
    intro C hC A _ x y
    simp only [Holds_d, Formula.satisfies, pair_sat_m]
    change (∃ b : Nat, pair_l y b = x) ↔ fst_l x = y
    exact ⟨fun ⟨b, h⟩ => by simpa only [fst_pair_l] using congrArg fst_l h.symm,
      fun h => ⟨snd_l x, h ▸ pair_unpair_l x⟩⟩
  | right =>
    refine ⟨.existsE N (Logic.Arithmetic.Z2.Pairing.pair_m (.bvar .here) output_m input_m), .ex (.bounded (pair_bound_m _ _ _)), ?_⟩
    intro C hC A _ x y
    simp only [Holds_d, Formula.satisfies, pair_sat_m]
    change (∃ a : Nat, pair_l a y = x) ↔ snd_l x = y
    exact ⟨fun ⟨a, h⟩ => by simpa only [snd_pair_l] using congrArg snd_l h.symm,
      fun h => ⟨fst_l x, h ▸ pair_unpair_l x⟩⟩
  | pair _ _ ih jh => exact pair_m ih jh
  | comp _ _ ih jh => exact comp_m ih jh
  | prec _ _ ih jh => exact prec_m ih jh

end Rep_d

/-- 每个相对原始递归验证器都有统一的正存在图。 -/
theorem represent_m {X : Nat → Bool} (hf : Logic.Arithmetic.Recursive.Oracle.Prim X f) : Rep_d X f := by
  induction hf with
  | pure h => exact Rep_d.pure_m h
  | bit =>
    refine ⟨bit_g, bit_pos_m, ?_⟩
    intro C hC A hA x y
    change ((A.val x ∧ 1 = y) ∨ (¬A.val x ∧ 0 = y)) ↔ Logic.Arithmetic.Recursive.Oracle.bit_l X x = y
    cases e : X x <;> simp [Logic.Arithmetic.Recursive.Oracle.bit_l, hA, e]
  | pair _ _ ih jh => exact Rep_d.pair_m ih jh
  | comp _ _ ih jh => exact Rep_d.comp_m ih jh
  | prec _ _ ih jh => exact Rep_d.prec_m ih jh

end YesMetaZFC.Model.Arithmetic.RCA0.OracleFormula
end _merged_1_OracleRepresentation

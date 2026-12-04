import YesMetaZFC.Logic.Arithmetic.Recursive.Certificate
import YesMetaZFC.Model.Arithmetic.PrimitiveRecursive.Numeral
import YesMetaZFC.Model.Arithmetic.PA.Overspill

/-! # 可判定宿主谓词在标准数码上的算术表示 -/
namespace YesMetaZFC.Model.Arithmetic.PA.StdRecursive
open Logic FirstOrder Logic.Arithmetic
open Logic.Arithmetic.PrimitiveRecursive (code_m eval_l complete_m)
open Logic.Arithmetic.Recursive (Ce_d)
set_option autoImplicit false
universe u
variable {A : Structure.{0,0,0,u} signature_m}
local notation "N" => Numeral.value_l (ℳ := A)

private def check_d (c : code_m) (x t : num_l A) : Prop :=
  ∃ p, Pairing.graph_l x t p ∧ PrimitiveRecursive.relation_l c p (N 1)

private def check_m (c : code_m) {Γ Δ : SortContext signature_m}
    (x t : Term signature_m Γ Δ .num) : Formula signature_m Γ Δ :=
  .existsE .num (.conj
    (Logic.Arithmetic.Pairing.graph_m (x.weakenBound sort_m.num) (t.weakenBound sort_m.num) (.bvar .here))
    (Logic.Arithmetic.PrimitiveRecursive.graph_m c (.bvar .here) (succ_m zero_m)))

private theorem check_sat_m (c : code_m) {Γ Δ : SortContext signature_m} (ρ : Env A Γ Δ)
    (x t : Term signature_m Γ Δ .num) : (check_m c x t).satisfies ρ ↔ check_d c (x.eval ρ) (t.eval ρ) := by
  simp only [check_m, Formula.satisfies, Pairing.graph_sat_m, PrimitiveRecursive.graph_sat_m,
    Term.eval_weakenBound]
  rfl

private theorem check_num_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m) (c : code_m) (i j : Nat) :
    check_d c (N i) (N j) ↔ eval_l c (NatPairing.pair_l i j) = 1 := by
  let k := NatPairing.pair_l i j
  have hp : Pairing.graph_l (N i) (N j) (N k) := Numeral.pair_m h i j
  constructor
  · rintro ⟨p, hq, hc⟩
    have e := Pairing.unique_m hq hp
    exact Numeral.injective_m (PA.q_models_m h) ((PrimitiveRecursive.numeral_iff_m h c k (N 1)).mp (e ▸ hc))
  · intro e
    exact ⟨N k, hp, (PrimitiveRecursive.numeral_iff_m h c k (N 1)).mpr (congrArg N e)⟩

private theorem std_check_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m) {P : Nat → Prop} (p : Ce_d P) :
    ∃ c, ∀ i, P i ↔ ∃ j, check_d (A := A) c (N i) (N j) := by
  obtain ⟨f,hf,hp⟩ := p
  obtain ⟨c,e⟩ := complete_m hf
  exact ⟨c, fun i => by simpa only [check_num_m h, e] using hp i⟩

private def apart_m (c d : code_m) : OpenFormula signature_m [.num] :=
  let Δ : SortContext signature_m := [.num,.num,.num,.num]
  let x : Term signature_m [] Δ .num := .fvar (.there (.there .here))
  let y : Term signature_m [] Δ .num := .fvar (.there .here)
  let z : Term signature_m [] Δ .num := .fvar .here
  let b : Term signature_m [] Δ .num := .fvar (.there (.there (.there .here)))
  let φ := Formula.imp (lt_m x b) (.imp (lt_m y b) (.imp (lt_m z b) (.neg (.conj (check_m c x y) (check_m d x z)))))
  ((φ.forallFreeTop sort_m.num).forallFreeTop sort_m.num).forallFreeTop sort_m.num

private theorem apart_sat_m (c d : code_m) (b : num_l A) :
    (apart_m c d).satisfies (Env.empty.pushFree b) ↔
      ∀ x y z : num_l A, lt_l x b → lt_l y b → lt_l z b → ¬ (check_d c x y ∧ check_d d x z) := by
  simp only [apart_m, Formula.satisfies_forallFreeTop, Formula.satisfies, lt_sat_m, check_sat_m, Term.eval]
  rfl

private def accepts_m (c : code_m) : OpenFormula signature_m [.num,.num] :=
  (Formula.conj (lt_m (.fvar .here) (.fvar (.there (.there .here))))
    (check_m c (.fvar (.there .here)) (.fvar .here))).existsFreeTop sort_m.num

private theorem accepts_sat_m (c : code_m) (b x : num_l A) :
    (accepts_m c).satisfies ((Env.empty.pushFree b).pushFree x) ↔
      ∃ t : num_l A, lt_l t b ∧ check_d c x t := by
  simp only [accepts_m, Formula.satisfies_existsFreeTop, Formula.satisfies, lt_sat_m, check_sat_m, Term.eval]
  rfl

/-- 正反证书在每个标准有限区间内互斥。溢流给出同一个界，同时保留所有标准证书。 -/
theorem std_rep_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
    (non : ∃ b : num_l A, ¬ Numeral.Std_d b) {P : Nat → Prop}
    (pos : Ce_d P) (neg : Ce_d (fun i => ¬ P i)) :
    ∃ (b : num_l A) (φ : OpenFormula signature_m [.num,.num]),
      ∀ i, φ.satisfies ((Env.empty.pushFree b).pushFree (N i)) ↔ P i := by
  classical
  obtain ⟨c,left⟩ := std_check_m h pos
  obtain ⟨d,right⟩ := std_check_m h neg
  -- 界为标准数码时，输入和两份证书也只能是标准数码。
  have finite (k : Nat) : (apart_m c d).satisfies (Env.empty.pushFree (N k)) := by
    apply (apart_sat_m c d (N k)).mpr
    intro x y z hx hy hz ⟨hc,hd⟩
    obtain ⟨i,ex⟩ := (Numeral.lt_value_m h k).mp hx
    obtain ⟨j,ey⟩ := (Numeral.lt_value_m h k).mp hy
    obtain ⟨l,ez⟩ := (Numeral.lt_value_m h k).mp hz
    exact (right i.val).mpr ⟨l.val, ez ▸ (ex ▸ hd)⟩ ((left i.val).mpr ⟨j.val, ey ▸ (ex ▸ hc)⟩)
  obtain ⟨b,nb,hb⟩ := overspill_m h (non.imp (fun _ nh i e => nh ⟨i,e⟩)) (apart_m c d) Env.empty finite
  -- 非标准界以下保留了所有标准证书。若其下出现另一种证书，便违反互斥性。
  have below (i : Nat) : lt_l (N i) b := Numeral.lt_nonstd_m h (fun ⟨j,e⟩ => nb j e) i
  refine ⟨b, accepts_m c, fun i => (accepts_sat_m c b (N i)).trans ⟨?_, ?_⟩⟩
  · rintro ⟨t,ht,hc⟩
    apply Classical.byContradiction
    intro np
    obtain ⟨j,hd⟩ := (right i).mp np
    exact (apart_sat_m c d b).mp hb (N i) t (N j) (below i) ht (below j) ⟨hc,hd⟩
  · intro hi
    obtain ⟨j,hc⟩ := (left i).mp hi
    exact ⟨N j,below j,hc⟩

/-- 存在一份左侧证书，并且编号不大于它的证书都不被右侧接受。 -/
private def compare_m (c d : code_m) : OpenFormula signature_m [.num] :=
  let earlier : OpenFormula signature_m [.num,.num,.num] :=
    .imp (le_m (.fvar .here) (.fvar (.there .here)))
      (.neg (check_m d (.fvar (.there (.there .here))) (.fvar .here)))
  (Formula.conj (check_m c (.fvar (.there .here)) (.fvar .here))
    (earlier.forallFreeTop sort_m.num)).existsFreeTop sort_m.num

private theorem compare_sat_m (c d : code_m) (x : num_l A) :
    (compare_m c d).satisfies (Env.empty.pushFree x) ↔
      ∃ t : num_l A, check_d c x t ∧ ∀ s, le_l s t → ¬ check_d d x s := by
  simp only [compare_m, Formula.satisfies_existsFreeTop, Formula.satisfies_forallFreeTop,
    Formula.satisfies, check_sat_m, le_sat_m, Term.eval]
  rfl

/-- 比较两边的证书。恰有一边在宿主接受时，标准输入上的模型判断也选择那一边。 -/
theorem std_compare_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
    {P Q : Nat → Prop} (p : Ce_d P) (q : Ce_d Q) :
    ∃ (φ : OpenFormula signature_m [.num]), ∀ i,
      (P i → ¬ Q i → φ.satisfies (Env.empty.pushFree (N i))) ∧
      (Q i → ¬ P i → ¬ φ.satisfies (Env.empty.pushFree (N i))) := by
  obtain ⟨c,hc⟩ := std_check_m h p
  obtain ⟨d,hd⟩ := std_check_m h q
  refine ⟨compare_m c d, fun i => ⟨?_, ?_⟩⟩
  · intro pi nq
    obtain ⟨t,ht⟩ := (hc i).mp pi
    refine (compare_sat_m c d (N i)).mpr ⟨N t, ht, fun s hs hds => ?_⟩
    obtain ⟨j,e⟩ := (Numeral.le_value_m h t).mp hs
    exact nq ((hd i).mpr ⟨j.val, e ▸ hds⟩)
  · intro qi np v
    obtain ⟨s,hs⟩ := (hd i).mp qi
    obtain ⟨t,ht,stop⟩ := (compare_sat_m c d (N i)).mp v
    rcases le_total_m (PA.delta_models_m h) t (N s) with e | e
    · obtain ⟨j,e⟩ := (Numeral.le_value_m h s).mp e
      exact np ((hc i).mpr ⟨j.val,e ▸ ht⟩)
    · exact stop (N s) e hs

end YesMetaZFC.Model.Arithmetic.PA.StdRecursive

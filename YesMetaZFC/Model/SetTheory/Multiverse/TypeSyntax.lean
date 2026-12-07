import YesMetaZFC.Model.SetTheory.Multiverse.EffectiveCodes
import YesMetaZFC.Logic.Arithmetic.Effective.NumericSyntax

/-! # 有限参数型的公式枚举

在原 Gödel 编码上用燃料读取公式。原子中的越界变元补为真式。
读码时可同时重命名自由变元，以便在型中加入标准系统的集合参数。
-/

namespace YesMetaZFC.SetTheory.Multiverse.GhSyntax
open Logic FirstOrder Automation.SyntaxNatCoding
open Arithmetic.PrimitiveRecursive Arithmetic.Recursive
open Arithmetic.NatPairing (pair_l)
local_alias "s" => SetSort.set
local_alias "bp" => FirstOrder.NatPairing.pair
local_alias "enc" => formula_encode pure_symbols_l
set_option backward.isDefEq.respectTransparency false

private noncomputable def slot_m : (Δ : SortContext ℒ) → (n : Nat) → n < Δ.length → Variable Δ s
  | .set :: _, 0, _ => .here
  | .set :: Δ, n+1, h => .there (slot_m Δ n (Nat.lt_of_succ_lt_succ h))

@[simp] private theorem slot_index_l (Δ : SortContext ℒ) (n : Nat) (h : n < Δ.length) :
    (slot_m Δ n h).index = n := by
  induction Δ generalizing n with
  | nil => exact (Nat.not_lt_zero _ h).elim
  | cons a Δ ih =>
    cases a
    cases n with
    | zero => rfl
    | succ n => exact congrArg Nat.succ (ih n _)

@[simp] private theorem slot_of_l {Δ : SortContext ℒ} (i : Variable Δ s) :
    slot_m Δ i.index i.index_lt_length = i := by
  induction Δ with
  | nil => cases i
  | cons a Δ ih =>
    cases a
    cases i with
    | here => rfl
    | there i => exact congrArg Variable.there (ih i)

private noncomputable abbrev Tm (Γ Δ : SortContext ℒ) := FirstOrder.Term ℒ Γ Δ s
private noncomputable abbrev Fm (Γ Δ : SortContext ℒ) := FirstOrder.Formula ℒ Γ Δ

private noncomputable def tm_m (Γ Δ Θ : SortContext ℒ) (ρ : VariableRenaming Δ Θ) (j : Nat) : Option (Tm Γ Θ) :=
  let i := rest j
  if tag j = 0 then
    if h : i < Γ.length then some (.bvar (slot_m Γ i h)) else none
  else if h : i < Δ.length then some (.fvar (ρ (slot_m Δ i h))) else none

private noncomputable def atom_m {Γ Δ : SortContext ℒ} (isMem : Bool) (a b : Option (Tm Γ Δ)) : Fm Γ Δ :=
  match a, b with
  | some t, some u => if isMem then .rel .membership (.cons t (.cons u .nil)) else .equal t u
  | _, _ => .truth

private noncomputable def node_m {Γ Δ : SortContext ℒ} (t u : Option (Tm Γ Δ)) (a b : Fm Γ Δ)
    (q : Fm (s :: Γ) Δ) : Nat → Fm Γ Δ
  | 0 => .falsum
  | 1 => .truth
  | 2 => atom_m true t u
  | 3 => atom_m false t u
  | 4 => .neg a
  | 5 => .conj a b
  | 6 => .disj a b
  | 7 => .imp a b
  | 8 => .iff a b
  | 9 => .forallE s q
  | 10 => .existsE s q
  | _+11 => .falsum

/-- 在每个原公式的数码上返回原公式的自由变元重命名。 -/
noncomputable def read_m (Γ Δ Θ : SortContext ℒ) (ρ : VariableRenaming Δ Θ) : Nat → Nat → Fm Γ Θ
  | 0, _ => .falsum
  | k+1, n =>
    node_m (tm_m Γ Δ Θ ρ (left n)) (tm_m Γ Δ Θ ρ (right n))
      (read_m Γ Δ Θ ρ k (left n)) (read_m Γ Δ Θ ρ k (right n))
      (read_m (s :: Γ) Δ Θ ρ k (left n)) (tag n)
termination_by structural k _ => k

private theorem read_zero_l {Γ Δ Θ : SortContext ℒ} (ρ : VariableRenaming Δ Θ) (n : Nat) :
    read_m Γ Δ Θ ρ 0 n = .falsum := rfl

private theorem read_next_l {Γ Δ Θ : SortContext ℒ} (ρ : VariableRenaming Δ Θ) (k n : Nat) :
    read_m Γ Δ Θ ρ (k+1) n = node_m (tm_m Γ Δ Θ ρ (left n)) (tm_m Γ Δ Θ ρ (right n))
      (read_m Γ Δ Θ ρ k (left n)) (read_m Γ Δ Θ ρ k (right n))
      (read_m (s :: Γ) Δ Θ ρ k (left n)) (tag n) := rfl

private theorem bp_pos_l (i j : Nat) : 0 < bp i j :=
  Nat.zero_lt_of_lt (pair_grows_l i j)

private theorem base_false_l : bp 0 0 = 1 := rfl
private theorem base_true_l : bp 1 0 = 2 := rfl
private theorem sort_code_l (a : (ℒ).SortSymbol) : pure_symbols_l.sort.encode a = 0 := rfl
private theorem rel_code_l (a : (ℒ).RelSymbol) : pure_symbols_l.relation.encode a = 0 := rfl
private theorem tm_ne_l {Γ Δ : SortContext ℒ} (t : Tm Γ Δ) : term_encode pure_symbols_l t ≠ 0 := by
  match t with
  | .bvar _ | .fvar _ => exact Nat.ne_of_gt (bp_pos_l _ _)

attribute [local irreducible] FirstOrder.NatPairing.pair tag rest left right read_m

@[simp] private theorem lift_id_l {Γ : SortContext ℒ} :
    @VariableRenaming.lift SetSort Γ Γ s VariableRenaming.id = @VariableRenaming.id SetSort (s :: Γ) := by
  funext t i
  cases i <;> rfl

private theorem tm_at_l {Γ Δ Θ : SortContext ℒ} (ρ : VariableRenaming Δ Θ) (t : Tm Γ Δ) :
    tm_m Γ Δ Θ ρ (rest (term_encode pure_symbols_l t)) = some (t.rename (Renaming.free ρ)) := by
  match t with
  | .bvar i => simp [tm_m, term_encode, pure_symbols_l, Term.rename, Term.renameMapped, Renaming.free,
      VariableRenaming.id, i.index_lt_length]
  | .fvar i => simp [tm_m, term_encode, pure_symbols_l, Term.rename, Term.renameMapped, Renaming.free,
      i.index_lt_length]

private theorem read_base_l {Γ Δ Θ : SortContext ℒ} (ρ : VariableRenaming Δ Θ) (k : Nat) :
    read_m Γ Δ Θ ρ (k+1) (bp 0 0) = .falsum ∧ read_m Γ Δ Θ ρ (k+1) (bp 1 0) = .truth := by
  constructor <;> (rewrite [read_next_l, tag_pair]; rfl)

private theorem read_atom_l {Γ Δ Θ : SortContext ℒ} (ρ : VariableRenaming Δ Θ) (k : Nat) (a b : Tm Γ Δ) :
    read_m Γ Δ Θ ρ (k+1) (enc (.rel .membership (.cons a (.cons b .nil)))) =
      (.rel .membership (.cons a (.cons b .nil)) : Fm Γ Δ).renameFree ρ ∧
    read_m Γ Δ Θ ρ (k+1) (enc (.equal a b)) = (.equal a b : Fm Γ Δ).renameFree ρ := by
  constructor
  all_goals
    rewrite [read_next_l]
    simp only [formula_encode, arguments_encode, rel_code_l, tag_pair, node_m]
    simp [left, right, tm_at_l, atom_m, Formula.renameFree, Formula.rename, Formula.renameMapped,
      Renaming.free, Term.rename, Arguments.renameMapped]

private theorem read_neg_l {Γ Δ Θ : SortContext ℒ} (ρ : VariableRenaming Δ Θ) (k a : Nat) :
    read_m Γ Δ Θ ρ (k+1) (bp 4 a) = .neg (read_m Γ Δ Θ ρ k a) := by
  rewrite [read_next_l, tag_pair]
  simp [node_m, left]

private theorem read_bin_l {Γ Δ Θ : SortContext ℒ} (ρ : VariableRenaming Δ Θ) (k t a b : Nat)
    (h₁ : 5 ≤ t) (h₂ : t ≤ 8) :
    read_m Γ Δ Θ ρ (k+1) (bp t (bp a b)) =
      node_m none none (read_m Γ Δ Θ ρ k a) (read_m Γ Δ Θ ρ k b) .falsum t := by
  have h : t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> (rewrite [read_next_l, tag_pair]; simp [node_m, left, right])

private theorem read_quant_l {Γ Δ Θ : SortContext ℒ} (ρ : VariableRenaming Δ Θ) (k a : Nat) :
    read_m Γ Δ Θ ρ (k+1) (bp 9 (bp 0 a)) = .forallE s (read_m (s :: Γ) Δ Θ ρ k a) ∧
    read_m Γ Δ Θ ρ (k+1) (bp 10 (bp 0 a)) = .existsE s (read_m (s :: Γ) Δ Θ ρ k a) := by
  constructor <;> (rewrite [read_next_l, tag_pair]; simp [node_m, left])

theorem read_encode_l {Γ Δ Θ : SortContext ℒ} (ρ : VariableRenaming Δ Θ) (φ : Fm Γ Δ) {k : Nat}
    (h : enc φ < k) : read_m Γ Δ Θ ρ k (enc φ) = φ.renameFree ρ := by
  induction k generalizing Γ with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ k ih =>
    have u (t a : Nat) (q : bp t a < k+1) : a < k :=
      Nat.lt_of_lt_of_le (pair_grows_l _ _) (Nat.le_of_lt_succ q)
    have l (t a b : Nat) (q : bp t (bp a b) < k+1) : a < k :=
      Nat.lt_trans (pair_left_grows_l _ _) (u _ _ q)
    have r (t a b : Nat) (q : bp t (bp a b) < k+1) : b < k :=
      Nat.lt_trans (pair_grows_l _ _) (u _ _ q)
    cases φ with
    | falsum => exact (read_base_l ρ k).1
    | truth => exact (read_base_l ρ k).2
    | rel f ts =>
      cases f
      match ts with
      | .cons a (.cons b .nil) => exact (read_atom_l ρ k a b).1
    | @equal Γ Δ t a b =>
      cases t
      exact (read_atom_l ρ k a b).2
    | neg a =>
      rewrite [formula_encode, read_neg_l]
      rw [ih a (u 4 (enc a) h)]
      rfl
    | conj a b | disj a b | imp a b | iff a b =>
      rewrite [formula_encode, read_bin_l ρ k]
      · rw [ih a (l _ (enc a) (enc b) h), ih b (r _ (enc a) (enc b) h)]
        rfl
      · decide
      · decide
    | forallE t a | existsE t a =>
      cases t
      rewrite [formula_encode, sort_code_l]
      first | rewrite [(read_quant_l ρ k (enc a)).1] | rewrite [(read_quant_l ρ k (enc a)).2]
      rw [ih a (r _ 0 (enc a) h)]
      simp only [Formula.renameFree, Renaming.free, Formula.rename, Formula.renameMapped]
      congr 1
      exact (congrArg (fun q => a.renameMapped q ρ) lift_id_l).symm

private noncomputable def tm_num_l (ν : Nat → Nat) (b f j : Nat) : Nat :=
  let i := rest j
  if tag j = 0 then
    if i < b then bp 0 (bp 0 i) else 0
  else if i < f then bp 0 (bp 1 (ν i)) else 0

private theorem tm_num_eq_l {Γ Δ Θ : SortContext ℒ} (ρ : VariableRenaming Δ Θ) (ν : Nat → Nat)
    (h : ∀ i : Variable Δ s, (ρ i).index = ν i.index) (j : Nat) :
    tm_num_l ν Γ.length Δ.length j = ((tm_m Γ Δ Θ ρ j).map (term_encode pure_symbols_l)).getD 0 := by
  by_cases t : tag j = 0
  · by_cases e : rest j < Γ.length <;> simp [tm_num_l, tm_m, t, e, term_encode, pure_symbols_l]
  · by_cases e : rest j < Δ.length
    · simp only [tm_num_l, tm_m, ite_eq_right t, ite_eq_left e, dite_eq_left e]
      change bp 0 (bp 1 (ν (rest j))) = bp 0 (bp 1 (ρ (slot_m Δ (rest j) e)).index)
      rw [h, slot_index_l]
    · simp only [tm_num_l, tm_m, ite_eq_right t, ite_eq_right e, dite_eq_right e]
      rfl

private noncomputable def bp_p (a b : Prog) : Prog :=
  .bin (fun n => bp (fst_l n) (snd_l n)) (.prim_m (pr_pair_l .left .right)) a b

@[simp] private theorem bp_val_l (q : Nat → Nat) (e : Nat) (a b : Prog) :
    (bp_p a b).value q e = bp (a.value q e) (b.value q e) := by
  simp [bp_p, Prog.value]

private noncomputable def tm_p {ν : Nat → Nat} (hν : Rec_d ν) (b f j : Prog) : Prog := open Prog in
  let i := j.app rest (.prim_m rest_pr)
  .branch ((j.app tag (.prim_m tag_pr)).eq (lit 0))
    (.branch (i.lt b) (bp_p (lit 0) (bp_p (lit 0) i)) (lit 0))
    (.branch (i.lt f) (bp_p (lit 0) (bp_p (lit 1) (i.app ν hν))) (lit 0))

@[simp] private theorem tm_val_l {ν : Nat → Nat} (hν : Rec_d ν) (q : Nat → Nat) (e : Nat) (b f j : Prog) :
    (tm_p hν b f j).value q e = tm_num_l ν (b.value q e) (f.value q e) (j.value q e) := by
  simp only [tm_p, tm_num_l, Prog.value, Prog.value_eq, Prog.value_lt, Prog.value_app, Prog.value_lit, bp_val_l]
  by_cases a : tag (j.value q e) = 0 <;>
    by_cases b' : rest (j.value q e) < b.value q e <;>
    by_cases f' : rest (j.value q e) < f.value q e <;> simp [a,b',f']

private noncomputable def read_p {ν : Nat → Nat} (hν : Rec_d ν) : Prog := open Prog in
  let x := var 0
  let b := x.left
  let f := x.right.left
  let n := x.right.right
  let l := n.app left (.prim_m left_pr)
  let r := n.app right (.prim_m right_pr)
  let ask b m := (.call (b.pair (f.pair m)) : Prog).add (lit 1)
  let a := ask b l
  let c := ask b r
  let t := tm_p hν b f l
  let u := tm_p hν b f r
  let atom w := .branch t (.branch u w (lit 2)) (lit 2)
  let rel := bp_p (lit 2) (bp_p (lit 0) ((bp_p t ((bp_p u (lit 0)).add (lit 1))).add (lit 1)))
  let eq := bp_p (lit 3) (bp_p t u)
  let bi i := bp_p (lit i) (bp_p a c)
  let qu i := bp_p (lit i) (bp_p (lit 0) (ask (b.add (lit 1)) l))
  (switch (n.app tag (.prim_m tag_pr)) [lit 1, lit 2, atom rel, atom eq, bp_p (lit 4) a,
    bi 5, bi 6, bi 7, bi 8, qu 9, qu 10]).sub (lit 1)

attribute [local irreducible] read_p tm_p Prog.value Prog.compute Prog.switch

private theorem read_num_l {Γ Δ Θ : SortContext ℒ} (ρ : VariableRenaming Δ Θ) {ν : Nat → Nat} (hν : Rec_d ν)
    (hi : ∀ i : Variable Δ s, (ρ i).index = ν i.index) (k n : Nat) :
    (read_p hν).compute k (pair_l Γ.length (pair_l Δ.length n)) + 1 = enc (read_m Γ Δ Θ ρ k n) := by
  induction k generalizing Γ n with
  | zero =>
    rw [Prog.compute_zero, read_zero_l]
    exact base_false_l.symm
  | succ k ih =>
    rw [Prog.compute_step, read_next_l]
    let run := (read_p hν).compute k
    have run_eq {Γ : SortContext ℒ} (n : Nat) :
        run (pair_l Γ.length (pair_l Δ.length n)) + 1 = enc (read_m Γ Δ Θ ρ k n) := ih n
    change (read_p hν).value run (pair_l (pair_l Γ.length (pair_l Δ.length n)) 0) + 1 = _
    simp only [read_p, Prog.value_sub, Prog.value_switch, Prog.value_app, Prog.input_entry,
      Prog.value_var, Prog.value_right, snd_pair_l, Prog.value_lit]
    match tag n with
    | 0 | 1 => simp [node_m, formula_encode, base_false_l, base_true_l]
    | 2 | 3 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        Prog.value, tm_val_l, Prog.input_entry, Prog.value_var, Prog.value_left, Prog.value_right,
        fst_pair_l, snd_pair_l, Prog.value_app, bp_val_l, Prog.value_add, Prog.value_lit, tm_num_eq_l ρ ν hi]
      cases tm_m Γ Δ Θ ρ (left n) <;> cases tm_m Γ Δ Θ ρ (right n) <;>
        simp [node_m, atom_m, formula_encode, arguments_encode, rel_code_l, tm_ne_l,
          base_true_l, Nat.sub_add_cancel (Nat.succ_le_of_lt (bp_pos_l _ _))]
    | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      simp only [node_m, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        bp_val_l, Prog.value_add, Prog.value_lit, Prog.value, Prog.value_pair, Prog.input_entry, Prog.value_var,
        Prog.value_left, Prog.value_right, fst_pair_l, snd_pair_l, Prog.value_app, ← List.length_cons (a := s),
        run_eq, formula_encode, sort_code_l, Nat.sub_add_cancel (Nat.succ_le_of_lt (bp_pos_l _ _))]
    | _+11 => simp [node_m, formula_encode, base_false_l]

theorem read_rec_l {Γ Δ Θ : SortContext ℒ} (ρ : VariableRenaming Δ Θ) {ν : Nat → Nat} (hν : Rec_d ν)
    (hi : ∀ i : Variable Δ s, (ρ i).index = ν i.index) :
    Rec_d (fun n => enc (read_m Γ Δ Θ ρ (n+1) n)) := by
  have h := (read_p hν).compute_rec (Rec_d.id_m.add_m (.const_m 1))
    ((Rec_d.const_m Γ.length).pair_m ((Rec_d.const_m Δ.length).pair_m Rec_d.id_m))
  simpa only [id, read_num_l ρ hν hi] using h.add_m (.const_m 1)

theorem rename_id_l {Γ Δ : SortContext ℒ} (φ : Fm Γ Δ) : φ.renameFree VariableRenaming.id = φ := by
  have term {Γ Δ : SortContext ℒ} (t : Tm Γ Δ) :
      t.renameMapped VariableRenaming.id VariableRenaming.id = t := by
    match t with
    | .bvar _ | .fvar _ => rfl
  change φ.renameMapped VariableRenaming.id VariableRenaming.id = φ
  induction φ with
  | falsum | truth => rfl
  | equal t u =>
    rename_i a
    cases a
    simp only [Formula.renameMapped, term]
  | rel r ts =>
    cases r
    match ts with
    | .cons t (.cons u .nil) => simp only [Formula.renameMapped, Arguments.renameMapped, term]
  | neg φ ih => simp only [Formula.renameMapped, ih]
  | conj φ ψ ih jh | disj φ ψ ih jh | imp φ ψ ih jh | iff φ ψ ih jh =>
    simp only [Formula.renameMapped, ih, jh]
  | forallE a φ ih | existsE a φ ih =>
    cases a
    simp only [Formula.renameMapped]
    congr 1
    exact (congrArg (fun q => φ.renameMapped q VariableRenaming.id) lift_id_l).trans ih

end YesMetaZFC.SetTheory.Multiverse.GhSyntax

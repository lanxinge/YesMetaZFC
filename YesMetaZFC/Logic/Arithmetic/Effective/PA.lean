import YesMetaZFC.Logic.Arithmetic.Effective.Transform

/-! # Robinson 公理与完整 PA 归纳模式的有效枚举 -/
namespace YesMetaZFC.Logic.Arithmetic.Effective
open FirstOrder NatPairing Recursive
open PrimitiveRecursive (fst_l snd_l fst_pair_l snd_pair_l run_l primitive_l)
set_option autoImplicit false
local_alias "s" => sort_m.num

private noncomputable def q_no : Robinson.base_m → Nat
  | .nonzero => 0 | .injective => 1 | .predecessor => 2 | .add_zero => 3
  | .add_succ => 4 | .mul_zero => 5 | .mul_succ => 6

private noncomputable def q_at : Nat → Option Robinson.base_m
  | 0 => some .nonzero | 1 => some .injective | 2 => some .predecessor | 3 => some .add_zero
  | 4 => some .add_succ | 5 => some .mul_zero | 6 => some .mul_succ | _+7 => none

@[simp] private theorem q_at_no (k : Robinson.base_m) : q_at (q_no k) = some k := by cases k <;> rfl

noncomputable def pa_ax_m : Axioms (d := signature_m.funcDomain) PA.theory_m := fun n =>
  let p := data_l n
  if n = 0 then none else
  match tag_l n with
  | 0 => (q_at p).map (fun k => ⟨Q.sentence_m k,.robinson (.base k)⟩)
  | 1 => (fm_at arith_m [] (s::ctx (fst_l p)) (snd_l p)).map
      (fun φ => ⟨_,.induction φ⟩)
  | _+2 => none

theorem pa_covers_m : pa_ax_m.Covers := by
  intro p h
  match h with
  | .robinson (.base k) => exact ⟨node_l 0 (q_no k),.robinson (.base k),by simp [pa_ax_m]⟩
  | .induction (Δ := Δ) φ =>
    let b := fm_code arith_m φ
    let i := node_l 1 (pair_l Δ.length b)
    refine ⟨i,.induction φ,?_⟩
    simp only [i,pa_ax_m,node_pos,ite_false,tag_node,data_node,snd_pair_l]
    let run (Θ : List sort_m) : Option {p : Sentence signature_m // PA.theory_m p} :=
      (fm_at arith_m [] (s::Θ) b).map
      (fun ψ => ⟨_,PA.axiom_m.induction ψ⟩)
    change run (ctx (fst_l (data_l i))) = _
    have e : ctx (fst_l (data_l i)) = Δ := by simp [i,ctx_length]
    rw [e]
    simp [run,b]

theorem Rec_d_node_m {f g : Nat → Nat} (hf : Rec_d f) (hg : Rec_d g) :
    Rec_d (fun z => node_l (f z) (g z)) := (hf.pair_m hg).add_m (.const_m 1)

noncomputable def zero_code_l : Nat := node_l 2 (pair_l 0 0)
noncomputable def succ_code_l (x : Nat) : Nat := node_l 2 (pair_l 1 (node_l x 0))

theorem succ_code_rec {f : Nat → Nat} (h : Rec_d f) : Rec_d (fun i => succ_code_l (f i)) :=
  Rec_d_node_m (.const_m 2) ((Rec_d.const_m 1).pair_m (Rec_d_node_m h (.const_m 0)))

theorem numeral_code_rec : Rec_d (fun n => tm_code arith_m (numeral_m (Γ := []) (Δ := []) n)) := by
  have h : Rec_d (fun z => succ_code_l (snd_l (snd_l z))) := succ_code_rec (Rec_d.snd_m (.prim_m .right))
  have e (n : Nat) : run_l (fun _ => zero_code_l) (fun z => succ_code_l (snd_l (snd_l z))) 0 n =
      tm_code arith_m (numeral_m (Γ := []) (Δ := []) n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [run_l,snd_pair_l,snd_pair_l,ih]; rfl
  simpa only [e,id] using Rec_d.run_m (.const_m zero_code_l) h (.const_m 0) .id_m

private noncomputable def vargs_p : Prog :=
  let x := Prog.var 0
  let n := x.left
  let j := x.right
  .branch n (Prog.node (Prog.node (Prog.lit 1) j)
    (.call ((n.sub (Prog.lit 1)).pair (j.add (Prog.lit 1))))) (Prog.lit 0)

private noncomputable def vargs_l (n j : Nat) := vargs_p.compute n (pair_l n j)

private theorem vargs_rec {n j : Nat → Nat} (hn : Rec_d n) (hj : Rec_d j) :
    Rec_d (fun x => vargs_l (n x) (j x)) := vargs_p.compute_rec hn (hn.pair_m hj)

private theorem vargs_succ (n j : Nat) : vargs_l (n+1) j = node_l (node_l 1 j) (vargs_l n (j+1)) := by
  simp [vargs_l,Prog.compute_step,vargs_p,Prog.value]

private theorem vargs_arg (j : Nat) {n i : Nat} (h : i < n) :
    arg_l (vargs_l n j) i = node_l 1 (j+i) := by
  induction n generalizing j i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [vargs_succ]
    | succ i => simpa [vargs_succ,show j+1+i = j+(i+1) by omega] using ih (j+1) (Nat.lt_of_succ_lt_succ h)

private theorem var_lt {Δ : List sort_m} {u : sort_m} (v : Variable Δ u) : v.index < Δ.length := by
  induction v with
  | here => simp [Variable.index]
  | there _ ih => exact Nat.succ_lt_succ ih

private noncomputable def forall_code_l (p : Nat) := node_l 8 (trans_at 2 0 p)
private noncomputable def close_l (p n : Nat) := run_l id (fun z => forall_code_l (snd_l (snd_l z))) p n

private theorem close_rec {p n : Nat → Nat} (hp : Rec_d p) (hn : Rec_d n) : Rec_d (fun z => close_l (p z) (n z)) :=
  Rec_d.run_m .id_m (Rec_d_node_m (.const_m 8)
    (trans_rec (.const_m 2) (.const_m 0) (Rec_d.snd_m (.prim_m .right)))) hp hn

private theorem close_eq {Δ : List sort_m} (φ : OpenFormula signature_m Δ) :
    close_l (fm_code arith_m φ) Δ.length = fm_code arith_m (Metatheory.Formula.forall_close φ) := by
  have next (p n : Nat) : close_l p (n+1) = forall_code_l (close_l p n) := by
    simp only [close_l,run_l,snd_pair_l]
  have step (p n : Nat) : close_l p (n+1) = close_l (forall_code_l p) n := by
    induction n with
    | zero => rw [next]; rfl
    | succ n ih => rw [next p (n+1),next (forall_code_l p) n,ih]
  induction Δ with
  | nil => rfl
  | cons u Δ ih =>
    cases u
    have e : forall_code_l (fm_code arith_m φ) = fm_code arith_m (φ.forallFreeTop s) := by
      simp only [forall_code_l,trans_abs_m,Formula.forallFreeTop,fm_code]
    rw [List.length_cons,step,e,Metatheory.Formula.forall_close_cons]
    exact ih _

private noncomputable def ind_p : Prog := open Prog in
  let x := var 0
  let n := x.left
  let p := x.right
  let num := lit zero_code_l
  let nxt := (node (lit 1) (lit 0)).app succ_code_l (succ_code_rec .id_m)
  let vs j := n.app (fun k => vargs_l k j) (vargs_rec .id_m (.const_m j))
  let tr m a p := (a.pair p).app _ (trans_rec (.const_m m) (.prim_m .left) (.prim_m .right))
  let all p := node (lit 8) (tr 2 (lit 0) p)
  let bi t p q := node (lit t) (p.pair q)
  let p₀ := tr 4 (node num (vs 0)) p
  let p₁ := tr 4 (node nxt (vs 1)) p
  let q := bi 6 (bi 4 p₀ (all (bi 6 p p₁))) (all p)
  (q.pair n).app _ (close_rec (.prim_m .left) (.prim_m .right))

private theorem ind_eq {Δ : List sort_m} (p : OpenFormula signature_m (s::Δ)) :
    ind_p.compute 1 (pair_l Δ.length (fm_code arith_m p)) =
      fm_code arith_m (Metatheory.Formula.forall_close (PA.induction_m p)) := by
  let a := fm_code arith_m p
  let z := node_l zero_code_l (vargs_l Δ.length 0)
  let n := node_l (succ_code_l (node_l 1 0)) (vargs_l Δ.length 1)
  have e₀ : trans_at 4 z a = fm_code arith_m (p.instantiateFreeTop zero_m) := by
    refine trans_free_m arith_m p (VariableSubstitution.instantiateFreeTop zero_m) z ?_
    intro u i
    cases i with
    | here => exact arg_node_zero_m _ _
    | there v =>
      cases u
      change arg_l (node_l zero_code_l _) (v.index+1) = node_l 1 v.index
      simpa only [arg_node_succ_m,Nat.zero_add] using vargs_arg 0 (var_lt v)
  have e₁ : trans_at 4 n a = fm_code arith_m (p.substituteFree PA.next_m) := by
    refine trans_free_m arith_m p PA.next_m n ?_
    intro u i
    cases i with
    | here => exact arg_node_zero_m _ _
    | there v =>
      cases u
      change arg_l (node_l (succ_code_l (node_l 1 0)) _) (v.index+1) = node_l 1 (v.index+1)
      simpa only [arg_node_succ_m,Nat.add_comm 1 v.index] using vargs_arg 1 (var_lt v)
  rw [Prog.compute_step,← close_eq]
  simp only [ind_p,Prog.value_var,Prog.input_entry,Prog.value_left,Prog.value_right,fst_pair_l,snd_pair_l,
    Prog.value_lit,Prog.node_val,Prog.value_app,Prog.value_pair, ← show a = fm_code arith_m p from rfl,
    ← show z = node_l zero_code_l (vargs_l Δ.length 0) from rfl,
    ← show n = node_l (succ_code_l (node_l 1 0)) (vargs_l Δ.length 1) from rfl,e₀,e₁]
  simp [PA.induction_m,fm_code,Formula.forallFreeTop,← trans_abs_m,a]

/-- 完整 PA 公理流与数值译码逐项一致，包括带任意有限参数的归纳模式。 -/
theorem pa_ax_rec_m : Rec_d (fun i => opt_l (fun p : {p : Sentence signature_m // PA.theory_m p} =>
    fm_code arith_m p.val) (pa_ax_m i)) := by
  let f : Prog := open Prog in
    let i := var 0
    let z := i.data
    let q := switch z (List.ofFn (fun k : Fin 7 => lit (opt_l (fun a => fm_code arith_m (Q.sentence_m a)) (q_at k))))
    let n := z.right
    let k := z.left
    let p := (n.pair (state_p (lit 2) (lit 0) (k.add (lit 1)) (lit 0) n)).app _
      (decode_rec arith_symbol_m ((Rec_d.prim_m .left).add_m (.const_m 1)) (.prim_m .right))
    let out := (k.pair (p.sub (lit 1))).app _ (ind_p.compute_rec (.const_m 1) .id_m)
    i.guardP (switch i.tag [q,p.guardP out.someP])
  have ex (i : Nat) : f.compute 1 i = opt_l (fun p : {p : Sentence signature_m // PA.theory_m p} =>
      fm_code arith_m p.val) (pa_ax_m i) := by
    rw [Prog.compute_step]
    by_cases e : i=0
    · simp [f,pa_ax_m,e,opt_l]
    · match t : tag_l i with
      | 0 =>
        match j : data_l i with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [f,pa_ax_m,e,t,j,q_at,opt_l]
        | k+7 => simp [f,pa_ax_m,e,t,j,q_at,opt_l]
      | 1 =>
        have k := (decode_eq_m arith_symbol_m (snd_l (data_l i)+1)).2.2 [] (s::ctx (fst_l (data_l i))) (snd_l (data_l i))
        simp only [List.length_cons,List.length_replicate,List.length_nil] at k
        simp [f,pa_ax_m,e,t,k,fm_at]
        cases h : fm_read arith_m [] (s::ctx (fst_l (data_l i))) (snd_l (data_l i)+1) (snd_l (data_l i)) with
        | none => simp [opt_l]
        | some φ =>
          simp only [opt_l,Option.map_some,Nat.add_sub_cancel,Nat.succ_ne_zero,ite_false]
          have eq := ind_eq φ
          simp only [List.length_replicate] at eq
          rw [eq]
      | k+2 => simp [f,pa_ax_m,e,t,opt_l]
  simpa only [ex,id] using f.compute_rec (.const_m 1) .id_m

end YesMetaZFC.Logic.Arithmetic.Effective

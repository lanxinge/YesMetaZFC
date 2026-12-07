import YesMetaZFC.Logic.Arithmetic.Effective.Syntax
import YesMetaZFC.Logic.Arithmetic.Recursive.Call
import YesMetaZFC.Tactic.ObtainDep

/-! # 算术语法读码的数值计算证书 -/
namespace YesMetaZFC.Logic.Arithmetic.Effective
open FirstOrder NatPairing PrimitiveRecursive Recursive
set_option autoImplicit false
local_alias "s" => sort_m.num

noncomputable def opt_l {α : Type} (f : α → Nat) : Option α → Nat
  | none => 0
  | some a => f a+1

end YesMetaZFC.Logic.Arithmetic.Effective

namespace YesMetaZFC.Logic.Arithmetic.Recursive.Prog
open NatPairing PrimitiveRecursive Effective

noncomputable def node (t u : Prog) : Prog := (t.pair u).add (lit 1)
noncomputable def tag (t : Prog) : Prog := (t.sub (lit 1)).left
noncomputable def data (t : Prog) : Prog := (t.sub (lit 1)).right
noncomputable def someP (t : Prog) : Prog := t.add (lit 1)
noncomputable def guardP (t p : Prog) : Prog := .branch t p (lit 0)

noncomputable def opt1 (p : Prog) (f : Prog → Prog) : Prog := p.guardP (someP (f (p.sub (lit 1))))
noncomputable def opt2 (p q : Prog) (f : Prog → Prog → Prog) : Prog :=
  p.guardP (q.opt1 (fun t => f (p.sub (lit 1)) t))

@[simp] theorem node_val (q : Nat → Nat) (e : Nat) (a b : Prog) :
    (node a b).value q e = node_l (a.value q e) (b.value q e) := by simp [node,node_l]
@[simp] theorem tag_val (q : Nat → Nat) (e : Nat) (p : Prog) :
    p.tag.value q e = tag_l (p.value q e) := by simp [tag,tag_l]
@[simp] theorem data_val (q : Nat → Nat) (e : Nat) (p : Prog) :
    p.data.value q e = data_l (p.value q e) := by simp [data,data_l]
@[simp] theorem some_val (q : Nat → Nat) (e : Nat) (p : Prog) :
    p.someP.value q e = p.value q e+1 := by simp [someP]
@[simp] theorem guard_val (q : Nat → Nat) (e : Nat) (t p : Prog) :
    (t.guardP p).value q e = if t.value q e = 0 then 0 else p.value q e := by rfl

@[simp] theorem input_entry (x : Nat) : entry_l (pair_l x 0) 0 = x := fst_pair_l _ _

end YesMetaZFC.Logic.Arithmetic.Recursive.Prog

namespace YesMetaZFC.Logic.Arithmetic.Effective
open FirstOrder NatPairing PrimitiveRecursive Recursive
local_alias "s" => sort_m.num

private noncomputable def sym_val {F : Type} (C : Symbols F) (d : F → List sort_m) (i : Nat) : Nat :=
  opt_l (fun f => pair_l (C.code f) (d f).length) (C.read i)

/-- 函数符号表只需提供符号码和元数的递归读码。 -/
noncomputable def SymbolRec {F : Type} (C : Symbols F) (d : F → List sort_m) : Prop := Rec_d (sym_val C d)

theorem arith_symbol_m : SymbolRec arith_m signature_m.funcDomain := by
  let f (x : Nat) := if x=0 then pair_l 0 0+1 else if x=1 then pair_l 1 1+1 else
    if x=2 then pair_l 2 2+1 else if x=3 then pair_l 3 2+1 else 0
  have hf : Rec_d f :=
    Rec_d.if_eq_m .id_m (.const_m 0) (.const_m _) (Rec_d.if_eq_m .id_m (.const_m 1) (.const_m _)
      (Rec_d.if_eq_m .id_m (.const_m 2) (.const_m _) (Rec_d.if_eq_m .id_m (.const_m 3) (.const_m _) (.const_m 0))))
  have e : f = sym_val arith_m signature_m.funcDomain := by
    funext n
    match n with
    | 0 | 1 | 2 | 3 => rfl
    | _+4 => simp [f,sym_val,arith_m,opt_l]
  change Rec_d (sym_val arith_m signature_m.funcDomain)
  rwa [← e]

theorem const_symbol_m (k : Nat) : SymbolRec (const_m k) const_dom_m := by
  let f (x : Nat) := if x < 4 then sym_val arith_m signature_m.funcDomain x else
    if x-4 < k then pair_l x 0+1 else 0
  have hf : Rec_d f := Rec_d.if_lt_m .id_m (.const_m 4) arith_symbol_m
    (Rec_d.if_lt_m ((Rec_d.id_m).sub_m (.const_m 4)) (.const_m k)
      (((Rec_d.id_m).pair_m (.const_m 0)).add_m (.const_m 1)) (.const_m 0))
  have e : f = sym_val (const_m k) const_dom_m := by
    funext n
    match n with
    | 0 | 1 | 2 | 3 => rfl
    | i+4 =>
      have nlt : ¬ i+4 < 4 := by omega
      by_cases h : i < k <;> simp [f,sym_val,const_m,opt_l,const_dom_m,h,nlt]
  change Rec_d (sym_val (const_m k) const_dom_m)
  rwa [← e]

noncomputable def state_l (m b f a n : Nat) : Nat := pair_l m (pair_l b (pair_l f (pair_l a n)))

noncomputable def state_p (m b f a n : Prog) : Prog := m.pair (b.pair (f.pair (a.pair n)))

@[simp] theorem state_val (r : Nat → Nat) (e : Nat) (m b f a n : Prog) :
    (state_p m b f a n).value r e = state_l (m.value r e) (b.value r e) (f.value r e)
      (a.value r e) (n.value r e) := by simp [state_p,state_l]

open Prog in
private noncomputable def decode_p {F : Type} {C : Symbols F} {d : F → List sort_m} (h : SymbolRec C d) : Prog :=
  let x := var 0
  let m := x.left
  let b := x.right.left
  let f := x.right.right.left
  let a := x.right.right.right.left
  let n := x.right.right.right.right
  let p := n.data
  let ask m b a n := call (state_p (lit m) b f a n)
  let tm n := ask 0 b (lit 0) n
  let fm b n := ask 2 b (lit 0) n
  let sym := p.left.app (sym_val C d) h
  let word := sym.sub (lit 1)
  let term := .branch (n.eq (lit 0)) (lit 0) (switch n.tag [
    (p.lt b).guardP (node (lit 0) p).someP,
    (p.lt f).guardP (node (lit 1) p).someP,
    sym.guardP ((ask 1 b word.right p.right).opt1 (fun t => node (lit 2) (word.left.pair t)))])
  let args := .branch (a.eq (lit 0)) ((n.eq (lit 0)).guardP (lit 1))
    (.branch (n.eq (lit 0)) (lit 0) ((tm n.tag).opt2 (ask 1 b (a.sub (lit 1)) p) node))
  let unary t x := x.opt1 (node (lit t))
  let binary t x y := x.opt2 y (fun u v => node (lit t) (u.pair v))
  let form := .branch (n.eq (lit 0)) (lit 0) (switch n.tag [
    (node (lit 0) (lit 0)).someP,(node (lit 1) (lit 0)).someP,binary 2 (tm p.left) (tm p.right),
    unary 3 (fm b p),binary 4 (fm b p.left) (fm b p.right),binary 5 (fm b p.left) (fm b p.right),
    binary 6 (fm b p.left) (fm b p.right),binary 7 (fm b p.left) (fm b p.right),
    unary 8 (fm (b.add (lit 1)) p),unary 9 (fm (b.add (lit 1)) p)])
  switch m [term,args,form]

noncomputable def decode_l {F : Type} {C : Symbols F} {d : F → List sort_m} (h : SymbolRec C d) (k z : Nat) :=
  (decode_p h).compute k z

theorem decode_rec {F : Type} {C : Symbols F} {d : F → List sort_m} (h : SymbolRec C d)
    {k z : Nat → Nat} (hk : Rec_d k) (hz : Rec_d z) : Rec_d (fun i => decode_l h (k i) (z i)) :=
  (decode_p h).compute_rec hk hz

private theorem opt_map {A B : Type} (f : B → Nat) (g : A → B) (a : Option A) :
    opt_l f (a.map g) = opt_l (f ∘ g) a := by cases a <;> rfl

private theorem opt_var (Γ : List sort_m) (i : Nat) (f : Nat → Nat) :
    opt_l (fun v : Variable Γ s => f v.index) (var_read Γ i) = if i < Γ.length then f i+1 else 0 := by
  induction Γ generalizing i f with
  | nil => simp [var_read,opt_l]
  | cons a Γ ih =>
    cases a
    cases i with
    | zero => simp [var_read,opt_l,Variable.index]
    | succ i =>
      simp only [var_read,opt_map,List.length_cons,Nat.succ_lt_succ_iff,Function.comp_def,Variable.index]
      exact ih i (fun j => f (j+1))

/-- 三种读码器共享燃料归纳。数值结果保留类型化读码的失败情况。 -/
theorem decode_eq_m {F : Type} {C : Symbols F} {d : F → List sort_m} (h : SymbolRec C d) (k : Nat) :
    (∀ Γ Δ n, decode_l h k (state_l 0 Γ.length Δ.length 0 n) =
      opt_l (tm_code C) (tm_read (d := d) C Γ Δ k n)) ∧
    (∀ Γ Δ Θ n, decode_l h k (state_l 1 Γ.length Δ.length Θ.length n) =
      opt_l (args_code C) (args_read (d := d) C Γ Δ Θ k n)) ∧
    (∀ Γ Δ n, decode_l h k (state_l 2 Γ.length Δ.length 0 n) =
      opt_l (fm_code C) (fm_read (d := d) C Γ Δ k n)) := by
  induction k with
  | zero => exact ⟨fun _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ => rfl⟩
  | succ k ih =>
    obtain_dep ⟨ht,ha,hf⟩ := ih
    simp only [state_l] at ht ha hf
    have step (z : Nat) : decode_l h (k+1) z = (decode_p h).value (decode_l h k) (pair_l z 0) :=
      Prog.compute_step _ _ _
    refine ⟨?_,?_,?_⟩
    · intro Γ Δ n
      rw [step]
      by_cases hn : n = 0
      · simp [decode_p,state_l,Prog.value,hn,opt_l,tm_read]
      · match e : tag_l n with
        | 0 | 1 =>
          simp [decode_p,state_l,Prog.value,hn,e,tm_read,opt_map,opt_var,tm_code,Function.comp_def]
          split <;> rename_i h <;> simp [Nat.not_lt_of_ge, Nat.lt_of_not_ge,h]
        | 2 =>
          simp [decode_p,state_l,Prog.value,hn,e,tm_read,Prog.opt1,Prog.app]
          cases u : C.read (fst_l (data_l n)) with
          | none => simp [sym_val,u,opt_l]
          | some f =>
            simp [sym_val,u,opt_l,ha Γ Δ (d f)]
            cases args_read C Γ Δ (d f) k (snd_l (data_l n)) <;> simp [tm_code]
        | j+3 => simp [decode_p,state_l,Prog.value,hn,e,tm_read,opt_l]
    · intro Γ Δ Θ n
      rw [step]
      match Θ with
      | [] => by_cases hn : n=0 <;> simp [decode_p,state_l,Prog.value,hn,args_read,opt_l,args_code]
      | .num::l =>
        by_cases hn : n=0
        · simp [decode_p,state_l,Prog.value,hn,args_read,opt_l]
        · simp [decode_p,state_l,Prog.value,hn,args_read,Prog.opt1,Prog.opt2,ht,ha Γ Δ l]
          cases tm_read C Γ Δ k (tag_l n) <;> cases args_read C Γ Δ l k (data_l n) <;>
            simp [opt_l,args_code]
    · intro Γ Δ n
      by_cases hn : n=0
      · rw [step]; simp [decode_p,state_l,Prog.value,hn,fm_read,opt_l]
      · match tag : tag_l n with
        | 0 | 1 => rw [step]; simp [decode_p,state_l,Prog.value,hn,tag,fm_read,opt_l,fm_code]
        | 2 =>
          rw [step]
          simp [decode_p,state_l,Prog.value,hn,tag,fm_read,Prog.opt1,Prog.opt2,ht]
          cases tm_read C Γ Δ k (fst_l (data_l n)) <;> cases tm_read C Γ Δ k (snd_l (data_l n)) <;>
            simp [opt_l,fm_code]
        | 3 => rw [step]; simp [decode_p,state_l,Prog.value,hn,tag,fm_read,Prog.opt1,hf,opt_map]
               cases fm_read C Γ Δ k (data_l n) <;> simp [opt_l,fm_code]
        | 4 | 5 | 6 | 7 =>
          rw [step]
          simp [decode_p,state_l,Prog.value,hn,tag,fm_read,Prog.opt1,Prog.opt2,hf]
          cases fm_read C Γ Δ k (fst_l (data_l n)) <;> cases fm_read C Γ Δ k (snd_l (data_l n)) <;>
            simp [opt_l,fm_code]
        | 8 | 9 =>
          rw [step]
          have hq := hf (s::Γ) Δ (data_l n)
          simp only [List.length_cons] at hq
          simp [decode_p,state_l,Prog.value,hn,tag,fm_read,Prog.opt1,hq,opt_map]
          cases fm_read C (s::Γ) Δ k (data_l n) <;> simp [opt_l,fm_code]
        | j+10 => rw [step]; simp [decode_p,state_l,Prog.value,hn,tag,fm_read,opt_l]

end YesMetaZFC.Logic.Arithmetic.Effective

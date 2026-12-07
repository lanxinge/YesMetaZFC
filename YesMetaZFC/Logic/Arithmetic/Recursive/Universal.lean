import YesMetaZFC.Logic.Arithmetic.Recursive.Call

/-! # 原始递归程序的统一有限步求值

程序与输入都以数给出。零返回值表示燃料耗尽，正返回值是实际结果加一。
对七种程序的每个输入，所有正回答正确，且燃料充分时必然给出这个回答。
-/
namespace YesMetaZFC.Logic.Arithmetic.Recursive.Universal
open NatPairing PrimitiveRecursive
set_option autoImplicit false

noncomputable def index_l : code_m → Nat
  | .zero => pair_l 0 0
  | .succ => pair_l 1 0
  | .left => pair_l 2 0
  | .right => pair_l 3 0
  | .pair p q => pair_l 4 (pair_l (index_l p) (index_l q))
  | .comp p q => pair_l 5 (pair_l (index_l p) (index_l q))
  | .prec p q => pair_l 6 (pair_l (index_l p) (index_l q))

private noncomputable def bind_l (v : Nat) (g : Nat → Nat) := if v = 0 then 0 else g (v-1)
private noncomputable def bind_p (v : Prog) (g : Prog → Prog) := Prog.branch v (g (v.sub (.lit 1))) (.lit 0)
private noncomputable def call_p (e x : Prog) := Prog.call (e.pair x)

private noncomputable def machine_p : Prog :=
  let e := (Prog.var 0).left
  let x := (Prog.var 0).right
  let p := e.right.left
  let q := e.right.right
  let n := x.right
  let a := x.left
  let one := Prog.lit 1
  Prog.switch e.left [
    one, (x.add one).add one, x.left.add one, x.right.add one,
    bind_p (call_p p x) (fun u => bind_p (call_p q x) (fun v => (u.pair v).add one)),
    bind_p (call_p q x) (call_p p),
    Prog.branch n (bind_p (call_p e (a.pair (n.sub one))) (fun v =>
      call_p q (a.pair ((n.sub one).pair v)))) (call_p p a)]

noncomputable def sim_l (k e x : Nat) : Nat := machine_p.compute k (pair_l e x)

theorem sim_rec_m {k e x : Nat → Nat} (hk : Rec_d k) (he : Rec_d e) (hx : Rec_d x) :
    Rec_d (fun i => sim_l (k i) (e i) (x i)) := machine_p.compute_rec hk (he.pair_m hx)

private noncomputable def layer_l (r : Nat → Nat → Nat) : code_m → Nat → Nat
  | .zero, _ => 1
  | .succ, x => x+1+1
  | .left, x => fst_l x+1
  | .right, x => snd_l x+1
  | .pair p q, x => bind_l (r (index_l p) x) (fun a =>
      bind_l (r (index_l q) x) (fun b => pair_l a b+1))
  | .comp p q, x => bind_l (r (index_l q) x) (r (index_l p))
  | .prec p q, x =>
    let a := fst_l x
    let n := snd_l x
    if n = 0 then r (index_l p) a else
      bind_l (r (index_l (.prec p q)) (pair_l a (n-1))) (fun v =>
        r (index_l q) (pair_l a (pair_l (n-1) v)))

private theorem instruction_m (r : Nat → Nat) (c : code_m) (x : Nat) :
    machine_p.value r (pair_l (pair_l (index_l c) x) 0) =
      layer_l (fun e a => r (pair_l e a)) c x := by
  have h (z : Nat) : entry_l (pair_l z 0) 0 = z := fst_pair_l _ _
  cases c <;> simp [machine_p, call_p, bind_p, bind_l, index_l, layer_l, Prog.value, h] <;> rfl

private theorem layer_m (k : Nat) (c : code_m) (x : Nat) :
    sim_l (k+1) (index_l c) x = layer_l (sim_l k) c x :=
  (Prog.compute_step _ _ _).trans (instruction_m (machine_p.compute k) c x)

/-- 不同合法燃料的正回答相同，所有充分大的燃料均返回结果。 -/
private noncomputable def Stable_d (f : Nat → Nat) (a : Nat) : Prop :=
  (∀ k, f k = 0 ∨ f k = a+1) ∧ ∃ b, ∀ k, b ≤ k → f k = a+1

private theorem pure_m (a : Nat) : Stable_d (fun _ => a+1) a :=
  ⟨fun _ => .inr rfl, 0, fun _ _ => rfl⟩

private theorem bind_m {f : Nat → Nat} {g : Nat → Nat → Nat} {a b : Nat}
    (h : Stable_d f a) (j : Stable_d (fun k => g k a) b) :
    Stable_d (fun k => bind_l (f k) (g k)) b := by
  constructor
  · intro k
    rcases h.1 k with e | e
    · exact .inl (by simp [bind_l, e])
    · simpa [bind_l, e] using j.1 k
  · obtain_dep ⟨m, hm⟩ := h.2
    obtain_dep ⟨n, hn⟩ := j.2
    exact ⟨max m n, fun k hk => by simp [bind_l, hm k (Nat.le_trans (Nat.le_max_left _ _) hk),
      hn k (Nat.le_trans (Nat.le_max_right _ _) hk)]⟩

private theorem delay_m (c : code_m) (x a : Nat)
    (h : Stable_d (fun k => layer_l (sim_l k) c x) a) :
    Stable_d (fun k => sim_l k (index_l c) x) a := by
  constructor
  · rintro (_ | k)
    · exact Or.inl rfl
    · change sim_l (k+1) (index_l c) x = 0 ∨ sim_l (k+1) (index_l c) x = a+1
      rw [layer_m]
      exact h.1 k
  · obtain_dep ⟨b, hb⟩ := h.2
    refine ⟨b+1, fun k hk => ?_⟩
    cases k with
    | zero => omega
    | succ k => exact (layer_m k c x).trans (hb k (Nat.le_of_succ_le_succ hk))

private theorem stable_m (c : code_m) (x : Nat) :
    Stable_d (fun k => sim_l k (index_l c) x) (eval_l c x) := by
  induction c generalizing x with
  | zero | succ | left | right => exact delay_m _ _ _ (pure_m _)
  | pair p q hp hq =>
    apply delay_m
    unfold layer_l
    apply bind_m (hp x)
    apply bind_m (hq x)
    exact pure_m _
  | comp p q hp hq =>
    apply delay_m
    exact bind_m (hq x) (hp _)
  | prec p q hp hq =>
    let a := fst_l x
    have step (n : Nat) : Stable_d (fun k => sim_l k (index_l (.prec p q)) (pair_l a n))
        (run_l (eval_l p) (eval_l q) a n) := by
      induction n with
      | zero =>
        apply delay_m
        simpa [layer_l, run_l] using hp a
      | succ n ih =>
        apply delay_m
        simp only [layer_l, fst_pair_l, snd_pair_l, Nat.succ_ne_zero, ite_false, Nat.add_one_sub_one, run_l]
        exact bind_m ih (hq _)
    simpa only [a, pair_unpair_l, eval_l] using step (snd_l x)

theorem sound_m (k : Nat) (c : code_m) (x : Nat) (h : sim_l k (index_l c) x ≠ 0) :
    sim_l k (index_l c) x = eval_l c x+1 := ((stable_m c x).1 k).resolve_left h

theorem complete_m (c : code_m) (x : Nat) :
    ∃ b, ∀ k, b ≤ k → sim_l k (index_l c) x = eval_l c x+1 := (stable_m c x).2

end YesMetaZFC.Logic.Arithmetic.Recursive.Universal

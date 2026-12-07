import YesMetaZFC.Logic.Arithmetic.Recursive.Table
import YesMetaZFC.Tactic.ObtainDep

/-! # 带可变参数递归调用的计算证书 -/
namespace YesMetaZFC.Logic.Arithmetic.Recursive
open NatPairing PrimitiveRecursive
set_option autoImplicit false

/-- 一步计算可以顺序调用子计算。每次调用的燃料统一减少一层。 -/
inductive Prog where
  | base (f : Nat → Nat) (hf : Rec_d f)
  | call (p : Prog)
  | bind (p q : Prog)
  | bin (f : Nat → Nat) (hf : Rec_d f) (p q : Prog)
  | branch (p yes no : Prog)

namespace Prog

/-- 零表示表中缺少返回值，正数用后继编码实际返回值。 -/
noncomputable def eval (r : Nat → Nat) (e : Nat) : Prog → Nat
  | .base f _ => f e + 1
  | .call p => let v := eval r e p; if v = 0 then 0 else r (v-1)
  | .bind p q => let v := eval r e p; if v = 0 then 0 else eval r (pair_l (v-1) e) q
  | .bin f _ p q =>
    let a := eval r e p
    let b := eval r e q
    if a = 0 then 0 else if b = 0 then 0 else f (pair_l (a-1) (b-1)) + 1
  | .branch p yes no =>
    let v := eval r e p
    if v = 0 then 0 else if v = 1 then eval r e no else eval r e yes

theorem eval_rec (p : Prog) {g a e : Nat → Nat} (hg : Rec_d g) (ha : Rec_d a) (he : Rec_d e) :
    Rec_d (fun x => p.eval (fun j => g (pair_l (a x) j)) (e x)) := by
  induction p generalizing e with
  | base f hf => exact (hf.comp_m he).add_m (.const_m 1)
  | call p ih =>
    have v := ih he
    have c := hg.comp_m (ha.pair_m (v.sub_m (.const_m 1)))
    exact Rec_d.if_eq_m v (.const_m 0) (.const_m 0) c
  | bind p q hp hq =>
    have v := hp he
    exact Rec_d.if_eq_m v (.const_m 0) (.const_m 0) (hq ((v.sub_m (.const_m 1)).pair_m he))
  | bin f hf p q hp hq =>
    have u := hp he
    have v := hq he
    have c := (hf.comp_m ((u.sub_m (.const_m 1)).pair_m (v.sub_m (.const_m 1)))).add_m (.const_m 1)
    exact Rec_d.if_eq_m u (.const_m 0) (.const_m 0) (Rec_d.if_eq_m v (.const_m 0) (.const_m 0) c)
  | branch p q r hp hq hr =>
    have v := hp he
    exact Rec_d.if_eq_m v (.const_m 0) (.const_m 0) (Rec_d.if_eq_m v (.const_m 1) (hr he) (hq he))

private theorem eval_pos (p : Prog) (r : Nat → Nat) (hr : ∀ x, r x ≠ 0) (e : Nat) : p.eval r e ≠ 0 := by
  induction p generalizing e with
  | base => simp [eval]
  | call p ih => simp [eval,ih,hr]
  | bind p q hp hq => simp [eval,hp,hq]
  | bin f hf p q hp hq => simp [eval,hp,hq]
  | branch p q r hp hq hr => simp [eval,hp]; split <;> simp_all

private theorem append_agree {l m : List Nat} {P : Nat → Prop} (hl : ∀ j ∈ l, P j) (hm : ∀ j ∈ m, P j) :
    ∀ j ∈ l ++ m, P j := fun j h => (List.mem_append.mp h).elim (hl j) (hm j)

/-- 成功的计算只有有限个实际调用，每次调用都有可用的返回值。 -/
theorem eval_support (p : Prog) (r : Nat → Nat) (e : Nat) (h : p.eval r e ≠ 0) :
    ∃ l : List Nat, (∀ j ∈ l, r j ≠ 0) ∧
      ∀ s : Nat → Nat, (∀ j ∈ l, s j = r j) → p.eval s e = p.eval r e := by
  induction p generalizing e with
  | base => exact ⟨([] : List Nat),by simp,fun _ _ => rfl⟩
  | call p ih =>
    have hz : p.eval r e ≠ 0 := fun z => h (by simp [eval,z])
    have hv : r (p.eval r e-1) ≠ 0 := by simpa [eval,hz] using h
    obtain_dep ⟨l,hl,hs⟩ := ih e hz
    refine ⟨(p.eval r e-1)::l,fun j hj => ?_,fun s he => ?_⟩
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact hv
      · exact hl j hj
    · have ep := hs s (fun j hj => he j (List.mem_cons_of_mem _ hj))
      simp [eval,ep,hz,he _ List.mem_cons_self]
  | bind p q hp hq =>
    have hz : p.eval r e ≠ 0 := fun z => h (by simp [eval,z])
    obtain_dep ⟨l,hl,al⟩ := hp e hz
    obtain_dep ⟨m,hm,am⟩ := hq (pair_l (p.eval r e-1) e) (by simpa [eval,hz] using h)
    refine ⟨l++m,append_agree hl hm,fun s he => ?_⟩
    have p_eq := al s (fun j hj => he j (List.mem_append_left _ hj))
    simp [eval,p_eq,hz,am s (fun j hj => he j (List.mem_append_right _ hj))]
  | bin f hf p q hp hq =>
    have hz : p.eval r e ≠ 0 := fun z => h (by simp [eval,z])
    have hw : q.eval r e ≠ 0 := fun z => h (by simp [eval,z,hz])
    obtain_dep ⟨l,hl,al⟩ := hp e hz
    obtain_dep ⟨m,hm,am⟩ := hq e hw
    refine ⟨l++m,append_agree hl hm,fun s he => ?_⟩
    simp [eval,hz,hw,al s (fun j hj => he j (List.mem_append_left _ hj)),
      am s (fun j hj => he j (List.mem_append_right _ hj))]
  | branch p q t hp hq ht =>
    have hz : p.eval r e ≠ 0 := fun z => h (by simp [eval,z])
    obtain_dep ⟨l,hl,al⟩ := hp e hz
    by_cases v : p.eval r e = 1
    · obtain_dep ⟨m,hm,am⟩ := ht e (by simpa [eval,hz,v] using h)
      refine ⟨l++m,append_agree hl hm,fun s he => ?_⟩
      simp [eval,al s (fun j hj => he j (List.mem_append_left _ hj)),v,
        am s (fun j hj => he j (List.mem_append_right _ hj))]
    · obtain_dep ⟨m,hm,am⟩ := hq e (by simpa [eval,hz,v] using h)
      refine ⟨l++m,append_agree hl hm,fun s he => ?_⟩
      simp [eval,al s (fun j hj => he j (List.mem_append_left _ hj)),hz,v,
        am s (fun j hj => he j (List.mem_append_right _ hj))]

noncomputable def run_l (p : Prog) : Nat → Nat → Nat
  | 0, _ => 1
  | k+1, x => p.eval (run_l p k) (pair_l x 0)

private theorem run_pos (p : Prog) (k x : Nat) : p.run_l k x ≠ 0 := by
  induction k generalizing x with
  | zero => exact Nat.one_ne_zero
  | succ k h => exact eval_pos p _ h _

private noncomputable def lookup (b t j : Nat) := if j < b then entry_l t j else 0
private noncomputable def step (p : Prog) (z : Nat) :=
  p.eval (lookup (fst_l z) (fst_l (snd_l z))) (pair_l (snd_l (snd_l z)) 0)

private noncomputable def table (p : Prog) (b k : Nat) := rounds_l (step p) 1 b b k

private theorem table_rec (p : Prog) {b k : Nat → Nat} (hb : Rec_d b) (hk : Rec_d k) :
    Rec_d (fun x => table p (b x) (k x)) := by
  have l : Rec_d fst_l := .prim_m .left
  have r : Rec_d snd_l := .prim_m .right
  have hl : Rec_d (fun z => lookup (fst_l (fst_l z)) (snd_l (fst_l z)) (snd_l z)) := by
    exact Rec_d.if_lt_m r l.fst_m (l.snd_m.entry_m r) (.const_m 0)
  have a : Rec_d (fun z => pair_l (fst_l z) (fst_l (snd_l z))) := l.pair_m r.fst_m
  have e : Rec_d (fun z => pair_l (snd_l (snd_l z)) 0) := r.snd_m.pair_m (.const_m 0)
  have hs : Rec_d (step p) := by
    change Rec_d (fun z => p.eval (lookup (fst_l z) (fst_l (snd_l z))) (pair_l (snd_l (snd_l z)) 0))
    simpa only [fst_pair_l,snd_pair_l] using p.eval_rec hl a e
  exact Rec_d.rounds_m 1 hs hb hb hk

private theorem table_next (p : Prog) (b k x : Nat) (h : x < b) :
    lookup b (table p b (k+1)) x = p.eval (lookup b (table p b k)) (pair_l x 0) := by
  rw [lookup,ite_eq_left h]
  simp [table,rounds_entry_m _ _ _ _ _ _ h,step]

private theorem table_sound (p : Prog) (b k x : Nat) (h : lookup b (table p b k) x ≠ 0) :
    lookup b (table p b k) x = run_l p k x := by
  have mem {t x : Nat} (h : lookup b t x ≠ 0) : x < b := Classical.byContradiction (fun e => h (by simp [lookup,e]))
  induction k generalizing x with
  | zero =>
    have hx := mem h
    simp [lookup,hx,table,rounds_l,entry_pack_l _ hx,run_l]
  | succ k ih =>
    have hx := mem h
    rw [table_next p b k x hx] at h ⊢
    obtain_dep ⟨l,hl,he⟩ := eval_support p _ _ h
    exact (he (run_l p k) (fun j hj => (ih j (hl j hj)).symm)).symm

private theorem table_complete (p : Prog) (k x : Nat) :
    ∃ b, ∀ c ≥ b, lookup c (table p c k) x = run_l p k x := by
  induction k generalizing x with
  | zero =>
    refine ⟨x+1,fun c h => ?_⟩
    have hx : x < c := by omega
    simp [lookup,hx,table,rounds_l,entry_pack_l _ hx,run_l]
  | succ k ih =>
    obtain_dep ⟨l,_,he⟩ := eval_support p (run_l p k) (pair_l x 0) (run_pos p (k+1) x)
    have many (l : List Nat) : ∃ b, ∀ c ≥ b, ∀ j ∈ l, lookup c (table p c k) j = run_l p k j := by
      induction l with
      | nil => exact ⟨0,by simp⟩
      | cons j l it =>
        obtain_dep ⟨a,ha⟩ := ih j
        obtain_dep ⟨b,hb⟩ := it
        refine ⟨max a b,fun c h => ?_⟩
        exact List.forall_mem_cons.mpr ⟨ha c (Nat.le_trans (Nat.le_max_left _ _) h),
          hb c (Nat.le_trans (Nat.le_max_right _ _) h)⟩
    obtain_dep ⟨b,hb⟩ := many l
    refine ⟨max b (x+1),fun c h => ?_⟩
    have hx : x < c := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_right _ _) h)
    rw [table_next p c k x hx]
    exact he (lookup c (table p c k)) (hb c (Nat.le_trans (Nat.le_max_left _ _) h))

/-- 有限表的接受证书编译带燃料的递归，即使子调用会改变参数。 -/
theorem rec_m (p : Prog) : Rec_d (fun z => p.run_l (fst_l z) (snd_l z)) := by
  let k (z : Nat) := fst_l (fst_l (fst_l z))
  let x (z : Nat) := snd_l (fst_l (fst_l z))
  let t (z : Nat) := lookup (snd_l z) (table p (snd_l z) (k z)) (x z)
  have l : Rec_d fst_l := .prim_m .left
  have hk : Rec_d k := l.fst_m.fst_m
  have hx : Rec_d x := l.fst_m.snd_m
  have hb : Rec_d snd_l := .prim_m .right
  have ht₀ := table_rec p hb hk
  have ht : Rec_d t := Rec_d.if_lt_m hx hb (ht₀.entry_m hx) (.const_m 0)
  have check : Ce_d (fun z => t z ≠ 0 ∧ t z = snd_l (fst_l z)) := by
    have a := ht.graph_m primitive_l.id_m (primitive_l.snd_m .left)
    let s (z : Nat) := if t z = 0 then 0 else 1
    have hs : Rec_d s := ht.if_eq_m (.const_m 0) (.const_m 0) (.const_m 1)
    have h := hs.graph_m primitive_l.id_m (primitive_l.const_m 1)
    exact (h.and_m a).congr_m (by intro z; by_cases hz : t z = 0 <;> simp [s,hz])
  refine check.ex_m.congr_m (fun z => ?_)
  simp only [t,k,x,fst_pair_l,snd_pair_l]
  constructor
  · rintro ⟨b,hn,hv⟩
    exact (table_sound p b _ _ hn).symm.trans hv
  · intro e
    obtain_dep ⟨b,hb⟩ := table_complete p (fst_l (fst_l z)) (snd_l (fst_l z))
    rw [← e]
    exact ⟨b,(hb b (Nat.le_refl _)).symm ▸ run_pos p _ _,hb b (Nat.le_refl _)⟩

/-- 在子调用均已返回时，逐项读出自然数结果。 -/
noncomputable def value (r : Nat → Nat) (e : Nat) : Prog → Nat
  | .base f _ => f e
  | .call p => r (value r e p)
  | .bind p q => value r (pair_l (value r e p) e) q
  | .bin f _ p q => f (pair_l (value r e p) (value r e q))
  | .branch p yes no => if value r e p = 0 then value r e no else value r e yes

private theorem total_eval (p : Prog) (r : Nat → Nat) (e : Nat) :
    p.eval (fun x => r x+1) e = p.value r e+1 := by
  induction p generalizing e <;> simp_all [eval,value]
  split <;> rfl

noncomputable def compute (p : Prog) (k x : Nat) : Nat := p.run_l k x-1

@[simp] theorem compute_zero (p : Prog) (x : Nat) : p.compute 0 x = 0 := rfl

theorem compute_step (p : Prog) (k x : Nat) :
    p.compute (k+1) x = p.value (p.compute k) (pair_l x 0) := by
  have e (j : Nat) : p.run_l k j = p.compute k j + 1 := by
    have := run_pos p k j
    unfold compute; omega
  change p.eval (p.run_l k) (pair_l x 0)-1 = p.value (p.compute k) (pair_l x 0)
  rw [show p.run_l k = (fun j => p.compute k j+1) from funext e,total_eval]
  simp

theorem compute_rec (p : Prog) {k x : Nat → Nat} (hk : Rec_d k) (hx : Rec_d x) :
    Rec_d (fun j => p.compute (k j) (x j)) := by
  simpa only [compute,fst_pair_l,snd_pair_l] using (p.rec_m.comp_m (hk.pair_m hx)).sub_m (.const_m 1)

noncomputable def lit (n : Nat) : Prog := .base (fun _ => n) (.const_m n)
noncomputable def var (i : Nat) : Prog := .base (fun e => entry_l e i) (Rec_d.id_m.entry_m (.const_m i))
noncomputable def app (p : Prog) (f : Nat → Nat) (h : Rec_d f) : Prog := .bin (fun x => f (fst_l x)) (h.comp_m (.prim_m .left)) p (lit 0)
noncomputable def pair (p q : Prog) : Prog := .bin (fun x => pair_l (fst_l x) (snd_l x)) (by simp only [pair_unpair_l]; exact Rec_d.id_m) p q
noncomputable def left (p : Prog) : Prog := p.app fst_l (.prim_m .left)
noncomputable def right (p : Prog) : Prog := p.app snd_l (.prim_m .right)
noncomputable def add (p q : Prog) : Prog := .bin (fun x => fst_l x + snd_l x) (.prim_m (primitive_l.add_m .left .right)) p q
noncomputable def sub (p q : Prog) : Prog := .bin (fun x => fst_l x - snd_l x) (.prim_m (primitive_l.sub_m .left .right)) p q
noncomputable def eq (p q : Prog) : Prog := .bin (fun x => if fst_l x = snd_l x then 1 else 0) (.prim_m (primitive_l.eq_test_m .left .right)) p q
noncomputable def lt (p q : Prog) : Prog := .bin (fun x => if fst_l x < snd_l x then 1 else 0) (.prim_m (primitive_l.lt_test_m .left .right)) p q
noncomputable def field (p q : Prog) : Prog := .bin (fun x => entry_l (fst_l x) (snd_l x)) (.prim_m (primitive_l.entry_m .left .right)) p q

@[simp] theorem value_lit (r : Nat → Nat) (e n : Nat) : (lit n).value r e = n := rfl
@[simp] theorem value_var (r : Nat → Nat) (e i : Nat) : (var i).value r e = entry_l e i := rfl
@[simp] theorem value_app (r : Nat → Nat) (e : Nat) (p : Prog) (f : Nat → Nat) (h : Rec_d f) :
    (p.app f h).value r e = f (p.value r e) := by simp [app,value]
@[simp] theorem value_pair (r : Nat → Nat) (e : Nat) (p q : Prog) :
    (p.pair q).value r e = pair_l (p.value r e) (q.value r e) := by simp [pair,value]
@[simp] theorem value_left (r : Nat → Nat) (e : Nat) (p : Prog) :
    p.left.value r e = fst_l (p.value r e) := by simp [left]
@[simp] theorem value_right (r : Nat → Nat) (e : Nat) (p : Prog) :
    p.right.value r e = snd_l (p.value r e) := by simp [right]
@[simp] theorem value_add (r : Nat → Nat) (e : Nat) (p q : Prog) :
    (p.add q).value r e = p.value r e + q.value r e := by simp [add,value]
@[simp] theorem value_sub (r : Nat → Nat) (e : Nat) (p q : Prog) :
    (p.sub q).value r e = p.value r e - q.value r e := by simp [sub,value]
@[simp] theorem value_eq (r : Nat → Nat) (e : Nat) (p q : Prog) :
    (p.eq q).value r e = if p.value r e = q.value r e then 1 else 0 := by simp [eq,value]
@[simp] theorem value_lt (r : Nat → Nat) (e : Nat) (p q : Prog) :
    (p.lt q).value r e = if p.value r e < q.value r e then 1 else 0 := by simp [lt,value]
@[simp] theorem value_field (r : Nat → Nat) (e : Nat) (p q : Prog) :
    (p.field q).value r e = entry_l (p.value r e) (q.value r e) := by simp [field,value]

noncomputable def switch (p : Prog) (l : List Prog) : Prog :=
  match l with
  | [] => lit 0
  | q::l => .branch (p.eq (lit 0)) q (switch (p.sub (lit 1)) l)

@[simp] theorem value_switch (r : Nat → Nat) (e : Nat) (p : Prog) (l : List Prog) :
    (switch p l).value r e = ((l[p.value r e]?).getD (lit 0)).value r e := by
  induction l generalizing p with
  | nil => rfl
  | cons q l ih =>
    cases h : p.value r e <;> simp [switch,value,ih,h]

end Prog
end YesMetaZFC.Logic.Arithmetic.Recursive

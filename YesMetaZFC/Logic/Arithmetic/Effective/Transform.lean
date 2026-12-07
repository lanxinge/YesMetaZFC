import YesMetaZFC.Logic.Arithmetic.Effective.NumericSyntax
import YesMetaZFC.Logic.Arithmetic.Effective.Proof
import YesMetaZFC.Tactic.ObtainDep

/-! # 自由变元与束缚变元的数值变换 -/
namespace YesMetaZFC.Logic.Arithmetic.Effective
open FirstOrder NatPairing PrimitiveRecursive Recursive
set_option autoImplicit false
local_alias "s" => sort_m.num

private noncomputable def drop_args (t : Nat) : Nat → Nat
  | 0 => t
  | j+1 => data_l (drop_args t j)

noncomputable def arg_l (t j : Nat) : Nat := tag_l (drop_args t j)

private theorem data_rec : Rec_d data_l :=
  (Rec_d.id_m.sub_m (.const_m 1)).snd_m

private theorem tag_rec : Rec_d tag_l :=
  (Rec_d.id_m.sub_m (.const_m 1)).fst_m

private theorem arg_rec : Rec_d (fun z => arg_l (fst_l z) (snd_l z)) := by
  let step (z : Nat) := data_l (snd_l (snd_l z))
  have hs : Rec_d step := data_rec.comp_m ((Rec_d.prim_m .right).snd_m)
  have e (t j : Nat) : PrimitiveRecursive.run_l id step t j = drop_args t j := by
    induction j with
    | zero => rfl
    | succ j ih => simp [PrimitiveRecursive.run_l,drop_args,step,ih]
  exact tag_rec.comp_m (by simpa only [e] using Rec_d.fold_m Rec_d.id_m hs)

@[simp] theorem arg_node_zero_m (t u : Nat) : arg_l (node_l t u) 0 = t := tag_node _ _

@[simp] theorem arg_node_succ_m (t u j : Nat) : arg_l (node_l t u) (j+1) = arg_l u j := by
  have e (j : Nat) : drop_args (node_l t u) (j+1) = drop_args u j := by
    induction j with
    | zero => exact data_node _ _
    | succ j ih => exact congrArg data_l ih
  simp [arg_l,e]

-- 模式 0 保留变元，1 弱化自由上下文，2 抽象，3 实例化，4 同时代入。
noncomputable def bound_l (m b a i : Nat) := if m=3 ∧ i=b then a else node_l 0 i

noncomputable def free_l (m b a i : Nat) :=
  if m=1 then node_l 1 (i+1) else if m=2 then
    if i=0 then node_l 0 b else node_l 1 (i-1)
  else if m=4 then arg_l a i else node_l 1 i

open Prog in
private noncomputable def trans_p : Prog :=
  let x := var 0
  let q := x.left
  let m := x.right.left
  let b := x.right.right.left
  let a := x.right.right.right.left
  let n := x.right.right.right.right
  let p := n.data
  let ask q b n := call (state_p (lit q) m b a n)
  let u q t := node (lit q) (ask 2 b t)
  let v q := node (lit q) ((ask 2 b p.left).pair (ask 2 b p.right))
  let bt := .branch (m.eq (lit 3)) (.branch (p.eq b) a n) n
  let ft := .branch (m.eq (lit 1)) (node (lit 1) (p.add (lit 1)))
    (.branch (m.eq (lit 2)) (.branch (p.eq (lit 0)) (node (lit 0) b) (node (lit 1) (p.sub (lit 1))))
      (.branch (m.eq (lit 4)) ((a.pair p).app _ arg_rec) n))
  switch q [switch n.tag [bt,ft,node (lit 2) (p.left.pair (ask 1 b p.right))] ,
    .branch n (node (ask 0 b n.tag) (ask 1 b p)) (lit 0),
    switch n.tag [n,n,node (lit 2) ((ask 0 b p.left).pair (ask 0 b p.right)),u 3 p,
      v 4,v 5,v 6,v 7,node (lit 8) (ask 2 (b.add (lit 1)) p),node (lit 9) (ask 2 (b.add (lit 1)) p)]]

noncomputable def trans_l (k q m b a n : Nat) : Nat := trans_p.compute k (state_l q m b a n)

noncomputable def trans_at (m a n : Nat) : Nat := trans_l (n+1) 2 m 0 a n

theorem trans_rec {m a n : Nat → Nat} (hm : Rec_d m) (ha : Rec_d a) (hn : Rec_d n) :
    Rec_d (fun z => trans_at (m z) (a z) (n z)) := trans_p.compute_rec (hn.add_m (.const_m 1))
      ((Rec_d.const_m 2).pair_m (hm.pair_m ((Rec_d.const_m 0).pair_m (ha.pair_m hn))))

variable {F : Type} {d : F → List sort_m} (C : Symbols F)
local_alias "σ" => sig_m d

noncomputable abbrev VS (b c f : List sort_m) := VariableSubstitution σ b c f

noncomputable def lift_b {b c f : List sort_m} (ρ : VS (d := d) b c f) :
    (l : List sort_m) → {u : sort_m} → Variable (l++b) u → Term σ (l++c) f u
  | [] , _, i => ρ i
  | a::l, _, i => match i with
    | .here => .bvar .here
    | .there j => @Term.weakenBound σ (l++c) f _ a (lift_b ρ l j)

noncomputable def lift_f {b c f : List sort_m} (ρ : VS (d := d) b c f) :
    (l : List sort_m) → {u : sort_m} → Variable b u → Term σ (l++c) f u
  | [] , _, i => ρ i
  | a::l, u, i => @Term.weakenBound σ (l++c) f u a (lift_f ρ l i)

@[simp] private theorem lift_b_nil {b c f : List sort_m} (ρ : VS (d := d) b c f)
    {u : sort_m} (i : Variable b u) : lift_b ρ [] i = ρ i := rfl

@[simp] private theorem lift_b_cons {b c f : List sort_m} (ρ : VS (d := d) b c f)
    (a : sort_m) (l : List sort_m) {u : sort_m} (i : Variable (a::(l++b)) u) :
    lift_b ρ (a::l) i = @VariableSubstitution.liftBound σ (l++b) (l++c) f a (fun j => lift_b ρ l j) u i := by
  cases i <;> rfl

noncomputable def Matches {b f c g : List sort_m} (m a : Nat) (ρ : VS (d := d) b c g) (τ : VS (d := d) f c g) : Prop :=
  (∀ l {u : sort_m} (i : Variable (l++b) u), tm_code C (lift_b ρ l i) = bound_l m l.length a i.index) ∧
  (∀ l {u : sort_m} (i : Variable f u), tm_code C (lift_f τ l i) = free_l m l.length a i.index)

private theorem trans_step (k q m b a n : Nat) :
    trans_l (k+1) q m b a n = trans_p.value (trans_p.compute k) (pair_l (state_l q m b a n) 0) :=
  Prog.compute_step _ _ _

private theorem trans_agree {b f c g : List sort_m} {m a : Nat}
    {ρ : VS (d := d) b c g} {τ : VS (d := d) f c g} (h : Matches C m a ρ τ) (k : Nat) :
    (∀ l {u : sort_m} (t : Term σ (l++b) f u), tm_code C t < k →
      trans_l k 0 m l.length a (tm_code C t) = tm_code C (t.substituteMapped (lift_b ρ l) (lift_f τ l))) ∧
    (∀ l {A : List sort_m} (ts : Arguments σ (l++b) f A), args_code C ts < k →
      trans_l k 1 m l.length a (args_code C ts) = args_code C (ts.substituteMapped (lift_b ρ l) (lift_f τ l))) ∧
    (∀ l (p : Formula σ (l++b) f), fm_code C p < k →
      trans_l k 2 m l.length a (fm_code C p) = fm_code C (p.substituteMapped (lift_b ρ l) (lift_f τ l))) := by
  induction k with
  | zero =>
    refine ⟨?_,?_,?_⟩
    · intro l u t e; exact (Nat.not_lt_zero _ e).elim
    · intro l A t e; exact (Nat.not_lt_zero _ e).elim
    · intro l p e; exact (Nat.not_lt_zero _ e).elim
  | succ k ih =>
    obtain_dep ⟨ht,ha,hp⟩ := ih
    have l₁ (q x y : Nat) (h : node_l q (pair_l x y) < k+1) :=
      Nat.lt_of_lt_of_le (field_lt q x y).1 (Nat.le_of_lt_succ h)
    have l₂ (q x y : Nat) (h : node_l q (pair_l x y) < k+1) :=
      Nat.lt_of_lt_of_le (field_lt q x y).2 (Nat.le_of_lt_succ h)
    have lr (q x : Nat) (h : node_l q x < k+1) := Nat.lt_of_lt_of_le (right_lt q x) (Nat.le_of_lt_succ h)
    refine ⟨?_,?_,?_⟩
    · intro l u t
      match t with
      | .bvar i =>
        intro _
        rw [trans_step]
        simp [trans_p,state_l,Prog.value,tm_code,Term.substituteMapped,h.1 l i,bound_l]
        by_cases e : m=3 <;> simp [e]
      | .fvar i =>
        intro _
        rw [trans_step]
        simp [trans_p,state_l,Prog.value,tm_code,Term.substituteMapped,h.2 l i,free_l,Prog.app]
      | .app j ts =>
        intro e
        rw [trans_step]
        have a := ha l ts (l₂ _ _ _ e)
        simp only [trans_l,state_l,trans_p] at a
        simp [trans_p,state_l,Prog.value,tm_code,Term.substituteMapped,a]
    · intro l A ts
      match ts with
      | .nil => intro _; rw [trans_step]; simp [trans_p,state_l,Prog.value,args_code,Arguments.substituteMapped]
      | .cons t ts =>
        intro e
        have a₁ := ht l t (Nat.lt_of_lt_of_le (left_lt (tm_code C t) (args_code C ts)) (Nat.le_of_lt_succ e))
        have a₂ := ha l ts (lr _ _ e)
        simp only [trans_l,state_l,trans_p] at a₁ a₂
        rw [trans_step]
        simp [trans_p,state_l,Prog.value,args_code,Arguments.substituteMapped,a₁,a₂]
    · intro l p
      match p with
      | .falsum | .truth => intro _; rw [trans_step]; simp [trans_p,state_l,fm_code,Formula.substituteMapped]
      | .rel r _ => exact nomatch r
      | .equal t u =>
        intro e
        have e₁ := ht l t (l₁ _ _ _ e)
        have e₂ := ht l u (l₂ _ _ _ e)
        simp only [trans_l,state_l,trans_p] at e₁ e₂
        rw [trans_step]
        simp [trans_p,state_l,Prog.value,fm_code,Formula.substituteMapped,e₁,e₂]
      | .neg p =>
        intro e
        have a := hp l p (lr _ _ e)
        simp only [trans_l,state_l,trans_p] at a
        rw [trans_step]
        simp [trans_p,state_l,Prog.value,fm_code,Formula.substituteMapped,a]
      | .conj p q | .disj p q | .imp p q | .iff p q =>
        intro e
        have a₁ := hp l p (l₁ _ _ _ e)
        have a₂ := hp l q (l₂ _ _ _ e)
        simp only [trans_l,state_l,trans_p] at a₁ a₂
        rw [trans_step]
        simp [trans_p,state_l,Prog.value,fm_code,Formula.substituteMapped,a₁,a₂]
      | .forallE u p | .existsE u p =>
        intro e
        have a := hp (u::l) p (lr _ _ e)
        simp only [trans_l,state_l,trans_p,List.length_cons] at a
        rw [trans_step]
        simp [trans_p,state_l,Prog.value,fm_code,Formula.substituteMapped,a]
        congr 2
        exact Formula.substituteMapped_congr (fun i => lift_b_cons ρ u l i) (fun _ => rfl) p

theorem trans_agrees_m {b f c g : List sort_m} {m a : Nat} {ρ : VS (d := d) b c g} {τ : VS (d := d) f c g}
    (h : Matches C m a ρ τ) (p : Formula σ b f) :
    trans_at m a (fm_code C p) = fm_code C (p.substituteMapped ρ τ) := by
  have e : p.substituteMapped (fun i => lift_b ρ [] i) (fun i => lift_f τ [] i) = p.substituteMapped ρ τ := by
    apply Formula.substituteMapped_congr
    · intro u i; exact lift_b_nil ρ i
    · intro u i; rfl
  simpa only [trans_at,List.length_nil,e] using
    (trans_agree C h (fm_code C p+1)).2.2 [] p (Nat.lt_succ_self _)

private noncomputable def push_v {b : List sort_m} {u : sort_m} (v : Variable b u) : (l : List sort_m) → Variable (l++b) u
  | [] => v
  | _::l => .there (push_v v l)

@[simp] private theorem push_index {b : List sort_m} {u : sort_m} (v : Variable b u) (l : List sort_m) :
    (push_v v l).index = v.index+l.length := by
  induction l <;> simp [push_v,Variable.index,Nat.add_assoc, *]

private theorem lift_none {c g : List sort_m} (ρ : VS (d := d) [] c g) (l : List sort_m)
    {u : sort_m} (i : Variable (l++[]) u) :
    ∃ v : Variable (l++c) u, i.index = v.index ∧ lift_b ρ l i = .bvar v := by
  induction l with
  | nil => cases i
  | cons a l ih =>
    cases i with
    | here => exact ⟨.here,rfl,rfl⟩
    | there i =>
      obtain_dep ⟨v,ev,e⟩ := ih i
      refine ⟨.there v,congrArg Nat.succ ev,?_⟩
      change (lift_b ρ l i).weakenBound a = .bvar (.there v)
      rw [e]; rfl

mutual
private theorem open_code {f : List sort_m} (c : List sort_m) : ∀ {u : sort_m} (t : Term σ [] f u),
    tm_code C (t.embedBoundClosed c) = tm_code C t
  | _, .bvar i => nomatch i
  | _, .fvar i => by rw [Term.embedBoundClosed_fvar]; rfl
  | _, .app j ts => by simp [tm_code,open_args c ts]
private theorem open_args {f : List sort_m} (c : List sort_m) : ∀ {A : List sort_m} (ts : Arguments σ [] f A),
    args_code C (ts.embedBoundClosed c) = args_code C ts
  | _, .nil => by rw [Arguments.embedBoundClosed_nil]; rfl
  | _, .cons t ts => by simp [args_code,open_code c t,open_args c ts]
end

private theorem lift_open {f g : List sort_m} (τ : VS (d := d) f [] g) (l : List sort_m)
    {u : sort_m} (i : Variable f u) : lift_f τ l i = (τ i).embedBoundClosed (l++[]) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (fun t : Term σ (l++[]) g u => t.weakenBound a) ih

theorem trans_free_m {f g : List sort_m} (p : Formula σ [] f) (τ : VS (d := d) f [] g) (a : Nat)
    (h : ∀ {u : sort_m} (i : Variable f u), arg_l a i.index = tm_code C (τ i)) :
    trans_at 4 a (fm_code C p) = fm_code C (p.substituteFree τ) := by
  change _ = fm_code C (p.substituteMapped VariableSubstitution.boundId τ)
  refine trans_agrees_m C (ρ := @VariableSubstitution.boundId σ [] g) (τ := τ) ?_ p
  constructor
  · intro l u i
    obtain_dep ⟨v,e,ev⟩ := lift_none (@VariableSubstitution.boundId σ [] g) l i
    simp [ev,bound_l,tm_code,e]
  · intro l u i
    rw [lift_open,open_code]
    exact (h i).symm

private theorem lift_bvar {f c g : List sort_m} (τ : VS (d := d) f c g) {u : sort_m}
    (i : Variable f u) (j : Variable c u) (h : τ i = .bvar j) (l : List sort_m) :
    lift_f τ l i = .bvar (push_v j l) := by
  induction l with
  | nil => exact h
  | cons a l ih => exact congrArg (fun t : Term σ (l++c) g u => t.weakenBound a) ih

private theorem lift_fvar {f c g : List sort_m} (τ : VS (d := d) f c g) {u : sort_m}
    (i : Variable f u) (j : Variable g u) (h : τ i = .fvar j) (l : List sort_m) :
    lift_f τ l i = .fvar j := by
  induction l with
  | nil => exact h
  | cons a l ih => exact congrArg (fun t : Term σ (l++c) g u => t.weakenBound a) ih

private theorem lift_one {g : List sort_m} (t : Term σ [] g s) (l : List sort_m)
    (i : Variable (l++[s]) s) :
    (i.index=l.length ∧ lift_b (VariableSubstitution.instantiateTop t) l i = t.embedBoundClosed (l++[])) ∨
    (∃ v : Variable (l++[]) s, i.index=v.index ∧ i.index<l.length ∧
      lift_b (VariableSubstitution.instantiateTop t) l i = .bvar v) := by
  induction l with
  | nil => cases i with | here => exact .inl ⟨rfl,rfl⟩ | there i => cases i
  | cons a l ih =>
    cases i with
    | here => exact .inr ⟨.here,rfl,Nat.zero_lt_succ _,rfl⟩
    | there i =>
      rcases ih i with ⟨e,h⟩ | ⟨v,e,lt,h⟩
      · exact .inl ⟨congrArg Nat.succ e,congrArg (fun t : Term σ (l++[]) g s => t.weakenBound a) h⟩
      · exact .inr ⟨.there v,congrArg Nat.succ e,Nat.succ_lt_succ lt,
          congrArg (fun t : Term σ (l++[]) g s => t.weakenBound a) h⟩

theorem trans_inst_m {g : List sort_m} (t : Term σ [] g s) (p : Formula σ [s] g) :
    trans_at 3 (tm_code C t) (fm_code C p) = fm_code C (p.instantiateTop t) := by
  change _ = fm_code C (p.substituteMapped (VariableSubstitution.instantiateTop t) VariableSubstitution.freeId)
  refine trans_agrees_m C (b := [s]) (f := g) (c := []) (g := g)
    (ρ := VariableSubstitution.instantiateTop t) (τ := @VariableSubstitution.freeId σ [] g) ?_ p
  constructor
  · intro l u i
    cases u
    rcases lift_one t l i with ⟨e,h⟩ | ⟨v,e,lt,h⟩
    · simp [h,bound_l,e,open_code]
    · have nv : v.index ≠ l.length := e ▸ Nat.ne_of_lt lt
      simp [h,bound_l,tm_code,e,nv]
  · intro l u i
    rw [lift_fvar (@VariableSubstitution.freeId σ [] g) i i rfl l]
    simp [free_l,tm_code]

theorem trans_abs_m {g : List sort_m} (p : Formula σ [] (s::g)) :
    trans_at 2 0 (fm_code C p) = fm_code C p.abstractFreeTop := by
  change _ = fm_code C (p.substituteMapped (@VariableSubstitution.abstractBound σ [] g s)
    (@VariableSubstitution.abstractFreeTop σ [] g s))
  refine trans_agrees_m C (b := []) (f := s::g) (c := [s]) (g := g)
    (ρ := @VariableSubstitution.abstractBound σ [] g s) (τ := @VariableSubstitution.abstractFreeTop σ [] g s) ?_ p
  constructor
  · intro l _ i
    obtain_dep ⟨v,e,h⟩ := lift_none (@VariableSubstitution.abstractBound σ [] g s) l i
    simp [bound_l,e,h,tm_code]
  · intro l u i
    cases i with
    | here =>
      rw [lift_bvar (@VariableSubstitution.abstractFreeTop σ [] g s) .here .here rfl l]
      simp [free_l,tm_code,Variable.index]
    | there i =>
      rw [lift_fvar (@VariableSubstitution.abstractFreeTop σ [] g s) (.there i) i rfl l]
      simp [free_l,tm_code,Variable.index]

theorem trans_weak_m {g : List sort_m} (p : Formula σ [] g) :
    trans_at 1 0 (fm_code C p) = fm_code C (p.weakenFree s) := by
  change _ = fm_code C (p.renameMapped VariableRenaming.id (VariableRenaming.weaken s))
  rw [Formula.renameMapped_eq_substituteMapped]
  apply trans_agrees_m C
  constructor
  · intro l u i
    obtain_dep ⟨v,e,h⟩ := lift_none (@VariableSubstitution.boundId σ [] (s::g)) l i
    rw [show lift_b (fun v => .bvar (VariableRenaming.id v)) l i = .bvar v from h]
    simp [bound_l,tm_code,e]
  · intro l u i
    rw [show lift_f (fun v => .fvar (VariableRenaming.weaken s v)) l i = .fvar (.there i) from
      lift_fvar (fun v => .fvar (.there v)) i (.there i) rfl l]
    simp [free_l,tm_code,Variable.index]

theorem trans_closed_m {g : List sort_m} (p : Sentence σ) :
    trans_at 0 0 (fm_code C p) = fm_code C (p.fromSentence (free := g)) := by
  let r : VariableRenaming ([] : List sort_m) g := VariableRenaming.empty
  have e : p.renameMapped VariableRenaming.id r = p.fromSentence := by
    cases g with
    | nil =>
      exact (Formula.renameMapped_congr (rightBound := VariableRenaming.id) (rightFree := VariableRenaming.id)
        (fun _ => rfl) (by intro u i; cases i) p).trans (Formula.renameMapped_id p)
    | cons a g => rfl
  rw [← e]
  rw [Formula.renameMapped_eq_substituteMapped]
  apply trans_agrees_m C
  constructor
  · intro l u i
    obtain_dep ⟨v,e,h⟩ := lift_none (@VariableSubstitution.boundId σ [] g) l i
    rw [show lift_b (fun v => .bvar (VariableRenaming.id v)) l i = .bvar v from h]
    simp [bound_l,tm_code,e]
  · intro l u i; cases i

private theorem arg_at_code {g : List sort_m} : ∀ {f : List sort_m} (ts : Arguments σ [] g f)
    {u : sort_m} (i : Variable f u), arg_l (args_code C ts) i.index = tm_code C (subst_of ts i)
  | _, .nil, _, i => nomatch i
  | _, .cons t ts, _, .here => arg_node_zero_m _ _
  | _, .cons t ts, _, .there i => by
    simp only [args_code,Variable.index,arg_node_succ_m]
    exact arg_at_code ts i

theorem trans_subst_m {f g : List sort_m} (p : Formula σ [] f) (ts : Arguments σ [] g f) :
    trans_at 4 (args_code C ts) (fm_code C p) = fm_code C (p.substituteFree (subst_of ts)) :=
  trans_free_m C p (subst_of ts) _ (arg_at_code C ts)

end YesMetaZFC.Logic.Arithmetic.Effective

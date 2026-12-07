import YesMetaZFC.Model.Arithmetic.PA.FiniteClosure.Model

/-! # 有界算术表达式的内部求值 -/
namespace YesMetaZFC.Model.Arithmetic.PA.Bounded
open Logic FirstOrder Logic.Arithmetic FiniteClosure
set_option autoImplicit false
universe u
local_alias "s" => sort_m.num
variable {A : Structure.{0,0,0,u} signature_m}
local_alias "N" => Numeral.value_l (ℳ := A)
local_alias "Z" => zero_l A
local_alias "O" => succ_l (zero_l A)

inductive Op where | add | mul | eq | lt | and | or

inductive Expr where
  | zero
  | head
  | shift (x : Expr)
  | succ (x : Expr)
  | bin (op : Op) (x y : Expr)
  | ex (bound body : Expr)

noncomputable def push (ρ : Nat → num_l A) (a : num_l A) : Nat → num_l A
  | 0 => a
  | i+1 => ρ i

private noncomputable def bit (p : Prop) (v : num_l A) : Prop := (p ∧ v = O) ∨ (¬ p ∧ v = Z)

noncomputable def Op.value : Op → num_l A → num_l A → num_l A → Prop
  | .add, x,y,v => v = add_l x y
  | .mul, x,y,v => v = mul_l x y
  | .eq, x,y,v => bit (x = y) v
  | .lt, x,y,v => bit (lt_l x y) v
  | .and, x,y,v => bit (x = O ∧ y = O) v
  | .or, x,y,v => bit (x = O ∨ y = O) v

noncomputable def Expr.value : Expr → (Nat → num_l A) → num_l A → Prop
  | .zero, _, v => v = Z
  | .head, ρ, v => v = ρ 0
  | .shift p, ρ, v => p.value (fun i => ρ (i+1)) v
  | .succ p, ρ, v => ∃ x, p.value ρ x ∧ v = succ_l x
  | .bin o p q, ρ, v => ∃ x y, p.value ρ x ∧ q.value ρ y ∧ o.value x y v
  | .ex b p, ρ, v => ∃ n, b.value ρ n ∧ bit (∃ x, lt_l x n ∧ p.value (push ρ x) O) v

noncomputable def Expr.var : Nat → Expr
  | 0 => .head
  | i+1 => .shift (.var i)

@[simp] theorem Expr.var_val (i : Nat) (ρ : Nat → num_l A) (y : num_l A) :
    (Expr.var i).value ρ y ↔ y = ρ i := by
  induction i generalizing ρ with
  | zero => rfl
  | succ i ih => exact ih _

private theorem bit_exists (p : Prop) : ∃ v : num_l A, bit p v := by
  classical
  by_cases e : p
  · exact ⟨O,.inl ⟨e,rfl⟩⟩
  · exact ⟨Z,.inr ⟨e,rfl⟩⟩

private theorem bit_unique {p : Prop} {x y : num_l A} (a : bit p x) (b : bit p y) : x = y := by
  rcases a with ⟨e,rfl⟩ | ⟨e,rfl⟩
  · exact ((b.resolve_right (fun v => v.1 e)).2).symm
  · exact ((b.resolve_left (fun v => e v.1)).2).symm

theorem Expr.total (p : Expr) (ρ : Nat → num_l A) : ∃ v, p.value ρ v := by
  induction p generalizing ρ with
  | zero => exact ⟨Z,rfl⟩
  | head => exact ⟨ρ 0,rfl⟩
  | shift p ih => exact ih _
  | succ p ih => obtain_dep ⟨x,hx⟩ := ih ρ; exact ⟨_,x,hx,rfl⟩
  | bin o p q hp hq =>
    obtain_dep ⟨x,hx⟩ := hp ρ
    obtain_dep ⟨y,hy⟩ := hq ρ
    have e : ∃ v, o.value x y v := by
      cases o <;> first | exact ⟨_,rfl⟩ | exact bit_exists _
    exact e.imp (fun _ hv => ⟨x,y,hx,hy,hv⟩)
  | ex b p hb hp =>
    obtain_dep ⟨n,hn⟩ := hb ρ
    exact (bit_exists _).imp (fun _ hv => ⟨n,hn,hv⟩)

theorem Expr.unique (p : Expr) (ρ : Nat → num_l A) {u v : num_l A} (hu : p.value ρ u) (hv : p.value ρ v) : u=v := by
  induction p generalizing ρ u v with
  | zero => exact hu.trans hv.symm
  | head => exact hu.trans hv.symm
  | shift p ih => exact ih _ hu hv
  | succ p ih =>
    obtain ⟨x,hx,rfl⟩ := hu
    obtain ⟨y,hy,rfl⟩ := hv
    exact congrArg succ_l (ih ρ hx hy)
  | bin o p q hp hq =>
    obtain_dep ⟨x,y,hx,hy,hm⟩ := hu
    obtain_dep ⟨a,b,ha,hb,hn⟩ := hv
    obtain rfl := hp ρ hx ha
    obtain rfl := hq ρ hy hb
    cases o <;> first | exact hm.trans hn.symm | exact bit_unique hm hn
  | ex b p hb hp =>
    obtain_dep ⟨n,hn,hm⟩ := hu
    obtain_dep ⟨k,hk,hv⟩ := hv
    obtain rfl := hb ρ hn hk
    exact bit_unique hm hv

noncomputable def read (xs : List (num_l A)) (i : Nat) : num_l A := (xs[i]?).getD Z

noncomputable def stack : List (num_l A) → num_l A
  | [] => Z
  | a::xs => pair a (stack xs)

theorem read_cons (a : num_l A) (l : List (num_l A)) : read (a::l) = push (read l) a := by
  funext i; cases i <;> rfl

private theorem stack_split (h : Theory.Models A Logic.Arithmetic.PA.theory_m) (l : List (num_l A)) :
    stack l = pair (read l 0) (stack l.tail) := by
  cases l with
  | nil => simp only [stack,read,List.getElem?_nil,Option.getD_none,List.tail_nil,pair,Q.add_zero_m (q_models_m h),Q.mul_zero_m (q_models_m h)]
  | cons => rfl

private noncomputable def pn (a b : Nat) := (a+b)*(a+b)+a
private theorem pn_num (h : Theory.Models A Logic.Arithmetic.PA.theory_m) (a b : Nat) :
    N (pn a b) = pair (N a) (N b) := by simp only [pn,pair,Numeral.add_m (PA.q_models_m h),Numeral.mul_m (PA.q_models_m h)]

private noncomputable def Op.tag : Op → Nat
  | .add => 4 | .mul => 5 | .eq => 6 | .lt => 7 | .and => 8 | .or => 9

noncomputable def Expr.code : Expr → Nat
  | .zero => pn 0 0
  | .head => pn 1 0
  | .shift p => pn 2 p.code
  | .succ p => pn 3 p.code
  | .bin op p q => pn op.tag (pn p.code q.code)
  | .ex b p => pn 10 (pn b.code p.code)

private noncomputable abbrev ctx : Nat → SortContext signature_m
  | 0 => []
  | k+1 => s :: ctx k

private noncomputable def vr : {n : Nat} → (i : Nat) → i<n → Variable (ctx n) s
  | 0, _, h => (Nat.not_lt_zero _ h).elim
  | _+1, 0, _ => .here
  | _+1, i+1, h => .there (vr i (Nat.lt_of_succ_lt_succ h))

private noncomputable def v {n : Nat} (i : Fin n) : T (ctx n) := .fvar (vr i.val i.isLt)
private noncomputable abbrev R (n : Nat) := Rule (ctx n)
private noncomputable def key (c a y : num_l A) := pair c (pair a y)
private noncomputable def key_m {Δ : SortContext signature_m} (c a y : T Δ) := pair_m c (pair_m a y)

private noncomputable def bit_m {Δ : SortContext signature_m} (φ : F Δ) (y : T Δ) : F Δ :=
  .disj (.conj φ (.equal y (succ_m zero_m))) (.conj (.neg φ) (.equal y zero_m))

private noncomputable def Op.form (o : Op) {Δ : SortContext signature_m} (x y z : T Δ) : F Δ :=
  match o with
  | .add => .equal z (add_m x y)
  | .mul => .equal z (mul_m x y)
  | .eq => bit_m (.equal x y) z
  | .lt => bit_m (lt_m x y) z
  | .and => bit_m (.conj (.equal x (succ_m zero_m)) (.equal y (succ_m zero_m))) z
  | .or => bit_m (.disj (.equal x (succ_m zero_m)) (.equal y (succ_m zero_m))) z

private theorem Op.form_sat (o : Op) {Δ : SortContext signature_m} (x y z : T Δ) (η : Env A [] Δ) :
    (o.form x y z).satisfies η ↔ o.value (x.eval η) (y.eval η) (z.eval η) := by
  cases o <;> simp only [Op.form,Op.value,bit_m,bit,Formula.satisfies,lt_sat_m] <;> rfl

-- 五个自由槽依次是结果、赋值栈、标签、负载和当前计算状态。
private noncomputable def zeroR : R 5 := .atom (.conj (.equal (v 3) zero_m) (.equal (v 0) zero_m))
private noncomputable def headR : R 5 :=
  let a := v (n := 7)
  .conj (.atom (.equal (v 3) zero_m))
    (.ex (.ex (.atom (.conj (.equal (a 3) (pair_m (a 1) (a 0))) (.equal (a 2) (a 1))))))
private noncomputable def tailR : R 5 :=
  let a := v (n := 7)
  .ex (.ex (.conj (.atom (.equal (a 3) (pair_m (a 1) (a 0)))) (.call (key_m (a 5) (a 0) (a 2)))))
private noncomputable def succR : R 5 :=
  let a := v (n := 6)
  .ex (.conj (.call (key_m (a 4) (a 2) (a 0))) (.atom (.equal (a 1) (succ_m (a 0)))))
private noncomputable def binR (o : Op) : R 5 :=
  let a := v (n := 9)
  .ex (.ex (.ex (.ex (.conj (.atom (.equal (a 7) (pair_m (a 3) (a 2))))
    (.conj (.call (key_m (a 3) (a 5) (a 1))) (.conj (.call (key_m (a 2) (a 5) (a 0)))
      (.atom (o.form (a 1) (a 0) (a 4)))))))))

private noncomputable def exR : R 5 :=
  let a := v (n := 8)
  let b := v (n := 9)
  let c := v (n := 10)
  let pos : R 8 := .conj (.atom (.equal (a 3) (succ_m zero_m))) (.ex (.conj (.atom (lt_m (b 0) (b 1)))
    (.call (key_m (b 2) (pair_m (b 0) (b 5)) (succ_m zero_m)))))
  let neg : R 8 := .conj (.atom (.equal (a 3) zero_m)) (.allLt (a 0) (.ex (.conj
    (.atom (.neg (.equal (c 0) (succ_m zero_m)))) (.call (key_m (c 3) (pair_m (c 1) (c 6)) (c 0))))))
  -- 即使界为零，也要有体表达式的证书。
  let body : R 8 := .ex (.call (key_m (b 2) (pair_m zero_m (b 5)) (b 0)))
  .ex (.ex (.ex (.conj (.atom (.equal (a 6) (pair_m (a 2) (a 1))))
    (.conj (.call (key_m (a 2) (a 4) (a 0))) (.conj body (.disj pos neg))))))

private noncomputable def table : List (Nat × R 5) := [(0,zeroR),(1,headR),(2,tailR),(3,succR),
  (4,binR .add),(5,binR .mul),(6,binR .eq),(7,binR .lt),(8,binR .and),(9,binR .or),(10,exR)]

private noncomputable def select : List (Nat × R 5) → R 5
  | [] => .atom .falsum
  | (i,r)::rs => .disj (.conj (.atom (.equal (v 2) (numeral_m i))) r) (select rs)

private noncomputable def dispatch : R 1 :=
  let a := v (n := 5)
  .ex (.ex (.ex (.ex (.conj
    (.atom (.equal (a 4) (key_m (pair_m (a 2) (a 3)) (a 1) (a 0)))) (select table)))))

private noncomputable abbrev Check (x : num_l A) : Prop := Eval dispatch x
noncomputable def Eval_d (c a y : num_l A) : Prop := Check (key c a y)
private noncomputable def check_m : F [s] := eval_m dispatch

private noncomputable def frame (q d t a v : num_l A) : Env A [] (ctx 5) :=
  ((((Env.empty.pushFree q).pushFree d).pushFree t).pushFree a).pushFree v

private theorem selected_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
    (l : List (Nat × R 5)) (q d a y : num_l A) (i : Nat) :
    (select l).sat (Check (A := A)) (frame q d (N i) a y) ↔
      ∃ p, (i,p) ∈ l ∧ p.sat (Check (A := A)) (frame q d (N i) a y) := by
  induction l with
  | nil => simp [select,Rule.sat,Formula.satisfies]
  | cons t ts ih =>
    obtain_dep ⟨j,r⟩ := t
    simp only [select,Rule.sat,Formula.satisfies,Numeral.eval_m,ih,List.mem_cons,Prod.mk.injEq]
    change (N i = N j ∧ _ ∨ _) ↔ _
    have e : N i = N j ↔ i=j := ⟨Numeral.injective_m (PA.q_models_m h),congrArg N⟩
    rw [e]
    constructor
    · rintro (⟨eq,hr⟩|⟨u,hu,ht⟩)
      · exact ⟨r,.inl ⟨eq,rfl⟩,hr⟩
      · exact ⟨u,.inr hu,ht⟩
    · rintro ⟨u,⟨eq,rfl⟩|hu,ht⟩
      · exact .inl ⟨eq,ht⟩
      · exact .inr ⟨u,hu,ht⟩

private theorem check_cases_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m) (c a y : num_l A) :
    Check (key c a y) ↔ ∃ d t, c = pair t d ∧ (select table).sat Check (frame (key c a y) d t a y) := by
  refine (eval_iff h dispatch (key c a y)).trans ?_
  simp only [dispatch, Rule.sat, Formula.satisfies]
  change (∃ d' t' a' y', key c a y = key (pair t' d') a' y' ∧
    (select table).sat Check (frame (key c a y) d' t' a' y')) ↔ _
  constructor
  · rintro ⟨d',t',a',y',e,r⟩
    obtain ⟨e₀,e₁⟩ := pair_inj h e
    obtain ⟨rfl,rfl⟩ := pair_inj h e₁
    exact ⟨d',t',e₀,r⟩
  · rintro ⟨d,t,e,r⟩
    exact_pack ⟨d,t,a,y,congrArg (fun z => key z a y) e,r⟩

private theorem row_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m) (i : Nat) (d a y : num_l A) :
    Check (key (pair (N i) d) a y) ↔ ∃ r, (i,r) ∈ table ∧
      r.sat (Check (A := A)) (frame (key (pair (N i) d) a y) d (N i) a y) := by
  refine (check_cases_m h _ a y).trans (Iff.trans ?_ (selected_m h table _ _ _ _ _))
  constructor
  · rintro ⟨d',t',e,r⟩
    obtain ⟨rfl,rfl⟩ := pair_inj h e
    exact r
  · exact fun r => ⟨d,N i,rfl,r⟩

/-- 标准公式码的值在任意模型赋值上正确，栈和结果都允许非标准。 -/
theorem correct_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m) (p : Expr) (xs : List (num_l A)) (y : num_l A) :
    Eval_d (N p.code) (stack xs) y ↔ p.value (read xs) y := by
  unfold Eval_d
  induction p generalizing xs y with
  | zero =>
    rw [Expr.code,pn_num h,row_m h]
    simp [table,zeroR,Rule.sat,Formula.satisfies]
    exact ⟨And.right, fun e => ⟨rfl,e⟩⟩
  | head =>
    rw [Expr.code,pn_num h,row_m h]
    simp [table,headR,Rule.sat,Formula.satisfies]
    change (N 0 = Z ∧ ∃ x e, stack xs = pair x e ∧ y=x) ↔ y = read xs 0
    exact ⟨fun ⟨_,x,e,hx,hy⟩ => hy.trans ((pair_inj h ((stack_split h xs).symm.trans hx)).1.symm),
      fun hy => ⟨rfl,read xs 0,stack xs.tail,stack_split h xs,hy⟩⟩
  | shift p ih =>
    rw [Expr.code,pn_num h,row_m h]
    simp [table,tailR,Rule.sat,Formula.satisfies]
    change (∃ x e, stack xs = pair x e ∧ Check (key (N p.code) e y)) ↔ _
    have tail : read xs.tail = (fun i => read xs (i+1)) := by funext i; cases xs <;> rfl
    change _ ↔ p.value (fun i => read xs (i+1)) y
    rw [← tail]
    constructor
    · rintro ⟨x,e,hx,hh⟩
      have e₀ := (pair_inj h ((stack_split h xs).symm.trans hx)).2
      exact (ih xs.tail y).mp (e₀.symm ▸ hh)
    · intro e
      exact ⟨read xs 0,stack xs.tail,stack_split h xs,(ih xs.tail _).mpr e⟩
  | succ p ih =>
    rw [Expr.code,pn_num h,row_m h]
    simp [table,succR,Rule.sat,Formula.satisfies]
    change (∃ x, Check (key (N p.code) (stack xs) x) ∧ y=succ_l x) ↔ _
    simp only [ih,Expr.value]
  | bin o p q hp hq =>
    rw [Expr.code,pn_num h,pn_num h,row_m h]
    let c := pair (N p.code) (N q.code)
    let k := key (pair (N o.tag) c) (stack xs) y
    have rule : (∃ r, (o.tag,r) ∈ table ∧ r.sat (Check (A := A))
        (frame k c (N o.tag) (stack xs) y)) ↔ (binR o).sat Check (frame k c (N o.tag) (stack xs) y) := by
      cases o <;> simp [Op.tag,table]
    rw [rule]
    simp only [binR,Rule.sat,Formula.satisfies]
    simp only [Op.form_sat]
    change (∃ c d x z, pair (N p.code) (N q.code) = pair c d ∧ Check (key c (stack xs) x) ∧
      Check (key d (stack xs) z) ∧ o.value x z y) ↔ _
    constructor
    · rintro ⟨c,d,x,z,e,a,b,hv⟩
      obtain ⟨rfl,rfl⟩ := pair_inj h e
      exact ⟨x,z,(hp xs x).mp a,(hq xs z).mp b,hv⟩
    · rintro ⟨x,z,a,b,hv⟩
      exact_pack ⟨N p.code,N q.code,x,z,rfl,(hp xs x).mpr a,(hq xs z).mpr b,hv⟩
  | ex b p hb hp =>
    rw [Expr.code,pn_num h,pn_num h,row_m h]
    simp [table,exR,Rule.sat,Formula.satisfies]
    change (∃ c d n, pair (N b.code) (N p.code) = pair c d ∧ Check (key c (stack xs) n) ∧
      (∃ z, Check (key d (stack (Z::xs)) z)) ∧ ((y=O ∧ ∃ x, lt_l x n ∧ Check (key d (stack (x::xs)) O)) ∨
       (y=Z ∧ ∀ x, lt_l x n → ∃ z, z ≠ O ∧ Check (key d (stack (x::xs)) z)))) ↔ _
    constructor
    · rintro ⟨c,d,n,e,hc,_,hs⟩
      obtain ⟨rfl,rfl⟩ := pair_inj h e
      refine ⟨n,(hb xs n).mp hc,?_⟩
      rcases hs with ⟨ey,x,hx,ht⟩ | ⟨ey,ht⟩
      · exact .inl ⟨⟨x,hx,read_cons x xs ▸ (hp (x::xs) O).mp ht⟩,ey⟩
      · refine .inr ⟨?_,ey⟩
        rintro ⟨x,hx,hv⟩
        obtain_dep ⟨z,nz,hs⟩ := ht x hx
        exact nz (p.unique _ (read_cons x xs ▸ (hp (x::xs) z).mp hs) hv)
    · rintro ⟨n,hn,hs⟩
      obtain_dep ⟨z,hz⟩ := p.total (read (Z::xs))
      refine_pack ⟨N b.code,N p.code,n,rfl,(hb xs n).mpr hn,⟨z,(hp (Z::xs) z).mpr hz⟩,?_⟩
      rcases hs with ⟨⟨x,hx,ht⟩,ey⟩ | ⟨ht,ey⟩
      · exact .inl ⟨ey,x,hx,(hp (x::xs) O).mpr ((read_cons x xs).symm ▸ ht)⟩
      · refine .inr ⟨ey,fun x hx => ?_⟩
        obtain_dep ⟨u,hu⟩ := p.total (read (x::xs))
        exact ⟨u,fun e => ht ⟨x,hx,e ▸ (read_cons x xs ▸ hu)⟩,(hp (x::xs) u).mpr hu⟩

/-- 在任意上下文中使用统一求值公式。 -/
noncomputable def value_m {Δ : SortContext signature_m} (c a y : T Δ) : F Δ := app₁ check_m (key_m c a y)

theorem value_sat_m {Δ : SortContext signature_m} (c a y : T Δ) (η : Env A [] Δ) :
    (value_m c a y).satisfies η ↔ Eval_d (c.eval η) (a.eval η) (y.eval η) := by
  rw [value_m,app₁_sat]
  rfl

private theorem unpack_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m) (n : Nat)
    {x y : num_l A} (e : N n = pair x y) : ∃ i j, x = N i ∧ y = N j ∧ n = pn i j := by
  obtain_dep ⟨i,hi⟩ := (Numeral.le_value_m h n).mp (e.symm ▸ pair_left h x y)
  obtain_dep ⟨j,hj⟩ := (Numeral.le_value_m h n).mp (e.symm ▸ pair_right h x y)
  rw [hi,hj,← pn_num h] at e
  exact ⟨i,j,hi,hj,Numeral.injective_m (PA.q_models_m h) e⟩

private theorem pn_le (i j : Nat) : i ≤ pn i j ∧ j ≤ pn i j := by
  have t := Nat.le_mul_self (n := i+j)
  unfold pn
  omega

private theorem pn_lt (i j : Nat) (h : 0 < i) : j < pn i j := by
  have t := Nat.le_mul_self (n := i+j)
  unfold pn
  omega

/-- 有内部计算证书的标准数码一定是实际的表达式码。 -/
theorem code_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m) (n : Nat) (a y : num_l A)
    (e : Eval_d (N n) a y) : ∃ p : Expr, p.code = n := by
  induction n using Nat.strongRecOn generalizing a y with
  | ind n ih =>
    obtain_dep ⟨d,t,eq,hs⟩ := (check_cases_m h (N n) a y).mp e
    obtain_dep ⟨i,j,rfl,rfl,rfl⟩ := unpack_m h n eq
    obtain_dep ⟨r,hr,hv⟩ := (selected_m h table _ _ _ _ _).mp hs
    have sub (hi : 0 < i) (a y : num_l A) (e : Eval_d (N j) a y) := ih j (pn_lt i j hi) a y e
    have children (hi : 0 < i) {x y : num_l A} (e : N j = pair x y) {a b u v : num_l A}
        (hx : Eval_d x a u) (hy : Eval_d y b v) : ∃ p q : Expr, j = pn p.code q.code := by
      obtain_dep ⟨k,l,rfl,rfl,he⟩ := unpack_m h j e
      obtain_dep ⟨p,ep⟩ := ih k (Nat.lt_of_le_of_lt (he.symm ▸ (pn_le k l).1) (pn_lt i j hi)) a u hx
      obtain_dep ⟨q,eq⟩ := ih l (Nat.lt_of_le_of_lt (he.symm ▸ (pn_le k l).2) (pn_lt i j hi)) b v hy
      exact ⟨p,q,by rw [ep,eq]; exact he⟩
    have binary (o : Op) (e₀ : i = o.tag) (hi : 0 < o.tag) (hv : (binR o).sat Check
        (frame (key (N (pn o.tag j)) a y) (N j) (N o.tag) a y)) :
        ∃ p : Expr, p.code = pn o.tag j := by
      change ∃ c d u v, N j = pair c d ∧ Eval_d c a u ∧ Eval_d d a v ∧ _ at hv
      obtain_dep ⟨c,d,u,v,e,hc,hd,_⟩ := hv
      obtain_dep ⟨p,q,he⟩ := children (e₀.symm ▸ hi) e hc hd
      exact ⟨.bin o p q,congrArg (pn o.tag) he.symm⟩
    simp only [table,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at hr
    rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have e : N j = N 0 := hv.1
      exact ⟨.zero,congrArg (pn 0) (Numeral.injective_m (PA.q_models_m h) e).symm⟩
    · have e : N j = N 0 := hv.1
      exact ⟨.head,congrArg (pn 1) (Numeral.injective_m (PA.q_models_m h) e).symm⟩
    · obtain_dep ⟨x,b,_,he⟩ := hv
      obtain ⟨p,rfl⟩ := sub (by decide) b y he
      exact ⟨.shift p,rfl⟩
    · obtain_dep ⟨x,he,_⟩ := hv
      obtain ⟨p,rfl⟩ := sub (by decide) a x he
      exact ⟨.succ p,rfl⟩
    · exact binary .add rfl (by decide) hv
    · exact binary .mul rfl (by decide) hv
    · exact binary .eq rfl (by decide) hv
    · exact binary .lt rfl (by decide) hv
    · exact binary .and rfl (by decide) hv
    · exact binary .or rfl (by decide) hv
    · obtain_dep ⟨c,d,z,e,hc,⟨v,hd⟩,_⟩ := hv
      obtain_dep ⟨p,q,he⟩ := children (by decide) e hc hd
      exact ⟨.ex p q,congrArg (pn 10) he.symm⟩

end YesMetaZFC.Model.Arithmetic.PA.Bounded

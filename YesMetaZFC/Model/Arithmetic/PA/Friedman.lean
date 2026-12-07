import YesMetaZFC.Model.Arithmetic.PA.Friedman.Transfer
import YesMetaZFC.Model.FirstOrder.Morphism
import YesMetaZFC.Logic.Arithmetic.NatPairing

/-! # Friedman 真初段自嵌入定理 -/
namespace YesMetaZFC.Model.Arithmetic.PA
open Logic FirstOrder Logic.Arithmetic Bounded Friedman
open Logic.Arithmetic.NatPairing (pair_l unpair_l unpair_pair_l)
set_option autoImplicit false
universe u
variable {A : Structure.{0,0,0,u} signature_m}
local_alias "Z" => zero_l A
local_alias "O" => succ_l (zero_l A)
private noncomputable abbrev Tup (A : Structure.{0,0,0,u} signature_m) := List (num_l A × num_l A)
private noncomputable abbrev src (l : Tup A) := l.map Prod.fst
private noncomputable abbrev tgt (l : Tup A) := l.map Prod.snd
private noncomputable def good (B : num_l A) (l : Tup A) := Tr_d B (src l) (tgt l) ∧ ∀ p ∈ l, lt_l p.2 B

private theorem slot_m (l : Tup A) (p : num_l A × num_l A) (hp : p ∈ l) :
    ∃ i, p.1 = read (src l) i ∧ p.2 = read (tgt l) i := by
  induction l with
  | nil => exact (List.not_mem_nil hp).elim
  | cons q l ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨0,rfl,rfl⟩
    · obtain_dep ⟨i,eu,ev⟩ := ih hp
      exact ⟨i+1,eu,ev⟩

private theorem sat_iff_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
    {B : num_l A} {u v : List (num_l A)} (H : Tr_d B u v) (p : Expr) : p.Sat (read u) ↔ p.Sat (read v) := by
  have forward (p : Expr) (hp : p.Sat (read u)) : p.Sat (read v) := by
    have r (x : num_l A) (l : List (num_l A)) : (p.rename Nat.succ).Sat (read (x::l)) ↔ p.Sat (read l) := by
      change (p.rename Nat.succ).value (read (x::l)) O ↔ p.value (read l) O
      rw [Expr.rename_val]
      rfl
    obtain_dep ⟨w,_,hw⟩ := H (p.rename Nat.succ) ⟨Z,(r Z u).mpr hp⟩
    exact (r w v).mp hw
  exact ⟨forward p, fun hp => Classical.byContradiction fun hn =>
    (Expr.not_sat h _ _).mp (forward p.not ((Expr.not_sat h _ _).mpr hn)) hp⟩

private theorem eq_iff_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
    {B : num_l A} {u v : List (num_l A)} (H : Tr_d B u v) {p q : Expr} {a b x y : num_l A}
    (ha : p.value (read u) a) (hb : q.value (read u) b)
    (hx : p.value (read v) x) (hy : q.value (read v) y) : a=b ↔ x=y :=
  (Expr.eq_sat h ha hb).symm.trans ((sat_iff_m h H _).trans (Expr.eq_sat h hx hy))

private theorem step_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
    (non : ∃ b : num_l A, ¬ Numeral.Std_d b) {B : num_l A} (x y : num_l A) (l : Tup A) (H : good B l) :
    ∃ k : Tup A, good B k ∧ (∀ p ∈ l, p ∈ k) ∧ (∃ t, (x,t) ∈ k) ∧
      ((∃ p ∈ l, lt_l y p.2) → ∃ a, (a,y) ∈ k) := by
  classical
  obtain_dep ⟨t,ht,ht'⟩ := forth_m h non H.1 x
  let k := (x,t)::l
  have hk : good B k := ⟨ht',fun p hp => (List.mem_cons.mp hp).elim (fun eq => eq.symm ▸ ht) (H.2 p)⟩
  by_cases e : ∃ p ∈ l, lt_l y p.2
  · obtain_dep ⟨p,hp,hy⟩ := e
    have hp' : p ∈ k := List.mem_cons_of_mem _ hp
    obtain_dep ⟨i,_,ev⟩ := slot_m k p hp'
    obtain_dep ⟨a,_,ha⟩ := back_m h non hk.1 i y (ev ▸ hy)
    have hb := lt_trans_m (PA.qf_models_m h) hy (H.2 p hp)
    refine ⟨(a,y)::k,⟨ha,fun p hp => (List.mem_cons.mp hp).elim (fun e => e.symm ▸ hb) (hk.2 p)⟩,?_,?_,?_⟩
    · exact fun p hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)
    · exact ⟨t,List.mem_cons_of_mem _ List.mem_cons_self⟩
    · exact fun _ => ⟨a,List.mem_cons_self⟩
  · exact ⟨k,hk,fun _ hp => List.mem_cons_of_mem _ hp,⟨t,List.mem_cons_self⟩,fun hc => (e hc).elim⟩

private theorem pair_le_m (n i : Nat) : n ≤ pair_l n i := by
  have a := Nat.le_mul_self (n := n)
  have b := Nat.le_mul_self (n := i)
  unfold pair_l
  split <;> omega

/-- 可数非标准 PA 模型同构于自身的一段真初段，且像有一个统一的严格上界。 -/
theorem friedman_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
    (non : ∃ b : num_l A, ¬ Numeral.Std_d b) (e : Nat → num_l A) (he : Function.Surjective e) :
    ∃ (j : Str_emb A A) (B : num_l A), (∀ x, lt_l (j.map sort_m.num x) B) ∧
      ∀ x y, lt_l y (j.map sort_m.num x) → ∃ z, j.map sort_m.num z = y := by
  classical
  obtain_dep ⟨B,hB⟩ := start_m h non
  -- 每轮加入编号 n 的源点，并回访编号为解对第二项的目标点。
  have next (n : Nat) (l : {l : Tup A // good B l}) :
      ∃ k : {l : Tup A // good B l}, (∀ p ∈ l.val, p ∈ k.val) ∧ (∃ t, (e n,t) ∈ k.val) ∧
        ((∃ p ∈ l.val, lt_l (e (unpair_l n).2) p.2) → ∃ a, (a,e (unpair_l n).2) ∈ k.val) := by
    obtain_dep ⟨k,hk,hi,ht,hb⟩ := step_m h non (e n) (e (unpair_l n).2) l.val l.property
    exact ⟨⟨k,hk⟩,hi,ht,hb⟩
  let step (n : Nat) (l : {l : Tup A // good B l}) := Classical.choose (next n l)
  have steps (n : Nat) (l : {l : Tup A // good B l}) := Classical.choose_spec (next n l)
  let seq : Nat → {l : Tup A // good B l} := Nat.rec ⟨([] : Tup A),hB,by simp⟩ step
  have mono {n m : Nat} (hn : n ≤ m) (p : num_l A × num_l A) (hp : p ∈ (seq n).val) : p ∈ (seq m).val := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction k with
    | zero => exact hp
    | succ k ih => exact (steps (n+k) (seq (n+k))).1 p ih
  let G (x y : num_l A) := ∃ n, (x,y) ∈ (seq n).val
  have total (x : num_l A) : ∃ y, G x y := by
    obtain ⟨n,rfl⟩ := he x
    exact (steps n (seq n)).2.1.imp (fun _ hy => ⟨n+1,hy⟩)
  let f (a : num_l A) := Classical.choose (total a)
  have hg (a : num_l A) : G a (f a) := Classical.choose_spec (total a)
  -- 两个图点总能放在同一轮，等式保持给出函数性和单射。
  have equal {a b x y : num_l A} (hx : G a x) (hy : G b y) : a=b ↔ x=y := by
    obtain_dep ⟨n,hn⟩ := hx
    obtain_dep ⟨m,hm⟩ := hy
    let k := max n m
    let l := (seq k).val
    obtain_dep ⟨i,ai,xi⟩ := slot_m l _ (mono (Nat.le_max_left n m) _ hn)
    obtain_dep ⟨j,bj,yj⟩ := slot_m l _ (mono (Nat.le_max_right n m) _ hm)
    exact eq_iff_m h (seq k).property.1 ((Expr.var_val i _ _).mpr ai) ((Expr.var_val j _ _).mpr bj)
      ((Expr.var_val i _ _).mpr xi) ((Expr.var_val j _ _).mpr yj)
  have frame (l : List (num_l A)) : ∃ n, ∀ a ∈ l, (a,f a) ∈ (seq n).val := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons a l ih =>
      obtain_dep ⟨m,hm⟩ := hg a
      obtain_dep ⟨n,hn⟩ := ih
      refine ⟨max m n,fun b hmem => ?_⟩
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact mono (Nat.le_max_left _ _) _ hm
      · exact mono (Nat.le_max_right _ _) _ (hn b hmem)
  -- 在同一轮中解释每条运算等式的输入和输出。
  have f_zero : f Z = Z := by
    obtain_dep ⟨n,hn⟩ := hg Z
    obtain_dep ⟨i,eu,ev⟩ := slot_m (seq n).val _ hn
    exact (eq_iff_m (q := .zero) h (seq n).property.1
      ((Expr.var_val i _ _).mpr eu) rfl ((Expr.var_val i _ _).mpr ev) rfl).mp rfl
  have f_succ (a : num_l A) : f (succ_l a) = succ_l (f a) := by
    obtain_dep ⟨n,hn⟩ := frame [a,succ_l a]
    let l := (seq n).val
    obtain_dep ⟨i,eu,ev⟩ := slot_m l _ (hn a (by simp))
    obtain_dep ⟨j,du,dv⟩ := slot_m l _ (hn (succ_l a) (by simp))
    have pu : (Expr.succ (.var i)).value (read (src l)) (succ_l a) := ⟨a,(Expr.var_val i _ _).mpr eu,rfl⟩
    have pv : (Expr.succ (.var i)).value (read (tgt l)) (succ_l (f a)) := ⟨f a,(Expr.var_val i _ _).mpr ev,rfl⟩
    exact (eq_iff_m h (seq n).property.1 ((Expr.var_val j _ _).mpr du) pu ((Expr.var_val j _ _).mpr dv) pv).mp rfl
  have f_bin (o : Op) (g : num_l A → num_l A → num_l A) (run : ∀ a b, o.value a b (g a b))
      (a b : num_l A) : f (g a b) = g (f a) (f b) := by
    obtain_dep ⟨n,hn⟩ := frame [a,b,g a b]
    let l := (seq n).val
    obtain_dep ⟨i,au,av⟩ := slot_m l _ (hn a (by simp))
    obtain_dep ⟨j,bu,bv⟩ := slot_m l _ (hn b (by simp))
    obtain_dep ⟨k,cu,cv⟩ := slot_m l _ (hn (g a b) (by simp))
    have pu : (Expr.bin o (.var i) (.var j)).value (read (src l)) (g a b) :=
      ⟨a,b,(Expr.var_val i _ _).mpr au,(Expr.var_val j _ _).mpr bu,run _ _⟩
    have pv : (Expr.bin o (.var i) (.var j)).value (read (tgt l)) (g (f a) (f b)) :=
      ⟨f a,f b,(Expr.var_val i _ _).mpr av,(Expr.var_val j _ _).mpr bv,run _ _⟩
    exact (eq_iff_m h (seq n).property.1 ((Expr.var_val k _ _).mpr cu) pu ((Expr.var_val k _ _).mpr cv) pv).mp rfl
  let j : Str_emb A A :=
    { map := fun s => match s with | .num => f
      map_injective := fun s => by cases s; exact fun {a b} => (equal (hg a) (hg b)).mpr
      relation_iff := fun r => nomatch r
      function_eq := by
        intro o ts
        cases o with
        | zero => cases ts; exact f_zero
        | succ =>
          cases ts with | cons a ts => cases ts; exact f_succ a
        | add =>
          cases ts with | cons a ts => cases ts with | cons b ts => cases ts; exact f_bin .add add_l (fun _ _ => rfl) a b
        | mul =>
          cases ts with | cons a ts => cases ts with | cons b ts => cases ts; exact f_bin .mul mul_l (fun _ _ => rfl) a b }
  refine ⟨j,B,fun a => ?_,fun a y hy => ?_⟩
  · obtain_dep ⟨n,hn⟩ := hg a
    exact (seq n).property.2 _ hn
  · obtain ⟨i,rfl⟩ := he y
    obtain_dep ⟨n,hn⟩ := hg a
    let m := pair_l n i
    have em : (unpair_l m).2 = i := congrArg Prod.snd (unpair_pair_l n i)
    have avail : ∃ p ∈ (seq m).val, lt_l (e (unpair_l m).2) p.2 :=
      ⟨(a,f a),mono (pair_le_m n i) _ hn,by rw [em]; exact hy⟩
    obtain_dep ⟨z,hz⟩ := (steps m (seq m)).2.2 avail
    have hz' : G z (e i) := ⟨m+1,by
      change (z,e i) ∈ (step m (seq m)).val
      change (z,e (unpair_l m).2) ∈ (step m (seq m)).val at hz
      rwa [em] at hz⟩
    exact ⟨z,(equal (hg z) hz').mp rfl⟩

end YesMetaZFC.Model.Arithmetic.PA

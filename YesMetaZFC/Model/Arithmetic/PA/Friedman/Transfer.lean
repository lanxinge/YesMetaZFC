import YesMetaZFC.Model.Arithmetic.PA.Bounded.Connectives
import YesMetaZFC.Model.Arithmetic.PA.Overspill

/-! # 固定见证界的向前与回返 -/
namespace YesMetaZFC.Model.Arithmetic.PA.Friedman
open Logic FirstOrder Logic.Arithmetic Bounded FiniteClosure
set_option autoImplicit false
universe u
variable {A : Structure.{0,0,0,u} signature_m}
local_alias "s" => sort_m.num
local_alias "N" => Numeral.value_l (ℳ := A)
local_alias "Z" => zero_l A
local_alias "O" => succ_l (zero_l A)

/-- 源元组上的每个存在有界公式，在目标元组上都有低于固定界的见证。 -/
noncomputable def Tr_d (B : num_l A) (u v : List (num_l A)) : Prop :=
  ∀ p : Expr, (∃ w, p.Sat (read (w::u))) → ∃ w, lt_l w B ∧ p.Sat (read (w::v))

private noncomputable abbrev v₀ {Δ : SortContext signature_m} : T (s :: Δ) := .fvar .here
private noncomputable abbrev v₁ {Δ : SortContext signature_m} : T (s :: s :: Δ) := .fvar (.there .here)
private noncomputable abbrev v₂ {Δ : SortContext signature_m} : T (s :: s :: s :: Δ) := .fvar (.there (.there .here))
private noncomputable abbrev v₃ {Δ : SortContext signature_m} : T (s :: s :: s :: s :: Δ) := .fvar (.there (.there (.there .here)))
private noncomputable abbrev v₄ {Δ : SortContext signature_m} : T (s :: s :: s :: s :: s :: Δ) := .fvar (.there (.there (.there (.there .here))))
private noncomputable abbrev v₅ {Δ : SortContext signature_m} : T (s :: s :: s :: s :: s :: s :: Δ) := v₄.weakenFree s
private noncomputable abbrev v₆ {Δ : SortContext signature_m} : T (s :: s :: s :: s :: s :: s :: s :: Δ) := v₅.weakenFree s
private noncomputable abbrev v₇ {Δ : SortContext signature_m} : T (s :: s :: s :: s :: s :: s :: s :: s :: Δ) := v₆.weakenFree s

private noncomputable def hit_m {Δ : SortContext signature_m} (c a : T Δ) : F (s :: Δ) :=
  value_m (c.weakenFree s) (pair_m v₀ (a.weakenFree s)) (succ_m zero_m)

private theorem hit_sat {Δ : SortContext signature_m} (c a : T Δ) (η : Env A [] Δ) (w : num_l A) :
    (hit_m c a).satisfies (η.pushFree w) ↔ Eval_d (c.eval η) (pair w (a.eval η)) O := by
  simp only [hit_m,value_sat_m,pair_eval,Term.eval_weakenFree]
  rfl

private noncomputable def ex_lt {Δ : SortContext signature_m} (b : T Δ) (p : F (s :: Δ)) : F Δ :=
  (Formula.conj (lt_m v₀ (b.weakenFree s)) p).existsFreeTop s

private noncomputable def all_lt {Δ : SortContext signature_m} (b : T Δ) (p : F (s :: Δ)) : F Δ :=
  (Formula.imp (lt_m v₀ (b.weakenFree s)) p).forallFreeTop s

-- 加入候选和码索引后，槽依次为索引、候选、前缀界、候选界、见证界、两栈、已知点。
private noncomputable def prefix_m (r : Bool) : F [s,s,s,s,s,s] :=
  let u : T [s,s,s,s,s,s,s,s] := pair_m (cond r v₁ v₇) v₅
  let v : T [s,s,s,s,s,s,s,s] := pair_m (cond r v₇ v₁) v₆
  ex_lt v₁ (all_lt v₁ (Formula.imp ((hit_m v₀ u).existsFreeTop s) (ex_lt v₄ (hit_m v₀ v))))

private noncomputable def params (c B U V a : num_l A) : Env A [] [s,s,s,s,s] :=
  ((((Env.empty.pushFree a).pushFree V).pushFree U).pushFree B).pushFree c

private theorem prefix_sat (r : Bool) (k c B U V a : num_l A) :
    (prefix_m r).satisfies ((params c B U V a).pushFree k) ↔
    ∃ x, lt_l x c ∧ ∀ i, lt_l i k →
      (∃ w, Eval_d i (pair w (pair (cond r x a) U)) O) →
      ∃ w, lt_l w B ∧ Eval_d i (pair w (pair (cond r a x) V)) O := by
  cases r <;> simp only [prefix_m,ex_lt,all_lt,hit_m,Formula.satisfies_existsFreeTop,
    Formula.satisfies_forallFreeTop,Formula.satisfies,lt_sat_m,value_sat_m] <;> rfl

private theorem select_m (P : Nat → Prop) (k : Nat) : ∃ l : List Expr,
    (∀ p ∈ l, p.code < k ∧ P p.code) ∧ ∀ i < k, P i → (∃ p : Expr, p.code = i) → ∃ p ∈ l, p.code = i := by
  classical
  induction k with
  | zero => exact ⟨([] : List Expr),by simp,fun i e => (Nat.not_lt_zero i e).elim⟩
  | succ k ih =>
    obtain_dep ⟨l,hl,cover⟩ := ih
    have up p (hp : p ∈ l) := And.imp (fun e => Nat.lt_trans e (Nat.lt_succ_self k)) id (hl p hp)
    by_cases e : P k ∧ ∃ p : Expr, p.code = k
    · obtain_dep ⟨hk,p,hp⟩ := e
      refine ⟨p::l,?_,fun i hi hP hW => ?_⟩
      · intro q hq; rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨hp.symm ▸ Nat.lt_succ_self k,hp.symm ▸ hk⟩
        · exact up q hq
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
        · obtain_dep ⟨q,hq,eq⟩ := cover i lt hP hW
          exact ⟨q,List.mem_cons_of_mem _ hq,eq⟩
        · exact ⟨p,List.mem_cons_self,hp⟩
    · exact ⟨l,up,fun i hi hP hW => cover i (by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
        · exact lt
        · exact (e ⟨hP,hW⟩).elim) hP hW⟩

private noncomputable def skip : Nat → Nat
  | 0 => 0
  | 1 => 1
  | i+2 => i+3

private theorem skip_sat (p : Expr) (u : List (num_l A)) (w x b : num_l A) :
    (p.rename skip).Sat (read (w::x::b::u)) ↔ p.Sat (read (w::x::u)) := by
  change (p.rename skip).value (read (w::x::b::u)) O ↔ p.value (read (w::x::u)) O
  rw [Expr.rename_val]
  have e : read (w::x::b::u) ∘ skip = read (w::x::u) := by funext i; cases i with
    | zero => rfl
    | succ i => cases i <;> rfl
  rw [e]

private theorem collect_eval_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m) (U n : num_l A) :
    ∃ b, ∀ i, lt_l i n → (∃ w, Eval_d i (pair w U) O) →
      ∃ w, lt_l w b ∧ Eval_d i (pair w U) O := by
  let φ : F [s,s,s] := hit_m v₀ v₁
  obtain_dep ⟨b,hb⟩ := collect_m h φ (Env.empty.pushFree U) n
  refine ⟨b,fun i hi ⟨w,hw⟩ => ?_⟩
  let η : Env A [] [s,s] := (Env.empty.pushFree U).pushFree i
  obtain_dep ⟨a,ha,hφ⟩ := hb i hi ⟨w,(hit_sat v₀ v₁ η w).mpr hw⟩
  exact ⟨a,ha,(hit_sat v₀ v₁ η a).mp hφ⟩

private theorem ex_idx (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
    (i : Nat) (p : Expr) (l : List (num_l A)) :
    (Expr.ex (.var i) p).Sat (read l) ↔ ∃ x, lt_l x (read l i) ∧ p.Sat (read (x::l)) := by
  simpa only [read_cons] using Expr.ex_sat h (.var i) p ((Expr.var_val i (read l) (read l i)).mpr rfl)

private theorem all_idx (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
    (i : Nat) (p : Expr) (l : List (num_l A)) :
    ((Expr.var i).all p).Sat (read l) ↔ ∀ x, lt_l x (read l i) → p.Sat (read (x::l)) := by
  simpa only [read_cons] using Expr.all_sat h (.var i) p ((Expr.var_val i (read l) (read l i)).mpr rfl)

variable (h : Theory.Models A Logic.Arithmetic.PA.theory_m) (non : ∃ b : num_l A, ¬ Numeral.Std_d b)
include h non

private theorem spill_m (r : Bool) (c B U V a : num_l A)
    (finite : ∀ k, (prefix_m r).satisfies ((params c B U V a).pushFree (N k))) :
    ∃ x, lt_l x c ∧ ∀ i : Nat,
      (∃ w, Eval_d (N i) (pair w (pair (cond r x a) U)) O) →
      ∃ w, lt_l w B ∧ Eval_d (N i) (pair w (pair (cond r a x) V)) O := by
  obtain_dep ⟨k,hk,hs⟩ := overspill_m h (non.imp (fun _ hn i e => hn ⟨i,e⟩)) (prefix_m r) _ finite
  obtain_dep ⟨x,hx,ht⟩ := (prefix_sat r k c B U V a).mp hs
  exact ⟨x,hx,fun i => ht (N i) (Numeral.lt_nonstd_m h (fun ⟨j,e⟩ => hk j e) i)⟩

theorem start_m : ∃ B, Tr_d B ([] : List (num_l A)) [] := by
  obtain_dep ⟨k,hk⟩ := non
  obtain_dep ⟨B,hB⟩ := collect_eval_m h Z k
  refine ⟨B,fun p ⟨a,ha⟩ => ?_⟩
  obtain_dep ⟨w,hw,hp⟩ := hB (N p.code) (Numeral.lt_nonstd_m h hk p.code) ⟨a,(correct_m h p [a] O).mpr ha⟩
  exact ⟨w,hw,(correct_m h p [w] O).mp hp⟩

theorem forth_m {B : num_l A} {u v : List (num_l A)} (H : Tr_d B u v) (x : num_l A) :
    ∃ y, lt_l y B ∧ Tr_d B (x::u) (y::v) := by
  have finite (k : Nat) : (prefix_m false).satisfies ((params B B (stack u) (stack v) x).pushFree (N k)) := by
    apply (prefix_sat false (N k) _ _ _ _ _).mpr
    let P (i : Nat) := ∃ w, Eval_d (N i) (stack (w::x::u)) O
    obtain_dep ⟨l,hl,cover⟩ := select_m P k
    obtain_dep ⟨d,hd⟩ := collect_eval_m h (stack (x::u)) (N k)
    -- 见证 w 同时界住新点和有限多条要求的见证。
    let w := succ_l (add_l x d)
    let pack (p : Expr) := Expr.ex (.var 1) (p.rename skip)
    let ψ := Expr.ex (.var 0) (Expr.ands (l.map pack))
    have hx : lt_l x w := (lt_succ_m (PA.qf_models_m h)).mpr ⟨d,rfl⟩
    have hψ : ψ.Sat (read (w::u)) := by
      refine (ex_idx h 0 (Expr.ands (l.map pack)) (w::u)).mpr ⟨x,hx,(Expr.ands_sat h _ _).mpr ?_⟩
      intro q hq
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
      obtain_dep ⟨e,hp⟩ := hl p hp
      obtain_dep ⟨a,ha,hv⟩ := hd (N p.code) ((Numeral.lt_m h _ _).mpr e) hp
      have dw : lt_l d w := (lt_succ_m (PA.qf_models_m h)).mpr ⟨x,add_comm_m (PA.qf_models_m h) d x⟩
      exact (ex_idx h 1 (p.rename skip) (x::w::u)).mpr ⟨a,lt_trans_m (PA.qf_models_m h) ha dw,
        (skip_sat p u a x w).mpr ((correct_m h p (a::x::u) O).mp hv)⟩
    obtain_dep ⟨b,hb,ht⟩ := H ψ ⟨w,hψ⟩
    obtain_dep ⟨y,hy,ht⟩ := (ex_idx h 0 (Expr.ands (l.map pack)) (b::v)).mp ht
    refine ⟨y,lt_trans_m (PA.qf_models_m h) hy hb,fun i hi hp => ?_⟩
    obtain ⟨j,rfl⟩ := (Numeral.lt_value_m h k).mp hi
    obtain_dep ⟨a,ha⟩ := hp
    obtain_dep ⟨p,hp,ep⟩ := cover j.val j.isLt ⟨a,ha⟩ (code_m h j.val _ _ ha)
    have hv := (Expr.ands_sat h (l.map pack) (read (y::b::v))).mp ht (pack p) (List.mem_map.mpr ⟨p,hp,rfl⟩)
    obtain_dep ⟨t,htp,ht⟩ := (ex_idx h 1 (p.rename skip) (y::b::v)).mp hv
    refine ⟨t,lt_trans_m (PA.qf_models_m h) htp hb,?_⟩
    rw [← ep]
    exact (correct_m h p (t::y::v) O).mpr ((skip_sat p v t y b).mp ht)
  obtain_dep ⟨y,hy,hs⟩ := spill_m h non false B B (stack u) (stack v) x finite
  refine ⟨y,hy,fun p ⟨w,hw⟩ => ?_⟩
  obtain_dep ⟨z,hz,ht⟩ := hs p.code ⟨w,(correct_m h p (w::x::u) O).mpr hw⟩
  exact ⟨z,hz,(correct_m h p (z::y::v) O).mp ht⟩

theorem back_m {B : num_l A} {u v : List (num_l A)} (H : Tr_d B u v)
    (j : Nat) (y : num_l A) (hy : lt_l y (read v j)) : ∃ x, lt_l x (read u j) ∧ Tr_d B (x::u) (y::v) := by
  classical
  have finite (k : Nat) : (prefix_m true).satisfies ((params (read u j) B (stack u) (stack v) y).pushFree (N k)) := by
    apply (prefix_sat true (N k) _ _ _ _ _).mpr
    let P (i : Nat) := ¬ ∃ w, lt_l w B ∧ Eval_d (N i) (stack (w::y::v)) O
    obtain_dep ⟨l,hl,cover⟩ := select_m P k
    let q := Expr.ors l
    -- 若每个源候选都失败，析取式为每个候选记下一条证据；内部收集统一界住这些证据的见证。
    apply Classical.byContradiction
    intro no
    have wit (x : num_l A) (hx : lt_l x (read u j)) : ∃ w, q.Sat (read (w::x::u)) := by
      apply Classical.byContradiction
      intro nw
      apply no
      refine ⟨x,hx,fun i hi hp => Classical.byContradiction fun np => ?_⟩
      obtain ⟨a,rfl⟩ := (Numeral.lt_value_m h k).mp hi
      obtain_dep ⟨w,hw⟩ := hp
      obtain_dep ⟨p,hp,ep⟩ := cover a.val a.isLt np (code_m h a.val _ _ hw)
      exact nw ⟨w,(Expr.ors_sat h l (read (w::x::u))).mpr
        ⟨p,hp,(correct_m h p (w::x::u) O).mp (ep.symm ▸ hw)⟩⟩
    let φ : F [s,s,s] := hit_m (numeral_m q.code) (pair_m v₀ v₁)
    have sat (x w : num_l A) : φ.satisfies (((Env.empty.pushFree (stack u)).pushFree x).pushFree w) ↔
        Eval_d (N q.code) (stack (w::x::u)) O := by
      simp only [φ,hit_sat,Numeral.eval_m]
      rfl
    obtain_dep ⟨b,hb⟩ := collect_m h φ (Env.empty.pushFree (stack u)) (read u j)
    let ψ := Expr.all (.var (j+1)) (.ex (.var 1) (q.rename skip))
    have hψ : ψ.Sat (read (b::u)) := (all_idx h (j+1) (.ex (.var 1) (q.rename skip)) (b::u)).mpr (by
      intro x hx
      obtain_dep ⟨w,hw,hv⟩ := hb x hx (by
        obtain_dep ⟨w,hw⟩ := wit x hx
        exact ⟨w,(sat x w).mpr ((correct_m h q (w::x::u) O).mpr hw)⟩)
      exact (ex_idx h 1 (q.rename skip) (x::b::u)).mpr ⟨w,hw,
        (skip_sat q u w x b).mpr ((correct_m h q (w::x::u) O).mp ((sat x w).mp hv))⟩)
    obtain_dep ⟨d,hd,ht⟩ := H ψ ⟨b,hψ⟩
    have hq := (all_idx h (j+1) (.ex (.var 1) (q.rename skip)) (d::v)).mp ht y hy
    obtain_dep ⟨w,hw,ht⟩ := (ex_idx h 1 (q.rename skip) (y::d::v)).mp hq
    obtain_dep ⟨p,hp,ht⟩ := (Expr.ors_sat h l (read (w::y::v))).mp ((skip_sat q v w y d).mp ht)
    exact (hl p hp).2 ⟨w,lt_trans_m (PA.qf_models_m h) hw hd,(correct_m h p (w::y::v) O).mpr ht⟩
  obtain_dep ⟨x,hx,hs⟩ := spill_m h non true (read u j) B (stack u) (stack v) y finite
  refine ⟨x,hx,fun p ⟨w,hw⟩ => ?_⟩
  obtain_dep ⟨z,hz,ht⟩ := hs p.code ⟨w,(correct_m h p (w::x::u) O).mpr hw⟩
  exact ⟨z,hz,(correct_m h p (z::y::v) O).mp ht⟩

end YesMetaZFC.Model.Arithmetic.PA.Friedman

import YesMetaZFC.Model.SetTheory.Relations.CollectCode

/-! # 原关系公式到数字查询的编译 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u

/-- 真值标签的二元核对方式。 -/
inductive Nr_op where
  | conj | disj | imp | iff

noncomputable def Nr_op.denote : Nr_op → Prop → Prop → Prop
  | .conj, p, q => p ∧ q
  | .disj, p, q => p ∨ q
  | .imp, p, q => p → q
  | .iff, p, q => p ↔ q

/-- 固定元数的查询公式。量词只扩展一个数字坐标。 -/
inductive Nr_formula : Nat → Type where
  | bot {n} : Nr_formula n
  | dom {n} (i : Fin n) : Nr_formula n
  | edge {n} (i j : Fin n) : Nr_formula n
  | neg {n} (φ : Nr_formula n) : Nr_formula n
  | bin {n} (b : Nr_op) (φ ψ : Nr_formula n) : Nr_formula n
  | ex {n} (φ : Nr_formula (n + 1)) : Nr_formula n

noncomputable def Nr_formula.all {n} (φ : Nr_formula (n + 1)) : Nr_formula n :=
  .neg (.ex (.neg φ))

noncomputable def Nr_formula.denote {V : Type u} (W D : V → Prop) (R : V → V → Prop) :
    {n : Nat} → Nr_formula n → (Fin n → V) → Prop
  | _, .bot, _ => False
  | _, .dom i, e => D (e i)
  | _, .edge i j, e => R (e i) (e j)
  | _, .neg φ, e => ¬ φ.denote W D R e
  | _, .bin b φ ψ, e => b.denote (φ.denote W D R e) (ψ.denote W D R e)
  | _, .ex φ, e => ∃ x, W x ∧ φ.denote W D R (Fin.cases x e)

theorem Nr_formula.all_denote_l {V : Type u} (W D : V → Prop) (R : V → V → Prop) {n}
    (φ : Nr_formula (n + 1)) (e : Fin n → V) :
    φ.all.denote W D R e ↔ ∀ x, W x → φ.denote W D R (Fin.cases x e) := by
  classical
  exact ⟨fun h x hx => Classical.byContradiction (fun hn => h ⟨x,hx,hn⟩),fun h ⟨x,hx,hn⟩ => hn (h x hx)⟩

/-- 值域外的图项不参与数字公式的任何读值。 -/
theorem Nr_formula.denote_congr_l {V : Type u} {W D D' : V → Prop} {R R' : V → V → Prop}
    (d : ∀ x, W x → (D x ↔ D' x)) (r : ∀ x y, W x → W y → (R x y ↔ R' x y))
    {n} (φ : Nr_formula n) (e : Fin n → V) (he : ∀ i, W (e i)) :
    φ.denote W D R e ↔ φ.denote W D' R' e := by
  induction φ with
  | bot => exact Iff.rfl
  | dom i => exact d _ (he i)
  | edge i j => exact r _ _ (he i) (he j)
  | neg φ ih => exact not_congr (ih e he)
  | bin b φ ψ ih jh =>
    change b.denote (φ.denote W D R e) (ψ.denote W D R e) ↔ _
    rw [propext (ih e he),propext (jh e he)]
    exact Iff.rfl
  | ex φ ih =>
    exact exists_congr fun x => and_congr_right fun hx => ih (Fin.cases x e) (Fin.cases hx he)

private noncomputable def nr_index_m {n} (t : Term n) (hc : t.freeSupport = []) : Fin n :=
  match t with
  | .bound i => i
  | .free _ => False.elim (by simp at hc)

private theorem nr_index_eval_l {M : Structure.{u}} {n} (e : Fin n → M.Domain)
    (D : M.Domain) (t : Term n) (hc : t.freeSupport = []) :
    e (nr_index_m t hc) = t.eval (⟨e,fun _ => D⟩ : Env M n) := by
  cases t with
  | bound _ => rfl
  | free _ => simp at hc

/-- 原成员原子成为一次边查询。外延等号及子集展开为对数字载体的前驱比较。 -/
noncomputable def nr_compile_m : {n : Nat} → (φ : Formula 1 n) → φ.FreeClosed → Nr_formula n
  | _, .falsum, _ => .bot
  | _, .truth, _ => .neg .bot
  | _, .mem a b, hc => .edge (nr_index_m a hc.1) (nr_index_m b hc.2)
  | _, .atom .extensionalEq _ v, hc =>
      .all (.bin .imp (.dom 0)
        (.bin .iff (.edge 0 (nr_index_m (v 0) (hc 0)).succ)
          (.edge 0 (nr_index_m (v 1) (hc 1)).succ)))
  | _, .atom .subset _ v, hc =>
      .all (.bin .imp (.dom 0)
        (.bin .imp (.edge 0 (nr_index_m (v 0) (hc 0)).succ)
          (.edge 0 (nr_index_m (v 1) (hc 1)).succ)))
  | _, .neg φ, hc => .neg (nr_compile_m φ hc)
  | _, .conj φ ψ, hc => .bin .conj (nr_compile_m φ hc.1) (nr_compile_m ψ hc.2)
  | _, .disj φ ψ, hc => .bin .disj (nr_compile_m φ hc.1) (nr_compile_m ψ hc.2)
  | _, .imp φ ψ, hc => .bin .imp (nr_compile_m φ hc.1) (nr_compile_m ψ hc.2)
  | _, .iff φ ψ, hc => .bin .iff (nr_compile_m φ hc.1) (nr_compile_m ψ hc.2)
  | _, .existsE φ, hc => .ex (.bin .conj (.dom 0) (nr_compile_m φ hc))
  | _, .forallE φ, hc => .all (.bin .imp (.dom 0) (nr_compile_m φ hc))

/-- 数字量词遍历原 ω 的全部成员，由载体位过滤。 -/
theorem nr_compile_sat_l {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)
    {ω D R : M.Domain} (sub : M.MemberSubset D ω)
    {n} (φ : Formula 1 n) (hc : φ.FreeClosed) (e : Fin n → M.Domain) :
    (nr_compile_m φ hc).denote (fun x => M.mem x ω) (fun x => M.mem x D)
      (fun x y => M.PairMember I x y R) e ↔ Rr_denote_d I D R φ e := by
  have ex {P : M.Domain → Prop} :
      (∃ x, M.mem x ω ∧ M.mem x D ∧ P x) ↔ ∃ x, M.mem x D ∧ P x :=
    ⟨fun ⟨x,_,h,xp⟩ => ⟨x,h,xp⟩,fun ⟨x,h,xp⟩ => ⟨x,sub x h,h,xp⟩⟩
  have all {P : M.Domain → Prop} :
      (∀ x, M.mem x ω → M.mem x D → P x) ↔ ∀ x, M.mem x D → P x :=
    ⟨fun h x hx => h x (sub x hx) hx,fun h x _ => h x⟩
  induction φ with
  | falsum => exact Iff.rfl
  | truth => exact ⟨fun _ => trivial,fun _ h => h⟩
  | mem a b =>
    simp only [nr_compile_m,Nr_formula.denote,Rr_denote_d]
    rw [nr_index_eval_l e D a hc.1,nr_index_eval_l e D b hc.2]
  | atom a h v =>
    cases a <;> simp only [nr_compile_m,Nr_formula.all_denote_l,Nr_formula.denote,Nr_op.denote,
      Fin.cases_zero,Fin.cases_succ,Rr_denote_d]
    · rw [nr_index_eval_l e D (v 0) (hc 0),nr_index_eval_l e D (v 1) (hc 1)]
      exact ⟨fun h x hx => h x (sub x hx) hx,fun h x _ => h x⟩
    · rw [nr_index_eval_l e D (v 0) (hc 0),nr_index_eval_l e D (v 1) (hc 1)]
      exact ⟨fun h x hx => h x (sub x hx) hx,fun h x _ => h x⟩
  | neg φ ih => exact not_congr (ih hc e)
  | conj φ ψ ih jh => exact and_congr (ih hc.1 e) (jh hc.2 e)
  | disj φ ψ ih jh => exact or_congr (ih hc.1 e) (jh hc.2 e)
  | imp φ ψ ih jh => exact imp_congr (ih hc.1 e) (jh hc.2 e)
  | iff φ ψ ih jh => exact iff_congr (ih hc.1 e) (jh hc.2 e)
  | existsE φ ih =>
    simp only [nr_compile_m,Nr_formula.denote,Nr_op.denote,Fin.cases_zero,Rr_denote_d]
    exact (exists_congr fun x => and_congr_right fun _ => and_congr_right fun _ => ih hc (Fin.cases x e)).trans ex
  | forallE φ ih =>
    simp only [nr_compile_m,Nr_formula.all_denote_l,Nr_formula.denote,Nr_op.denote,Fin.cases_zero,Rr_denote_d]
    exact (forall_congr' fun x => imp_congr_right fun _ => imp_congr_right fun _ => ih hc (Fin.cases x e)).trans all

end YesMetaZFC.SetTheory.Internal

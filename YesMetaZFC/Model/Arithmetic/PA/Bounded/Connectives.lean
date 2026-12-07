import YesMetaZFC.Model.Arithmetic.PA.Bounded

/-! # 有界表达式的变元重命名与逻辑联结词 -/
namespace YesMetaZFC.Model.Arithmetic.PA.Bounded
open Logic FirstOrder Logic.Arithmetic
set_option autoImplicit false
universe u
variable {A : Structure.{0,0,0,u} signature_m}
local_alias "Z" => zero_l A
local_alias "O" => succ_l (zero_l A)

private noncomputable def lift (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => f i+1

noncomputable def Expr.rename (f : Nat → Nat) : Expr → Expr
  | .zero => .zero
  | .head => .var (f 0)
  | .shift p => p.rename (fun i => f (i+1))
  | .succ p => .succ (p.rename f)
  | .bin o p q => .bin o (p.rename f) (q.rename f)
  | .ex b p => .ex (b.rename f) (p.rename (lift f))

theorem Expr.rename_val (p : Expr) (f : Nat → Nat) (ρ : Nat → num_l A) (y : num_l A) :
    (p.rename f).value ρ y ↔ p.value (ρ ∘ f) y := by
  induction p generalizing f ρ y with
  | zero => rfl
  | head => exact Expr.var_val _ _ _
  | shift p ih => exact ih _ _ _
  | succ p ih => simp only [Expr.rename,Expr.value,ih]
  | bin o p q hp hq => simp only [Expr.rename,Expr.value,hp,hq]
  | ex b p hb hp =>
    simp only [Expr.rename,Expr.value,hb,hp]
    have eq (x : num_l A) : push ρ x ∘ lift f = push (ρ ∘ f) x := by
      funext i; cases i <;> rfl
    simp only [eq]

noncomputable abbrev Expr.Sat (p : Expr) (ρ : Nat → num_l A) : Prop := p.value ρ O

noncomputable def Expr.not (p : Expr) : Expr := .bin .eq (.bin .eq p (.succ .zero)) .zero
noncomputable def Expr.all (b p : Expr) : Expr := (Expr.ex b p.not).not
noncomputable def Expr.ands : List Expr → Expr := List.foldr (.bin .and) (.succ .zero)
noncomputable def Expr.ors : List Expr → Expr := List.foldr (.bin .or) .zero

variable (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
include h
private theorem nz : O ≠ Z := Q.nonzero_m (q_models_m h) Z

theorem Expr.eq_sat {x y : Expr} {a b : num_l A} {ρ : Nat → num_l A}
    (ha : x.value ρ a) (hb : y.value ρ b) : (.bin .eq x y : Expr).Sat ρ ↔ a=b := by
  constructor
  · rintro ⟨u,v,hu,hv,⟨e,_⟩|⟨_,e⟩⟩
    · exact (x.unique ρ ha hu).trans (e.trans (y.unique ρ hv hb))
    · exact (nz h e).elim
  · exact fun e => ⟨a,b,ha,hb,.inl ⟨e,rfl⟩⟩

theorem Expr.not_sat (p : Expr) (ρ : Nat → num_l A) : p.not.Sat ρ ↔ ¬ p.Sat ρ := by
  classical
  obtain_dep ⟨x,hx⟩ := p.total ρ
  let q := Expr.bin .eq p (.succ .zero)
  have hz : Expr.zero.value ρ Z := rfl
  change (Expr.bin .eq q .zero).Sat ρ ↔ ¬ p.Sat ρ
  by_cases e : x = O
  · have hv : q.value ρ O := ⟨x,O,hx,⟨Z,rfl,rfl⟩,.inl ⟨e,rfl⟩⟩
    have hp : p.Sat ρ := by change p.value ρ O; rwa [← e]
    simp only [Expr.eq_sat h hv hz,nz h,hp,not_true_eq_false]
  · have hv : q.value ρ Z := ⟨x,O,hx,⟨Z,rfl,rfl⟩,.inr ⟨e,rfl⟩⟩
    have np : ¬ p.Sat ρ := fun hp => e (p.unique ρ hx hp)
    simp [Expr.eq_sat h hv hz,np]

theorem Expr.ex_sat (b p : Expr) {n : num_l A} {ρ : Nat → num_l A} (hb : b.value ρ n) :
    (.ex b p : Expr).Sat ρ ↔ ∃ x, lt_l x n ∧ p.Sat (push ρ x) := by
  constructor
  · rintro ⟨k,hk,⟨e,_⟩|⟨_,e⟩⟩
    · exact b.unique ρ hk hb ▸ e
    · exact (nz h e).elim
  · exact fun e => ⟨n,hb,.inl ⟨e,rfl⟩⟩

theorem Expr.all_sat (b p : Expr) {n : num_l A} {ρ : Nat → num_l A} (hb : b.value ρ n) :
    (b.all p).Sat ρ ↔ ∀ x, lt_l x n → p.Sat (push ρ x) := by
  classical
  simp [Expr.all,Expr.not_sat h,Expr.ex_sat h b p.not hb,not_and]

private theorem and_sat (p q : Expr) (ρ : Nat → num_l A) :
    (.bin .and p q : Expr).Sat ρ ↔ p.Sat ρ ∧ q.Sat ρ := by
  refine ⟨?_,fun ⟨hp,hq⟩ => ⟨O,O,hp,hq,.inl ⟨⟨rfl,rfl⟩,rfl⟩⟩⟩
  rintro ⟨x,y,hx,hy,⟨⟨rfl,rfl⟩,_⟩|⟨_,e⟩⟩
  · exact ⟨hx,hy⟩
  · exact (nz h e).elim

private theorem or_sat (p q : Expr) (ρ : Nat → num_l A) :
    (.bin .or p q : Expr).Sat ρ ↔ p.Sat ρ ∨ q.Sat ρ := by
  constructor
  · rintro ⟨x,y,hx,hy,⟨rfl|rfl,_⟩|⟨_,e⟩⟩
    · exact .inl hx
    · exact .inr hy
    · exact (nz h e).elim
  · rintro (hp|hq)
    · obtain_dep ⟨y,hy⟩ := q.total ρ
      exact ⟨O,y,hp,hy,.inl ⟨.inl rfl,rfl⟩⟩
    · obtain_dep ⟨x,hx⟩ := p.total ρ
      exact ⟨x,O,hx,hq,.inl ⟨.inr rfl,rfl⟩⟩

theorem Expr.ands_sat (l : List Expr) (ρ : Nat → num_l A) :
    (Expr.ands l).Sat ρ ↔ ∀ p ∈ l, p.Sat ρ := by
  induction l with
  | nil => simp [Expr.ands,Expr.value]
  | cons p l ih =>
    change (.bin .and p (Expr.ands l) : Expr).Sat ρ ↔ _
    simp only [and_sat h,ih,List.forall_mem_cons]

theorem Expr.ors_sat (l : List Expr) (ρ : Nat → num_l A) :
    (Expr.ors l).Sat ρ ↔ ∃ p ∈ l, p.Sat ρ := by
  induction l with
  | nil => simp [Expr.ors,Expr.value,nz h]
  | cons p l ih =>
    change (.bin .or p (Expr.ors l) : Expr).Sat ρ ↔ _
    rw [or_sat h,ih]
    constructor
    · rintro (hp|⟨q,hq,ht⟩)
      · exact ⟨p,List.mem_cons_self,hp⟩
      · exact ⟨q,List.mem_cons_of_mem _ hq,ht⟩
    · rintro ⟨q,hq,ht⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact .inl ht
      · exact .inr ⟨q,hq,ht⟩

end YesMetaZFC.Model.Arithmetic.PA.Bounded

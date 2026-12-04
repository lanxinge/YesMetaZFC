import YesMetaZFC.Model.Arithmetic.PA.FiniteClosure.Formula
import YesMetaZFC.Model.Arithmetic.PA.FiniteClosure.Pair

/-! # 由实际内部有限证书给出的局部计算闭包 -/
namespace YesMetaZFC.Model.Arithmetic.PA.FiniteClosure
open Logic FirstOrder Logic.Arithmetic
set_option autoImplicit false
universe u
local notation "s" => sort_m.num
variable {A : Structure.{0,0,0,u} signature_m}

private abbrev v₀ {Δ : SortContext signature_m} : T (s :: Δ) := .fvar .here
private abbrev v₁ {Δ : SortContext signature_m} : T (s :: s :: Δ) := .fvar (.there .here)
private abbrev v₂ {Δ : SortContext signature_m} : T (s :: s :: s :: Δ) := .fvar (.there (.there .here))
private abbrev v₃ {Δ : SortContext signature_m} : T (s :: s :: s :: s :: Δ) := .fvar (.there (.there (.there .here)))
private abbrev v₄ {Δ : SortContext signature_m} : T (s :: s :: s :: s :: s :: Δ) := .fvar (.there (.there (.there (.there .here))))

private def keep : VariableRenaming [s] [s,s] := fun {_} v => by
  cases v with | here => exact .here | there v => cases v

private def point (x : num_l A) : Env A [] [s] := Env.empty.pushFree x

private def mem_m : F [s,s] :=
  let ψ : F [s,s,s,s,s] := .conj (.equal v₄ (pair_m v₂ (pair_m v₁ v₀)))
    (.conj (lt_m v₃ v₀) (Logic.Arithmetic.Beta.graph_m v₂ v₁ v₃ (succ_m zero_m)))
  (((ψ.existsFreeTop s).existsFreeTop s).existsFreeTop s)

private def mem (t x : num_l A) : Prop :=
  ∃ b c d : num_l A, t = pair b (pair c d) ∧ lt_l x d ∧ Beta.graph_l b c x (succ_l (zero_l A))

private theorem mem_sat (t x : num_l A) : Rule.read mem_m t x ↔ mem t x := by
  simp only [Rule.read, mem_m, Formula.satisfies_existsFreeTop, Formula.satisfies,
    lt_sat_m, Beta.graph_sat_m, pair_eval]
  rfl

private def valid_m (r : Rule [s]) : F [s] :=
  (Formula.imp (app₂ mem_m v₀ v₁) (r.form mem_m keep v₁)).forallFreeTop s

private theorem valid_sat (r : Rule [s]) (t : num_l A) : (valid_m r).satisfies (point t) ↔
    ∀ x, mem t x → r.sat (mem t) (point x) := by
  simp only [valid_m, Formula.satisfies_forallFreeTop, Formula.satisfies, app₂_sat, Rule.form_sat]
  have e : Rule.read mem_m t = mem t := funext fun x => propext (mem_sat t x)
  rw [← e]
  refine forall_congr' (fun x => ?_)
  have eq : ((point t).pushFree x).pullbackRenaming (.map VariableRenaming.id keep) = point x := by
    apply Env.ext
    · intro _ v; cases v
    · intro _ v; cases v with | here => rfl | there v => cases v
  exact imp_congr Iff.rfl (Iff.of_eq (congrArg (r.sat (Rule.read mem_m t)) eq))

def eval_m (r : Rule [s]) : F [s] :=
  (Formula.conj (app₁ (valid_m r) v₀) (app₂ mem_m v₁ v₀)).existsFreeTop s

def Eval (r : Rule [s]) (x : num_l A) : Prop := (eval_m r).satisfies (point x)

private theorem eval_sat (r : Rule [s]) (x : num_l A) : Eval r x ↔
    ∃ t, (valid_m r).satisfies (point t) ∧ mem t x := by
  simp only [Eval, eval_m, Formula.satisfies_existsFreeTop, Formula.satisfies, app₁_sat, app₂_sat]
  exact exists_congr (fun t => and_congr Iff.rfl (mem_sat t x))

private def union_m (r : Rule [s]) : F [s,s] :=
  (Formula.conj (lt_m v₀ v₂) (.conj (app₁ (valid_m r) v₀) (app₂ mem_m v₁ v₀))).existsFreeTop s

private theorem union_sat (r : Rule [s]) (b x : num_l A) : Rule.read (union_m r) b x ↔
    ∃ t, lt_l t b ∧ (valid_m r).satisfies (point t) ∧ mem t x := by
  simp only [Rule.read, union_m, Formula.satisfies_existsFreeTop, Formula.satisfies, lt_sat_m, app₁_sat, app₂_sat]
  exact exists_congr (fun t => and_congr Iff.rfl (and_congr Iff.rfl (mem_sat t x)))

private theorem mem_pack (h : Theory.Models A Logic.Arithmetic.PA.theory_m) (b c d x : num_l A) :
    mem (pair b (pair c d)) x ↔ lt_l x d ∧ Beta.graph_l b c x (succ_l (zero_l A)) := by
  constructor
  · rintro ⟨a,k,l,e,hx,hβ⟩
    obtain ⟨be,ke⟩ := pair_inj h e
    obtain ⟨ce,de⟩ := pair_inj h ke
    exact ⟨de.symm ▸ hx, be.symm ▸ (ce.symm ▸ hβ)⟩
  · rintro ⟨hx,hβ⟩
    exact ⟨b,c,d,rfl,hx,hβ⟩

/-- 可行的局部规则与真正存在内部证书等价。有界全称所需的子证书统一收集后取并。 -/
theorem eval_iff (h : Theory.Models A Logic.Arithmetic.PA.theory_m) (r : Rule [s]) (x : num_l A) :
    Eval r x ↔ r.sat (Eval r) (point x) := by
  constructor
  · intro hx
    obtain ⟨t, ht, hm⟩ := (eval_sat r x).mp hx
    apply r.mono (fun y hy => (eval_sat r y).mpr ⟨t,ht,hy⟩)
    exact (valid_sat r t).mp ht x hm
  · intro hx
    have emb (y : num_l A) (hy : Eval r y) : ∃ b, Rule.read (union_m r) b y := by
      obtain ⟨t,ht,hm⟩ := (eval_sat r y).mp hy
      exact ⟨succ_l t,(union_sat r _ _).mpr ⟨t,(lt_succ_m (PA.qf_models_m h)).mpr (le_refl_m (PA.q_models_m h) _),ht,hm⟩⟩
    have up ⦃b c : num_l A⦄ (e : le_l b c) (y : num_l A) (hy : Rule.read (union_m r) b y) :
        Rule.read (union_m r) c y := by
      obtain ⟨t,ht,hv,hm⟩ := (union_sat r b y).mp hy
      exact (union_sat r c y).mpr ⟨t,lt_le_trans_m (PA.qf_models_m h) ht e,hv,hm⟩
    obtain ⟨b,hb⟩ := r.support h (union_m r) (@up) (point x) (r.mono (fun y hy => emb y hy) _ hx)
    let d := succ_l (add_l b x)
    let ϕ : F [s,s,s] := .disj (.equal v₀ v₁) (app₂ (union_m r) v₀ v₂)
    have sat (y : num_l A) : ϕ.satisfies (((Env.empty.pushFree b).pushFree x).pushFree y) ↔
        y = x ∨ Rule.read (union_m r) b y := by
      simp only [ϕ, Formula.satisfies, app₂_sat]; rfl
    obtain ⟨a,c,hac⟩ := Beta.characteristic_m h ϕ ((Env.empty.pushFree b).pushFree x) d
    let t := pair a (pair c d)
    have bound (y : num_l A) (hy : y = x ∨ Rule.read (union_m r) b y) : lt_l y d := by
      rcases hy with e | hy
      · rw [e]
        exact (lt_succ_m (PA.qf_models_m h)).mpr ⟨b,add_comm_m (PA.qf_models_m h) x b⟩
      · obtain ⟨v,hv,_,a,c,k,eq,hy,_⟩ := (union_sat r b y).mp hy
        have kk := le_trans_m (PA.qf_models_m h) (pair_right h c k) (pair_right h a (pair c k))
        exact lt_trans_m (PA.qf_models_m h) (lt_le_trans_m (PA.qf_models_m h) hy (eq.symm ▸ kk))
          (lt_trans_m (PA.qf_models_m h) hv ((lt_succ_m (PA.qf_models_m h)).mpr ⟨x,rfl⟩))
    have mem_t (y : num_l A) : mem t y ↔ y = x ∨ Rule.read (union_m r) b y := by
      rw [show t = pair a (pair c d) from rfl, mem_pack h]
      exact ⟨fun ⟨e,hy⟩ => (sat y).mp ((hac y e).mp hy), fun hy =>
        ⟨bound y hy, (hac y (bound y hy)).mpr ((sat y).mpr hy)⟩⟩
    refine (eval_sat r x).mpr ⟨t,(valid_sat r t).mpr ?_,(mem_t x).mpr (.inl rfl)⟩
    intro y hy
    have inc (z : num_l A) (hz : Rule.read (union_m r) b z) := (mem_t z).mpr (.inr hz)
    rcases (mem_t y).mp hy with rfl | hy
    · exact r.mono inc _ hb
    · obtain ⟨v,hv,hvalid,hm⟩ := (union_sat r b y).mp hy
      exact r.mono (fun z hz => inc z ((union_sat r b z).mpr ⟨v,hv,hvalid,hz⟩)) _
        ((valid_sat r v).mp hvalid y hm)

end YesMetaZFC.Model.Arithmetic.PA.FiniteClosure

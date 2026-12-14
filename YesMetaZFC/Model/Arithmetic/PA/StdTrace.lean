import YesMetaZFC.Model.Arithmetic.PA.Overspill

/-! # 从标准有限编码到整个标准迹 -/
namespace YesMetaZFC.Model.Arithmetic.PA.StdTrace
open Logic FirstOrder Logic.Arithmetic
set_option autoImplicit false
universe u
variable {A : Structure.{0,0,0,u} signature_m}
local_alias "N" => Numeral.value_l (ℳ := A)

/-- 读回公式的首槽是索引，次槽是编码。 -/
noncomputable def read_d (β : OpenFormula signature_m [.num,.num]) (i a : num_l A) : Prop :=
  β.satisfies ((Env.empty.pushFree a).pushFree i)

/-- 若读回公式能实现每个标准有限模式，则它能用一个数记录任何带参数公式的标准迹。 -/
theoremₛ code_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m)
    (non : ∃ b : num_l A, ¬ Numeral.Std_d b) (β : OpenFormula signature_m [.num,.num])
    (finite : ∀ (P : Nat → Prop) n, ∃ a : num_l A, ∀ i < n, read_d β (N i) a ↔ P i)
    {Δ : SortContext signature_m} (φ : OpenFormula signature_m (.num :: Δ)) (ρ : Env A [] Δ) :
    ∃ a : num_l A, ∀ i, read_d β (N i) a ↔ φ.satisfies (ρ.pushFree (N i)) := by
  let r : VariableRenaming Δ (.num :: .num :: Δ) := fun x => .there (.there x)
  let s : VariableRenaming ([] : SortContext signature_m) (.num :: Δ) := fun x => nomatch x
  let φ' := φ.renameFree (VariableRenaming.lift r)
  let β' := β.renameFree (VariableRenaming.lift (VariableRenaming.lift s))
  -- 自由变量依次为索引、编码、前缀界以及原公式的参数。
  let ψ := Formula.imp (lt_m (.fvar .here) (.fvar (.there (.there .here)))) (.iff β' φ')
  let θ : OpenFormula signature_m (.num :: Δ) := (ψ.forallFreeTop sort_m.num).existsFreeTop sort_m.num
  have read (b a x : num_l A) : β'.satisfies (((ρ.pushFree b).pushFree a).pushFree x) ↔ read_d β x a := by
    unfold β' Formula.renameFree read_d
    rw [Formula.satisfies_rename]
    apply Iff.of_eq
    apply congrArg (fun η => β.satisfies η)
    apply Env.ext
    · intro s v; cases v
    · intro s v
      cases v with
      | here => rfl
      | there v => cases v with | here => rfl | there v => cases v
  have ins (b a x : num_l A) : φ'.satisfies (((ρ.pushFree b).pushFree a).pushFree x) ↔
      φ.satisfies (ρ.pushFree x) := by
    unfold φ' Formula.renameFree
    rw [Formula.satisfies_rename]
    apply Iff.of_eq
    apply congrArg (fun η => φ.satisfies η)
    apply Env.ext
    · intro s v; cases v
    · intro s v; cases v <;> rfl
  have sat (b : num_l A) : θ.satisfies (ρ.pushFree b) ↔ ∃ a : num_l A, ∀ x : num_l A, lt_l x b →
      (read_d β x a ↔ φ.satisfies (ρ.pushFree x)) := by
    simp only [θ, ψ, Formula.satisfies_existsFreeTop, Formula.satisfies_forallFreeTop,
      Formula.satisfies, lt_sat_m, Term.eval, read, ins]
    rfl
  have std (n : Nat) : θ.satisfies (ρ.pushFree (N n)) := by
    obtain_dep ⟨a, ha⟩ := finite (fun i => φ.satisfies (ρ.pushFree (N i))) n
    apply (sat (N n)).mpr
    refine ⟨a, fun x hx => ?_⟩
    obtain_dep ⟨j,e⟩ := (Numeral.lt_value_m h n).mp hx
    rw [e]
    exact ha j.val j.isLt
  obtain_dep ⟨b, nb, ht⟩ := overspill_m h (non.imp (fun _ hn i e => hn ⟨i,e⟩)) θ ρ std
  obtain_dep ⟨a,ha⟩ := (sat b).mp ht
  exact ⟨a, fun i => ha (N i) (Numeral.lt_nonstd_m h (fun ⟨j,e⟩ => nb j e) i)⟩

end YesMetaZFC.Model.Arithmetic.PA.StdTrace

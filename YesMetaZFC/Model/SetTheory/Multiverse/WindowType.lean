import YesMetaZFC.Model.SetTheory.ProjectEmbedding
import YesMetaZFC.SetTheory.Definitional.Project.ClosedEnv
import YesMetaZFC.Model.SetTheory.Multiverse.WindowPower

/-! # 同一个内部有界变动类上，一阶型的一致性随初等嵌入转移 -/
namespace YesMetaZFC.SetTheory.Multiverse.SparseTrace
open Definitional.Project Internal InnerModel
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} {n : Nat}

set_predicate Variant_d / variant_m (ω d X Y) in M :=
  ⟪Y ⊆ ω ∧ (∀ i ∈ d, i ∈ X ↔ i ∈ Y) ∧ ∃ m ∈ ω, ∀ i ∈ ω, ¬ (i ∈ X ↔ i ∈ Y) → i ∈ m⟫

noncomputable def row_l (a : Fin n → M.Domain) (X : M.Domain) : Env M (n+1) :=
  (⟨a,fun _ => X⟩ : Env M n).push X

defₛ Uniform_l (M : Structure.{u}) (ω d X : M.Domain) (a : Fin n → M.Domain) : Prop :=
  ∀ Y, Variant_d ω d X Y → ∀ φ : Formula 1 (n+1), φ.FreeClosed →
    (Formula.satisfies (row_l a Y) φ ↔ Formula.satisfies (row_l a X) φ)

private def slot_l (t : Term (n+4)) (i : Fin (n+1)) : Term (n+4) :=
  fin_cases t (fun j => .bound j.succ.succ.succ.succ) i

private noncomputable def book_m (φ : Formula 1 (n+1)) : Formula 1 (n+3) :=
  .forallE (.imp (variant_m (.bound 3) (.bound 2) (.bound 1) .newest)
    (.iff (φ.bind (slot_l .newest)) (φ.bind (slot_l (.bound 1)))))

private theorem book_closed_l {φ : Formula 1 (n+1)} (fc : φ.FreeClosed) :
    (book_m φ).FreeClosed := by
  have c (t : Term (n+4)) (ct : t.freeSupport = []) : (φ.bind (slot_l t)).FreeClosed := by
    apply (Definitional.Formula.freeClosed_bind_iff_of_closed _ ?_ _).mpr fc
    intro i
    exact Fin.cases ct (fun _ => rfl) i
  exact ⟨variant_m_freeClosed _ _ _ _ rfl rfl rfl rfl,c _ rfl,c _ rfl⟩

private noncomputable def context_l (a : Fin n → M.Domain) (ω d X : M.Domain) : Env M (n+3) :=
  (((⟨a,fun _ => X⟩ : Env M n).push ω).push d).push X

private theorem book_sat_l (a : Fin n → M.Domain) (ω d X : M.Domain)
    (φ : Formula 1 (n+1)) (fc : φ.FreeClosed) :
    Formula.satisfies (context_l a ω d X) (book_m φ) ↔
      ∀ Y, Variant_d ω d X Y →
        (Formula.satisfies (row_l a Y) φ ↔ Formula.satisfies (row_l a X) φ) := by
  rw [book_m,Formula.satisfies_forall_iff]
  refine forall_congr' fun Y => ?_
  let ρ := (context_l a ω d X).push Y
  have slot (t : Term (n+4)) :
      Formula.satisfies ρ (φ.bind (slot_l t)) ↔ Formula.satisfies (row_l a (t.eval ρ)) φ := by
    refine (Formula.satisfies_bind _ _ _).trans (Formula.closed_env_l φ fc ?_)
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [Formula.satisfies_imp_iff,variant_sat_l, Formula.satisfies_iff_iff,
    slot .newest,slot (.bound 1)]
  rfl

/-- 新模型中的内部有界改动可跨越旧模型的全部高度。 -/
theoremₛ Uniform_l.transfer_l {ω d X : M.Domain} {a : Fin n → M.Domain}
    (h : Uniform_l M ω d X a) {e : M.Domain → N.Domain} (el : Pe_d e) :
    Uniform_l N (e ω) (e d) (e X) (fun i => e (a i)) := by
  intro Y v φ fc
  have p := (book_sat_l a ω d X φ fc).mpr (fun t m => h t m φ fc)
  have q := (el (book_m φ) (book_closed_l fc) (context_l a ω d X)).mp p
  have eq : image_env_l e (context_l a ω d X) =
      context_l (fun i => e (a i)) (e ω) (e d) (e X) := by
    apply congrArg (fun b => (⟨b,fun _ => e X⟩ : Env N (n+3)))
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    refine Fin.cases ?_ (fun t => ?_) k <;> rfl
  rw [eq] at q
  exact (book_sat_l _ _ _ _ _ fc).mp q Y v

theoremₛ row_image_l {e : M.Domain → N.Domain} (el : Pe_d e) (a : Fin n → M.Domain)
    (X : M.Domain) (φ : Formula 1 (n+1)) (fc : φ.FreeClosed) :
    Formula.satisfies (row_l a X) φ ↔
      Formula.satisfies (row_l (fun i => e (a i)) (e X)) φ := by
  refine (el φ fc _).trans (Formula.closed_env_l _ fc ?_)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

open WindowPower

/-- 在同一个初等扩张中实现所有消息，并使整张表逐行具有原实数的完整型。 -/
theoremₛ Uniform_l.table_l (Z : M.Models ZFC) {ω d X : M.Domain}
    (hw : M.IsOmega ω) {a : Fin n → M.Domain}
    (same : Uniform_l M ω d X a) {h : Nat → M.Domain} (marks : Marks_l M ω h)
    (cut : M.mem d (h 0)) {U : Filter Nat} (ultra : U.IsUltrafilter)
    (tail : ∀ k, U.sets (fun i => k ≤ i))
    (I : kpair_convention_l.Interpretation (world M U)) :
    let e := diag M U
    let W := world M U
    ∃ F, ExactTable_l W I (e ω) (fun i => e (h i)) (e X) F ∧
      ∀ Y, W.mem Y F → Variant_d (e ω) (e d) (e X) Y ∧
        ∀ φ : Formula 1 (n+1), φ.FreeClosed →
          (Formula.satisfies (row_l (fun i => e (a i)) Y) φ ↔ Formula.satisfies (row_l a X) φ) := by
  let W := world M U
  let e := diag M U
  have el : Pe_d e := elementary_l Z ultra
  have w := omega_l Z ultra hw
  have kp := ZF.modelsKP (ZFC.models_zf_l (zfc_l Z ultra))
  have inc := increasing_l ultra marks
  have less : W.mem (e d) (e (h 0)) :=
    (member_l M U _ _).mpr ((U.const_iff_l ultra.1 _).mpr cut)
  obtain ⟨F,ft,_,_,sub,law⟩ := hyperfinite_table_l Z ultra hw marks tail (e X) I
  refine ⟨F,ft,?_⟩
  intro Y yf
  obtain ⟨real,r,p⟩ := ft.sound Y yf
  have v : Variant_d (e ω) (e d) (e X) Y := by
    refine ⟨real,?_,point M U h,(height_l Z hw marks tail).1,
      fun i iw diff => sub _ (((law _).mp yf).2 _ iw diff)⟩
    intro i l
    have lt := ((w.isOrdinal kp).mem (inc.1 0)).transitive _ less _ l
    apply Classical.byContradiction
    intro diff
    obtain ⟨_,bad,_⟩ := (p _ _ lt).mp diff
    exact Nat.not_lt_zero _ bad
  exact ⟨v,fun φ fc => (same.transfer_l el Y v φ fc).trans (row_image_l el a X φ fc).symm⟩

end YesMetaZFC.SetTheory.Multiverse.SparseTrace

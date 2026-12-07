import YesMetaZFC.Model.SetTheory.Multiverse.EffectiveCodes
import YesMetaZFC.Model.SetTheory.Multiverse.Saturation
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut
import YesMetaZFC.Model.SetTheory.ProjectSoundness

/-! # 可计算饱和模型的 ω 非标准性

候选自然数只需同时满足每个标准长度的有限隶属链。公式族由一个原始递归程序
产生，且其数码不小于链长，因此这是一个真正的可计算型。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project FirstOrderSemantics Internal
open Logic FirstOrder Automation.SyntaxNatCoding Arithmetic.PrimitiveRecursive
universe u
local_alias "bp" => FirstOrder.NatPairing.pair
local_alias "code" => formula_encode pure_symbols_l

noncomputable def Gh_desc_d (M : SetTheory.Structure.{u}) : Nat → M.Domain → Prop
  | 0, _ => True
  | k+1, x => ∃ y, M.mem y x ∧ Gh_desc_d M k y

noncomputable def gh_mem_m {Γ Δ : SortContext ℒ} (a b : FirstOrder.Term ℒ Γ Δ .set) : FirstOrder.Formula ℒ Γ Δ :=
  .rel .membership (.cons a (.cons b .nil))

noncomputable def gh_chain_m {Γ Δ : SortContext ℒ} : Nat → FirstOrder.Formula ℒ (.set :: Γ) Δ
  | 0 => .truth
  | k+1 => .existsE .set (.conj (gh_mem_m (.bvar .here) (.bvar (.there .here))) (gh_chain_m k))

private noncomputable def gh_type_m (k : Nat) : OpenFormula ℒ [.set,.set] :=
  .conj (gh_mem_m (.fvar .here) (.fvar (.there .here)))
    (.existsE .set (.conj (gh_mem_m (.bvar .here) (.fvar .here)) (gh_chain_m k)))

private noncomputable def gh_step_l (a b : Nat) := bp 10 (bp 0 (bp 5 (bp a b)))

private noncomputable def gh_bb_l := code (@gh_mem_m [.set,.set] [] (.bvar .here) (.bvar (.there .here)))
private noncomputable def gh_bf_l := code (@gh_mem_m [.set] [.set] (.bvar .here) (.fvar .here))
private noncomputable def gh_ff_l := code (@gh_mem_m [] [.set,.set] (.fvar .here) (.fvar (.there .here)))

noncomputable def gh_words_l (k : Nat) :=
  run_l (fun _ => bp 1 0) (fun t => gh_step_l gh_bb_l (snd_l (snd_l t))) 0 k

theorem gh_words_pr_l : primitive_l gh_words_l := by
  have pr {a} {f : Nat → Nat} (h : primitive_l f) : primitive_l (fun n => gh_step_l a (f n)) :=
    GhSyntax.pr_pair_l (.const_m 10) (GhSyntax.pr_pair_l .zero (GhSyntax.pr_pair_l (.const_m 5)
      (GhSyntax.pr_pair_l (.const_m a) h)))
  exact primitive_l.fold_m (.const_m _) (pr (primitive_l.snd_m .right)) .zero primitive_l.id_m

theorem gh_chain_code_l {Γ Δ : SortContext ℒ} (k : Nat) :
    code (gh_chain_m (Γ := Γ) (Δ := Δ) k) = gh_words_l k := by
  induction k generalizing Γ with
  | zero => rfl
  | succ k ih =>
    change gh_step_l gh_bb_l (code (gh_chain_m (Γ := .set :: Γ) (Δ := Δ) k)) = _
    rw [ih]
    simp only [gh_words_l, run_l, snd_pair_l]

private noncomputable def gh_type_code_l (k : Nat) := bp 5 (bp gh_ff_l (gh_step_l gh_bf_l (gh_words_l k)))

private theorem gh_step_grows_l (a b : Nat) : b < gh_step_l a b :=
  Nat.lt_trans (GhSyntax.pair_grows_l _ _) (Nat.lt_trans (GhSyntax.pair_grows_l _ _)
    (Nat.lt_trans (GhSyntax.pair_grows_l _ _) (GhSyntax.pair_grows_l _ _)))

theorem gh_words_grow_l (k : Nat) : k ≤ gh_words_l k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have step : gh_words_l (k+1) = gh_step_l gh_bb_l (gh_words_l k) := by
      simp only [gh_words_l, run_l, snd_pair_l]
    rw [step]
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (gh_step_grows_l _ _))

private theorem gh_type_code_eq_l (k : Nat) : code (gh_type_m k) = gh_type_code_l k := by
  change bp 5 (bp gh_ff_l (gh_step_l gh_bf_l (code (gh_chain_m k : FirstOrder.Formula ℒ [.set] [.set,.set])))) = _
  rw [gh_chain_code_l]
  rfl

private theorem gh_type_rec_l :
    Arithmetic.Recursive.RecSet_d (fun n => ∃ k, gh_type_code_l k = n) := by
  apply GhSyntax.rec_range_l
  · exact .prim_m (GhSyntax.pr_pair_l (.const_m 5) (GhSyntax.pr_pair_l (.const_m gh_ff_l)
      (GhSyntax.pr_pair_l (.const_m 10) (GhSyntax.pr_pair_l .zero (GhSyntax.pr_pair_l (.const_m 5)
        (GhSyntax.pr_pair_l (.const_m gh_bf_l) gh_words_pr_l))))))
  · intro k
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt (gh_words_grow_l k)
      (Nat.lt_trans (gh_step_grows_l _ _) (Nat.lt_trans (GhSyntax.pair_grows_l _ _) (GhSyntax.pair_grows_l _ _))))

theorem gh_chain_truth_l (M : SetTheory.Structure.{u}) {Γ Δ : SortContext ℒ}
    (η : FirstOrder.Env (model_l M) Γ Δ) (k : Nat) (x : M.Domain) :
    (gh_chain_m k).satisfies (η.pushBound (sort := SetSort.set) x) ↔ Gh_desc_d M k x := by
  induction k generalizing Γ x with
  | zero => rfl
  | succ k ih =>
    change (∃ y : M.Domain, M.mem y x ∧
      (gh_chain_m k).satisfies ((η.pushBound (sort := SetSort.set) x).pushBound (sort := SetSort.set) y)) ↔ _
    exact exists_congr fun y => and_congr_right (fun _ => ih _ y)

private theorem gh_type_truth_l (M : SetTheory.Structure.{u}) (k : Nat) (x w : M.Domain) :
    (gh_type_m k).satisfies ((FirstOrder.Env.empty.pushFree (sort := SetSort.set) w).pushFree (sort := SetSort.set) x :
      FirstOrder.Env (model_l M) [] _) ↔ M.mem x w ∧ Gh_desc_d M (k+1) x := by
  change (M.mem x w ∧ ∃ y : M.Domain, M.mem y x ∧
    (gh_chain_m k).satisfies (((FirstOrder.Env.empty.pushFree (sort := SetSort.set) w).pushFree (sort := SetSort.set) x :
      FirstOrder.Env (model_l M) [] _).pushBound (sort := SetSort.set) y)) ↔ _
  exact and_congr_right fun _ => exists_congr fun y => and_congr_right fun _ => gh_chain_truth_l M _ k y

theorem gh_desc_num_l {M : SetTheory.Structure.{u}} (K : M.Models KP) (k : Nat)
    {n : Nat} {x : M.Domain} (hx : Num_d n x) : Gh_desc_d M k x ↔ k ≤ n := by
  induction k generalizing n x with
  | zero => exact ⟨fun _ => Nat.zero_le _, fun _ => trivial⟩
  | succ k ih =>
    constructor
    · rintro ⟨y, yx, hy⟩
      obtain_dep ⟨i, hi⟩ := (num_members_l K.1 hx).mp yx
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ((ih hi).mp hy) i.isLt)
    · intro kn
      obtain_dep ⟨y, hy⟩ := num_exists_l K k
      exact ⟨y, num_lt_l K.1 hy hx (Nat.lt_of_succ_le kn), (ih hy).mpr (Nat.le_refl _)⟩

/-- 任意可计算饱和的纯隶属 KP 模型，只要有 ω，其 ω 就非标准。 -/
theorem gh_nonstandard_l {M : SetTheory.Structure.{u}} (K : M.Models KP)
    {w : M.Domain} (hw : M.IsOmega w) (sat : Mv_saturated_d (model_l M)) : ¬ Omega_std_d w := by
  let p (φ : OpenFormula ℒ [.set,.set]) := ∃ k, φ = gh_type_m k
  let η : FirstOrder.Env (model_l M) [] [.set] := FirstOrder.Env.empty.pushFree w
  have recursive : Arithmetic.Recursive.RecSet_d (fun n => ∃ φ, p φ ∧ code φ = n) :=
    gh_type_rec_l.congr_m fun n => ⟨fun ⟨k, h⟩ => ⟨_, ⟨k,rfl⟩, (gh_type_code_eq_l k).trans h⟩,
      fun ⟨φ, ⟨k, e⟩, h⟩ => ⟨k, (gh_type_code_eq_l k).symm.trans (e ▸ h)⟩⟩
  have finite (l : List (OpenFormula ℒ [.set,.set])) (members : ∀ φ ∈ l, p φ) :
      ∃ x, ∀ φ ∈ l, φ.satisfies (η.pushFree x) := by
    have bound : ∃ m, ∀ φ ∈ l, ∃ k < m, φ = gh_type_m k := by
      induction l with
      | nil => exact ⟨0, fun _ h => nomatch h⟩
      | cons φ l ih =>
        obtain_dep ⟨k, eq⟩ := members φ List.mem_cons_self
        obtain_dep ⟨m, rest⟩ := ih (fun ψ h => members ψ (List.mem_cons_of_mem _ h))
        refine ⟨max (k+1) m, fun ψ h => ?_⟩
        rcases List.mem_cons.mp h with rfl | earlier
        · exact ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left ..), eq⟩
        · obtain_dep ⟨i, lt, e⟩ := rest ψ earlier
          exact ⟨i, Nat.lt_of_lt_of_le lt (Nat.le_max_right ..), e⟩
    obtain_dep ⟨n, h⟩ := bound
    obtain_dep ⟨x, nx⟩ := num_exists_l K n
    refine ⟨x, fun φ hφ => ?_⟩
    obtain ⟨k, lt, rfl⟩ := h φ hφ
    exact (gh_type_truth_l M k x w).mpr ⟨num_mem_l K.1 hw nx,
      (gh_desc_num_l K (k+1) nx).mpr (Nat.succ_le_of_lt lt)⟩
  obtain_dep ⟨x, hx⟩ := sat [.set] η p recursive finite
  have xw := ((gh_type_truth_l M 0 x w).mp (hx _ ⟨0,rfl⟩)).1
  intro std
  obtain_dep ⟨k, kx⟩ := std x xw
  exact (Nat.not_succ_le_self k) ((gh_desc_num_l K (k+1) kx).mp
    ((gh_type_truth_l M k x w).mp (hx _ ⟨k,rfl⟩)).2)

end YesMetaZFC.SetTheory.Multiverse

import YesMetaZFC.Model.SetTheory.Multiverse.NonstandardOmega
import YesMetaZFC.Model.SetTheory.Multiverse.TypeSyntax

/-! # 可计算饱和模型的标准系统

完整型由标准自然数上的一份集合迹编码。用同样的数码把标准系统
中的部分型变为可计算型，这就得到 Gitman–Hamkins 同构引理所需的型实现。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project Internal FirstOrderSemantics
open Logic FirstOrder Automation.SyntaxNatCoding
open Arithmetic.PrimitiveRecursive Arithmetic.Recursive
universe u
local_alias "s" => SetSort.set
local_alias "enc" => formula_encode pure_symbols_l
local_alias "bp" => FirstOrder.NatPairing.pair
set_option backward.isDefEq.respectTransparency false
attribute [local implicit_reducible] SetTheory.signature
attribute [local irreducible] GhSyntax.read_m gh_words_l
variable {M : SetTheory.Structure.{u}}

noncomputable def Mv_trace_d (a : M.Domain) (n : Nat) : Prop := ∃ x, Num_d n x ∧ M.mem x a

noncomputable def Mv_ssy_d (M : SetTheory.Structure.{u}) (P : Nat → Prop) : Prop :=
  ∃ a : M.Domain, ∀ n, Mv_trace_d a n ↔ P n

noncomputable def Mv_type_d {Δ : SortContext ℒ} (η : FirstOrder.Env (model_l M) [] Δ) (n : Nat) : Prop :=
  ∃ φ : OpenFormula ℒ Δ, enc φ = n ∧ φ.satisfies η

/-- 用长度恰为 n 的下降链在 ω 中指定标准数 n。 -/
private noncomputable def bit_m {Δ : SortContext ℒ} (a w : Variable Δ s) (n : Nat) : OpenFormula ℒ Δ :=
  .existsE s (.conj (gh_mem_m (.bvar .here) (.fvar w))
    (.conj (gh_mem_m (.bvar .here) (.fvar a)) (.conj (.neg (gh_chain_m (n+1))) (gh_chain_m n))))

private theorem bit_sat_l (K : M.Models KP) {Δ : SortContext ℒ}
    (η : FirstOrder.Env (model_l M) [] Δ) (a w : Variable Δ s) (hw : M.IsOmega (η.freeVal w))
    (n : Nat) : (bit_m a w n).satisfies η ↔ Mv_trace_d (η.freeVal a) n := by
  change (∃ x, M.mem x (η.freeVal w) ∧ M.mem x (η.freeVal a) ∧
    ¬ (gh_chain_m (n+1)).satisfies (η.pushBound (sort := s) x) ∧
    (gh_chain_m n).satisfies (η.pushBound (sort := s) x)) ↔ _
  simp only [gh_chain_truth_l]
  constructor
  · rintro ⟨x, xw, xa, no, yes⟩
    by_cases std : Std_d x
    · obtain_dep ⟨j, jx⟩ := std
      have lo := (gh_desc_num_l K n jx).mp yes
      have hi : ¬ n+1 ≤ j := fun h => no ((gh_desc_num_l K (n+1) jx).mpr h)
      exact ⟨x, (show j = n by omega) ▸ jx, xa⟩
    · obtain_dep ⟨y, ny⟩ := num_exists_l K n
      exact (no ⟨y, ns_above_l K hw xw std ⟨n,ny⟩, (gh_desc_num_l K n ny).mpr (Nat.le_refl _)⟩).elim
  · rintro ⟨x, nx, xa⟩
    exact ⟨x, num_mem_l K.1 hw nx, xa, fun h => Nat.not_succ_le_self n ((gh_desc_num_l K _ nx).mp h),
      (gh_desc_num_l K n nx).mpr (Nat.le_refl _)⟩

private noncomputable def bi_l (t x y : Nat) := bp t (bp x y)

private theorem bi_rec_l (t : Nat) {f g : Nat → Nat} (hf : Rec_d f) (hg : Rec_d g) :
    Rec_d (fun n => bi_l t (f n) (g n)) := GhSyntax.rec_pair_l (.const_m _) (GhSyntax.rec_pair_l hf hg)

private theorem bi_grow_l (t x y : Nat) : x < bi_l t x y ∧ y < bi_l t x y :=
  ⟨Nat.lt_trans (GhSyntax.pair_left_grows_l _ _) (GhSyntax.pair_grows_l _ _),
    Nat.lt_trans (GhSyntax.pair_grows_l _ _) (GhSyntax.pair_grows_l _ _)⟩

private theorem bit_code_l {Δ : SortContext ℒ} (a w : Variable Δ s) :
    Rec_d (fun n => enc (bit_m a w n)) ∧ ∀ n, n ≤ enc (bit_m a w n) := by
  let W := enc (gh_mem_m (.bvar (.here : Variable [s] s)) (.fvar w))
  let A := enc (gh_mem_m (.bvar (.here : Variable [s] s)) (.fvar a))
  have eq n : enc (bit_m a w n) =
      bi_l 10 0 (bi_l 5 W (bi_l 5 A (bi_l 5 (bp 4 (gh_words_l (n+1))) (gh_words_l n)))) := by
    change bi_l 10 0 (bi_l 5 W (bi_l 5 A (bi_l 5 (bp 4 (enc (gh_chain_m (Γ := []) (Δ := Δ) (n+1))))
      (enc (gh_chain_m (Γ := []) (Δ := Δ) n))))) = _
    rw [gh_chain_code_l, gh_chain_code_l]
  refine ⟨?_, fun n => ?_⟩
  · simp only [eq]
    let c : Rec_d gh_words_l := .prim_m gh_words_pr_l
    exact bi_rec_l 10 (.const_m _) (bi_rec_l 5 (.const_m _) (bi_rec_l 5 (.const_m _)
      (bi_rec_l 5 (GhSyntax.rec_pair_l (.const_m _) (c.comp_m (.prim_m .succ))) c)))
  · rw [eq]
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt (gh_words_grow_l n)
      (Nat.lt_trans (bi_grow_l _ _ _).2 (Nat.lt_trans (bi_grow_l _ _ _).2
        (Nat.lt_trans (bi_grow_l _ _ _).2 (bi_grow_l _ _ _).2))))

private theorem bit_scheme_rec_l {Δ : SortContext ℒ} (a w : Variable Δ s) (t : Nat)
    (d f : Nat → OpenFormula ℒ Δ) (hd : Rec_d (fun n => enc (d n)))
    (e : ∀ n, enc (f n) = bi_l t (enc (bit_m a w n)) (enc (d n))) :
    RecSet_d (fun k => ∃ φ : OpenFormula ℒ Δ, (∃ n, φ = f n) ∧ enc φ = k) := by
  have bc := bit_code_l a w
  have h : Rec_d (fun n => enc (f n)) := by simp only [e]; exact bi_rec_l _ bc.1 hd
  exact (GhSyntax.rec_range_l h (fun n => by
    rw [e]; exact Nat.le_trans (bc.2 n) (Nat.le_of_lt (bi_grow_l _ _ _).1))).congr_m
      (fun k => ⟨fun ⟨n, hn⟩ => ⟨_, ⟨n,rfl⟩, hn⟩, fun ⟨_, ⟨n,rfl⟩, hn⟩ => ⟨n,hn⟩⟩)

private theorem list_preimage_l {A B : Type} (f : A → B) (l : List B)
    (h : ∀ b ∈ l, ∃ a, b = f a) : ∃ k : List A, k.map f = l := by
  induction l with
  | nil => exact ⟨List.nil, rfl⟩
  | cons b l ih =>
    obtain ⟨a, rfl⟩ := h b List.mem_cons_self
    obtain ⟨k, rfl⟩ := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    exact ⟨a :: k, rfl⟩

theorem gh_trace_finite_l (K : M.Models KP) (l : List Nat) :
    ∃ a : M.Domain, ∀ n, Mv_trace_d a n ↔ n ∈ l := by
  induction l with
  | nil =>
    obtain_dep ⟨a, empty⟩ := KP.exists_empty K
    exact ⟨a, fun n => ⟨fun ⟨x, _, hx⟩ => (empty x hx).elim, fun h => nomatch h⟩⟩
  | cons j l ih =>
    obtain_dep ⟨b, tr⟩ := ih
    obtain_dep ⟨y, jy⟩ := num_exists_l K j
    obtain_dep ⟨a, ins⟩ := KP.exists_insert K b y
    refine ⟨a, fun n => ⟨?_, ?_⟩⟩
    · rintro ⟨x, nx, xa⟩
      rcases (ins x).mp xa with xb | eq
      · exact List.mem_cons.mpr (.inr ((tr n).mp ⟨x,nx,xb⟩))
      · exact List.mem_cons.mpr (.inl (num_injective_l K (eq ▸ nx) jy))
    · intro h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨y,jy,(ins y).mpr (.inr rfl)⟩
      · obtain_dep ⟨x,nx,xb⟩ := (tr n).mpr h
        exact ⟨x,nx,(ins x).mpr (.inl xb)⟩

/-- 固定有限参数的完整型由模型中的一个集合编码。 -/
theorem gh_type_ssy_l (K : M.Models KP) {w : M.Domain} (hw : M.IsOmega w)
    (S : Mv_saturated_d (model_l M)) {Δ : SortContext ℒ} (η : FirstOrder.Env (model_l M) [] Δ) :
    Mv_ssy_d M (Mv_type_d η) := by
  classical
  let ρ : VariableRenaming Δ (s :: s :: Δ) := fun i => .there (.there i)
  let raw (n : Nat) := GhSyntax.read_m [] Δ Δ VariableRenaming.id (n+1) n
  let d (n : Nat) := if enc (raw n) = n then GhSyntax.read_m [] Δ (s :: s :: Δ) ρ (n+1) n else .falsum
  let f (n : Nat) := FirstOrder.Formula.iff (bit_m .here (.there .here) n) (d n)
  let p (φ : OpenFormula ℒ (s :: s :: Δ)) := ∃ n, φ = f n
  let ξ := η.pushFree (sort := s) w
  have drec : Rec_d (fun n => enc (d n)) := by
    have r := GhSyntax.read_rec_l (Γ := []) ρ ((Rec_d.id_m).add_m (.const_m 2)) (fun _ => rfl)
    have t := GhSyntax.read_rec_l (Γ := []) (Δ := Δ) VariableRenaming.id Rec_d.id_m (fun _ => rfl)
    have eq : (fun n => enc (d n)) =
        (fun n => if enc (raw n) = n then enc (GhSyntax.read_m [] Δ _ ρ (n+1) n) else bp 0 0) := by
      funext n
      by_cases e : enc (raw n) = n <;> simp only [d, e, ite_true, ite_false, formula_encode]
    rw [eq]
    exact Rec_d.if_eq_m t Rec_d.id_m r (.const_m _)
  have r : RecSet_d (fun k => ∃ φ, p φ ∧ enc φ = k) :=
    bit_scheme_rec_l .here (.there .here) 8 d f drec (fun _ => rfl)
  have read n a : (f n).satisfies (ξ.pushFree a) ↔ (Mv_trace_d a n ↔ Mv_type_d η n) := by
    have sat (φ : OpenFormula ℒ Δ) : (φ.renameFree ρ).satisfies (ξ.pushFree a) ↔ φ.satisfies η :=
      Formula.satisfies_rename (ξ.pushFree a) (Renaming.free ρ) φ
    have exact_d : (d n).satisfies (ξ.pushFree a) ↔ Mv_type_d η n := by
      constructor
      · intro h
        by_cases e : enc (raw n) = n
        · have lt : enc (raw n) < n+1 := e.symm ▸ Nat.lt_succ_self n
          have step := GhSyntax.read_encode_l ρ (raw n) lt
          rw [e] at step
          exact ⟨raw n, e, (sat _).mp (step ▸ (show (GhSyntax.read_m [] Δ _ ρ (n+1) n).satisfies
            (ξ.pushFree a) by simpa only [d, e, ite_true] using h))⟩
        · simp only [d, e, ite_false, FirstOrder.Formula.satisfies] at h
      · rintro ⟨φ, rfl, h⟩
        have e : enc (raw (enc φ)) = enc φ := by
          change enc (GhSyntax.read_m [] Δ Δ VariableRenaming.id (enc φ+1) (enc φ)) = _
          rw [GhSyntax.read_encode_l VariableRenaming.id φ (k := enc φ+1) (Nat.lt_succ_self _),
            GhSyntax.rename_id_l]
        simpa only [d, e, ite_true, GhSyntax.read_encode_l ρ φ (k := enc φ+1) (Nat.lt_succ_self _)] using (sat φ).mpr h
    change ((bit_m .here (.there .here) n).satisfies (ξ.pushFree a) ↔ (d n).satisfies (ξ.pushFree a)) ↔ _
    rw [bit_sat_l K (ξ.pushFree a) .here (.there .here) hw n, exact_d]
    rfl
  have finite (l : List (OpenFormula ℒ (s :: s :: Δ))) (h : ∀ φ ∈ l, p φ) :
      ∃ a, ∀ φ ∈ l, φ.satisfies (ξ.pushFree a) := by
    obtain ⟨L, rfl⟩ := list_preimage_l f l h
    obtain_dep ⟨a, tr⟩ := gh_trace_finite_l K (L.filter (fun n => decide (Mv_type_d η n)))
    refine ⟨a, fun φ hφ => ?_⟩
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hφ
    exact (read n a).mpr ((tr n).trans ⟨fun h => of_decide_eq_true (List.mem_filter.mp h).2,
      fun h => List.mem_filter.mpr ⟨hn,decide_eq_true h⟩⟩)
  obtain_dep ⟨a, all⟩ := S (s :: Δ) ξ p r finite
  exact ⟨a, fun n => (read n a).mp (all (f n) ⟨n,rfl⟩)⟩

private noncomputable def insert_m {Δ : SortContext ℒ} : VariableRenaming (s :: Δ) (s :: s :: s :: Δ)
  | _, .here => .here
  | _, .there i => .there (.there (.there i))

/-- 所有标准系统编码的、有限可实现的部分型都在原模型中实现。 -/
theorem gh_ssy_realize_l (K : M.Models KP) {w : M.Domain} (hw : M.IsOmega w)
    (S : Mv_saturated_d (model_l M)) {Δ : SortContext ℒ} (η : FirstOrder.Env (model_l M) [] Δ)
    (p : OpenFormula ℒ (s :: Δ) → Prop)
    (P : Mv_ssy_d M (fun n => ∃ φ, enc φ = n ∧ p φ))
    (finite : ∀ l : List (OpenFormula ℒ (s :: Δ)), (∀ φ ∈ l, p φ) →
      ∃ x, ∀ φ ∈ l, φ.satisfies (η.pushFree x)) :
    ∃ x, ∀ φ, p φ → φ.satisfies (η.pushFree x) := by
  classical
  obtain_dep ⟨a, tr⟩ := P
  let ξ := (η.pushFree (sort := s) w).pushFree (sort := s) a
  let d (n : Nat) := GhSyntax.read_m [] (s :: Δ) (s :: s :: s :: Δ) insert_m (n+1) n
  let f (n : Nat) := FirstOrder.Formula.imp (bit_m (.there .here) (.there (.there .here)) n) (d n)
  let q (φ : OpenFormula ℒ (s :: s :: s :: Δ)) := ∃ n, φ = f n
  have drec : Rec_d (fun n => enc (d n)) :=
    GhSyntax.read_rec_l (Γ := []) insert_m (Rec_d.if_eq_m .id_m (.const_m 0) (.const_m 0)
      (Rec_d.id_m.add_m (.const_m 2))) (fun i => by cases i <;> simp [insert_m, Variable.index])
  have r : RecSet_d (fun k => ∃ φ, q φ ∧ enc φ = k) :=
    bit_scheme_rec_l (.there .here) (.there (.there .here)) 7 d f drec (fun _ => rfl)
  have read (φ : OpenFormula ℒ (s :: Δ)) x : (f (enc φ)).satisfies (ξ.pushFree x) ↔
      (Mv_trace_d a (enc φ) → φ.satisfies (η.pushFree x)) := by
    change ((bit_m (.there .here) (.there (.there .here)) (enc φ)).satisfies (ξ.pushFree x) →
      (d (enc φ)).satisfies (ξ.pushFree x)) ↔ _
    rw [bit_sat_l K (ξ.pushFree x) (.there .here) (.there (.there .here)) hw]
    change (Mv_trace_d a (enc φ) → (GhSyntax.read_m [] _ _ insert_m _ _).satisfies (ξ.pushFree x)) ↔ _
    rw [GhSyntax.read_encode_l insert_m φ (k := enc φ+1) (Nat.lt_succ_self _)]
    have sat := Formula.satisfies_rename (ξ.pushFree x) (Renaming.free insert_m) φ
    have env : (ξ.pushFree x).pullbackRenaming (Renaming.free insert_m) = η.pushFree x := by
      change FirstOrder.Env.mk η.boundVal (fun i => (ξ.pushFree x).freeVal (insert_m i)) =
        FirstOrder.Env.mk η.boundVal (fun i => (η.pushFree x).freeVal i)
      rw [FirstOrder.Env.mk.injEq]
      refine ⟨rfl, ?_⟩
      funext t i
      cases i <;> rfl
    rw [env] at sat
    exact imp_congr_right (fun _ => sat)
  have fin (l : List (OpenFormula ℒ (s :: s :: s :: Δ))) (h : ∀ φ ∈ l, q φ) :
      ∃ x, ∀ φ ∈ l, φ.satisfies (ξ.pushFree x) := by
    obtain ⟨L, rfl⟩ := list_preimage_l f l h
    let φ n := GhSyntax.read_m [] (s :: Δ) (s :: Δ) VariableRenaming.id (n+1) n
    let T := (L.filter (fun n => decide (Mv_trace_d a n))).map φ
    have from_code n (h : Mv_trace_d a n) : p (φ n) ∧ enc (φ n) = n := by
      obtain ⟨ψ, rfl, hp⟩ := (tr n).mp h
      have eq : φ (enc ψ) = ψ := (GhSyntax.read_encode_l VariableRenaming.id ψ
        (Nat.lt_succ_self _)).trans (GhSyntax.rename_id_l ψ)
      exact ⟨by rw [eq]; exact hp, congrArg enc eq⟩
    obtain ⟨x, hx⟩ := finite T (by
      intro ψ h
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h
      exact (from_code n (of_decide_eq_true (List.mem_filter.mp hn).2)).1)
    refine ⟨x, fun ψ h => ?_⟩
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h
    change (bit_m (.there .here) (.there (.there .here)) n).satisfies (ξ.pushFree x) → _
    intro b
    have tn := (bit_sat_l K (ξ.pushFree x) (.there .here) (.there (.there .here)) hw n).mp b
    have eq := (from_code n tn).2
    have he := (read (φ n) x).mpr (fun _ => hx _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hn,decide_eq_true tn⟩)))
    rw [eq] at he
    exact he b
  obtain_dep ⟨x, all⟩ := S (s :: s :: Δ) ξ q r fin
  exact ⟨x, fun φ h => (read φ x).mp (all _ ⟨enc φ, rfl⟩) ((tr _).mpr ⟨φ, rfl, h⟩)⟩

end YesMetaZFC.SetTheory.Multiverse

import YesMetaZFC.Model.Arithmetic.RCA0.OmegaClassification
import YesMetaZFC.Logic.Arithmetic.RCA0.Cantor

section _merged_0_CantorCover
/-! # Cantor 空间的基本柱覆盖

一个记录 j 的右分量是有限词，左分量可作枚举阶段。有限子覆盖限制的是记录 j
本身，因此重复或同阶段出现多个词都允许。逃避树在长度 d 只检查前 d 份记录。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0.Cantor
open Logic.Arithmetic.Recursive.Oracle Logic.Arithmetic.NatPairing Logic.Arithmetic.PrimitiveRecursive
open Logic.Arithmetic.BinaryWord PA.Scott ScottCoding
set_option autoImplicit false

noncomputable def Hit_d (C f : Nat → Bool) (j : Nat) : Prop := C j=true ∧ ∃ k, snd_l j = word_l f k

noncomputable def Compact_d (F : (Nat → Bool) → Prop) : Prop :=
  ∀ C, F C → (∀ f, F f → ∃ j, Hit_d C f j) → ∃ n, ∀ f, F f → ∃ j < n, Hit_d C f j

private noncomputable def safe_d (C : Nat → Bool) (z : Nat) : Prop :=
  ∀ j < fst_l z, ∀ k < fst_l z+1, C j=true → snd_l j ≠ read_heap_l z k

private theorem safe_test_m (C : Nat → Bool) : Test_d C (safe_d C) := by
  let j (a : Nat) := snd_l (fst_l a)
  let node (a : Nat) := read_heap_l (fst_l (fst_l a)) (snd_l a)
  have hj : primitive_l j := primitive_l.snd_m .left
  have hn : primitive_l node := by
    simpa only [fst_pair_l, snd_pair_l] using read_heap_prim_m.comp (.pair (primitive_l.fst_m .left) .right)
  have read : Test_d C (fun a => C (j a)=true) :=
    ⟨_, Prim.bit.comp (.pure hj), fun a => by cases e : C (j a) <;> simp [bit_l, e]⟩
  have line := read.imp_m (Test_d.eq_m hj.snd_m hn).not_m
  apply ((line.all_m (primitive_l.next_m (primitive_l.fst_m .left))).all_m primitive_l.left).congr_m
  intro z; simp only [safe_d, j, node, fst_pair_l, snd_pair_l]

private theorem safe_word_m (C f : Nat → Bool) (n : Nat) :
    safe_d C (bits_code_l (path_l f n)) ↔ ∀ j < n, ∀ k ≤ n, C j=true → snd_l j ≠ word_l f k := by
  have len : fst_l (bits_code_l (path_l f n)) = n := by simp [bits_code_l]
  simp only [safe_d, len, Nat.lt_succ_iff]
  apply forall_congr'; intro j; apply forall_congr'; intro _
  apply forall_congr'; intro k; apply forall_congr'; intro hk
  rw [read_heap_word_m f hk]

theorem compact_of_scott_m {F : (Nat → Bool) → Prop} (hS : Scott_d F) : Compact_d F := by
  intro C hc cover
  apply Classical.byContradiction
  intro none
  obtain_dep ⟨T, ht, eT⟩ := (safe_test_m C).real_m hS.toIdeal_d hc
  have word (f : Nat → Bool) (n : Nat) := (eT (bits_code_l (path_l f n))).symm.trans (safe_word_m C f n)
  obtain_dep ⟨r, hr, path⟩ := hS.path_m T ht (by
    intro l h k
    by_cases hk : k ≤ l.length
    · obtain_dep ⟨f, ef⟩ := list_path_m l
      have ok := (word f l.length).mp (ef ▸ h)
      rw [congrArg (List.take k) ef, path_take f hk]
      exact (word _ _).mpr (fun j hj m hm => ok j (Nat.lt_of_lt_of_le hj hk) m (Nat.le_trans hm hk))
    · rwa [List.take_of_length_le (by omega)]) (by
    intro n
    have miss : ¬∀ f, F f → ∃ j < n, Hit_d C f j := fun h => none ⟨n, h⟩
    obtain_dep ⟨f, fail⟩ := Classical.not_forall.mp miss
    refine ⟨path_l f n, path_length _ _, (word f n).mpr ?_⟩
    intro j hj k _ cj eq
    exact fail (fun _ => ⟨j, hj, cj, k, eq⟩))
  obtain_dep ⟨j, cj, k, eq⟩ := cover r hr
  let d := max (j+1) k
  exact (word r d).mp (path d) j (Nat.le_max_left _ _) k (Nat.le_max_right _ _) cj eq

/-- 每个有限词都有一个属于任意图灵理想的实数延拓。 -/
private theorem extend_word_m {F : (Nat → Bool) → Prop} (hI : Ideal_d F) (l : List Bool) :
    ∃ f, F f ∧ path_l f l.length = l := by
  let c := bits_code_l l
  obtain_dep ⟨X, hx⟩ := hI.inhabited_m
  have test : Test_d X (fun i => entry_l (snd_l c) i = 1) :=
    Test_d.eq_m (primitive_l.entry_m (primitive_l.const_m _) primitive_l.id_m) (primitive_l.const_m 1)
  obtain_dep ⟨f, hf, e⟩ := test.real_m hI hx
  have eq : f = (fun i => decide (entry_l (snd_l c) i=1)) :=
    funext (fun i => Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using (e i).symm))
  have len : fst_l c = l.length := by simp [c, bits_code_l]
  refine ⟨f, hf, ?_⟩
  rw [eq, ←len]
  exact bits_roundtrip_m l

theorem scott_of_compact_m {F : (Nat → Bool) → Prop} (hI : Ideal_d F) (compact : Compact_d F) : Scott_d F := by
  refine ⟨hI, ?_⟩
  intro T ht pref levels
  apply Classical.byContradiction
  intro no
  let G (j : Nat) := T (packed_l (snd_l j))
  have gF : F G := hI.down_m T _ ht (query_m T (packed_rec_m.comp_m (.prim_m .right)))
  have read : Test_d G (fun j => G j=true) := ⟨_, Prim.bit, fun i => by simp [bit_l]⟩
  obtain_dep ⟨C, hc, eC⟩ := read.not_m.real_m hI gF
  obtain ⟨n, sub⟩ := compact C hc (by
    intro f hf
    have miss : ¬∀ k, T (bits_code_l (path_l f k))=true := fun h => no ⟨f, hf, h⟩
    obtain_dep ⟨k, bad⟩ := Classical.not_forall.mp miss
    let j := pair_l 0 (word_l f k)
    exact ⟨j, (eC j).mp (by simpa only [j, G, snd_pair_l, packed_word_m] using bad), k, snd_pair_l _ _⟩)
  obtain_dep ⟨l, hl, tree⟩ := levels n
  obtain_dep ⟨f, hf, ef⟩ := extend_word_m hI l
  obtain_dep ⟨j, hj, cj, k, eq⟩ := sub f hf
  have s : snd_l j ≤ j := by
    simpa only [pair_unpair_l] using (pair_le (fst_l j) (snd_l j)).2
  have wk : word_l f k < n := Nat.lt_of_le_of_lt (eq ▸ s) hj
  have kn : k ≤ l.length := by
    have lt := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (word_bounds_m f k).1
    omega
  have good := pref l tree k
  rw [←ef, path_take f kn] at good
  apply (eC j).mpr cj
  simpa only [G, eq, packed_word_m] using good

end YesMetaZFC.Model.Arithmetic.RCA0.Cantor
end _merged_0_CantorCover

section _merged_1_CantorSentence
/-! # Cantor 柱覆盖闭句与弱 König 引理的 ω 模型等价 -/
namespace YesMetaZFC.Model.Arithmetic.RCA0.Cantor
open Logic FirstOrder Logic.Arithmetic.ACA0.Tree Logic.Arithmetic.RCA0
open Logic.Arithmetic.RCA0.Cantor Logic.Arithmetic.Recursive.Oracle Logic.Arithmetic.BinaryWord
open Logic.Arithmetic.NatPairing Logic.Arithmetic.PrimitiveRecursive RCA0.OracleFormula
set_option autoImplicit false
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.Z2.sort_m.num
local_alias "S" => Logic.Arithmetic.Z2.sort_m.set
variable {C : (Nat → Prop) → Prop} {hC : Nonempty {P // C P}} {Γ Δ : SortContext τ}
local_alias "𝒩" => Z2.set_structure_l standard_m C hC

theorem word_sat_m (η : Env 𝒩 Γ Δ) (B : Variable Δ S) {f : Nat → Bool} (hf : ∀ i, (η.freeVal B).val i ↔ f i=true)
    (n a : Num_m Γ Δ) : (word_m B n a).satisfies η ↔ word_l f (n.eval η) = a.eval η := by
  let R (v : Assignment 𝒩 Δ) (i u d : Nat) := (¬(v B).val i ∧ d=u+u) ∨ ((v B).val i ∧ d=u+u+1)
  apply (ACA0.Tree.walk_sat_m (direction_m B) R (fun _ _ _ _ => Iff.rfl) η root_m n a).trans
  apply PA.Walk.standard_iff_m (hC := hC) (word_l f)
  intro i y
  cases b : f i <;> simp [R, hf, b, word_l, eq_comm]

theorem hit_sat_m (η : Env 𝒩 Γ Δ) (T B : Variable Δ S) {Z f : Nat → Bool}
    (hz : ∀ i, (η.freeVal T).val i ↔ Z i=true) (hf : ∀ i, (η.freeVal B).val i ↔ f i=true)
    (j : Num_m Γ Δ) : (hit_m T B j).satisfies η ↔ Hit_d Z f (j.eval η) := by
  have word (s a k : Z2.num_l 𝒩) := word_sat_m (((η.pushBound s).pushBound a).pushBound k) B hf
    (.bvar .here) (.bvar (.there .here))
  simp only [hit_m, Formula.satisfies, pair_sat_m, Term.eval_weakenBound, word]
  change ((η.freeVal T).val (j.eval η) ∧ ∃ s a k : Nat, pair_l s a = j.eval η ∧ word_l f k = a) ↔ _
  refine and_congr (hz _) ⟨?_, ?_⟩
  · rintro ⟨s, a, k, eq, h⟩
    exact ⟨k, (congrArg snd_l eq.symm).trans ((snd_pair_l s a).trans h.symm)⟩
  · rintro ⟨k, eq⟩
    exact ⟨fst_l (j.eval η), snd_l (j.eval η), k, pair_unpair_l _, eq.symm⟩

private theorem some_hit_m (η : Env 𝒩 Γ Δ) (T B : Variable Δ S) {Z f : Nat → Bool}
    (hz : ∀ i, (η.freeVal T).val i ↔ Z i=true) (hf : ∀ i, (η.freeVal B).val i ↔ f i=true) :
    (Formula.existsE N (hit_m T B (.bvar .here))).satisfies η ↔ ∃ j, Hit_d Z f j :=
  exists_congr (fun j => hit_sat_m (η.pushBound (show Z2.num_l 𝒩 from j)) T B hz hf _)

private theorem bounded_hit_m (η : Env 𝒩 Γ Δ) (T B : Variable Δ S) {Z f : Nat → Bool}
    (hz : ∀ i, (η.freeVal T).val i ↔ Z i=true) (hf : ∀ i, (η.freeVal B).val i ↔ f i=true) (t : Num_m Γ Δ) :
    (ex_lt_m t (hit_m T B (.bvar .here))).satisfies η ↔ ∃ j : Nat, Nat.lt j (t.eval η) ∧ Hit_d Z f j :=
  (ex_lt_sat_m η _ _).trans (exists_congr (fun j => and_congr Iff.rfl
    (hit_sat_m (η.pushBound (show Z2.num_l 𝒩 from j)) T B hz hf _)))

variable {F : (Nat → Bool) → Prop} (hF : ∃ X, F X)

private theorem over_sets_m (η : Env (omega_l hF) [] Δ) {p : OpenFormula τ (S :: Δ)} {R : (Nat → Bool) → Prop}
    (law : ∀ (B : Z2.set_l (omega_l hF)) (f : Nat → Bool), (∀ i, B.val i ↔ f i=true) →
      (p.satisfies (η.pushFree B) ↔ R f)) : (p.forallFreeTop S).satisfies η ↔ ∀ f, F f → R f := by
  rw [Formula.satisfies_forallFreeTop]
  refine ⟨fun h f hf => (law (real_set_l hF f hf) f (fun _ => Iff.rfl)).mp (h _), ?_⟩
  intro h B
  obtain_dep ⟨f, hf, ef⟩ := B.property
  exact (law B f ef).mpr (h f hf)

private theorem cover_sat_m (η : Env (omega_l hF) [] [S]) {Z : Nat → Bool}
    (hz : ∀ i, (η.freeVal .here).val i ↔ Z i=true) : cover_m.satisfies η ↔ ∀ f, F f → ∃ j, Hit_d Z f j := by
  apply over_sets_m hF η
  intro B f hf
  exact some_hit_m (η.pushFree B) (.there .here) .here hz hf

private theorem finite_sat_m (η : Env (omega_l hF) [] [S]) {Z : Nat → Bool}
    (hz : ∀ i, (η.freeVal .here).val i ↔ Z i=true) :
    finite_m.satisfies η ↔ ∃ n, ∀ f, F f → ∃ j < n, Hit_d Z f j := by
  rw [finite_m, Formula.satisfies_existsFreeTop]
  apply exists_congr
  intro n
  apply over_sets_m hF (η.pushFree (show Z2.num_l (omega_l hF) from n))
  intro B f hf
  exact bounded_hit_m ((η.pushFree (show Z2.num_l (omega_l hF) from n)).pushFree B) (.there (.there .here)) .here hz hf
    (.fvar (.there .here))

theorem compact_iff_m : compact_m.TrueIn (omega_l hF) ↔ Compact_d F := by
  apply over_sets_m hF Env.empty
  intro B f hf
  exact imp_congr (cover_sat_m hF _ hf) (finite_sat_m hF _ hf)

theorem omega_wkl_compact_iff_m : Theory.Models (omega_l hF) Logic.Arithmetic.WKL0.theory_m ↔
    Theory.Models (omega_l hF) Logic.Arithmetic.RCA0.Cantor.theory_m := by
  constructor
  · intro hw
    have hs := (omega_wkl_iff_m hF).mp hw
    exact Theory.models_insert.mpr ⟨(compact_iff_m hF).mpr (compact_of_scott_m hs), ideal_models_m hs.toIdeal_d⟩
  · intro hc
    obtain_dep ⟨bar, hr⟩ := Theory.models_insert.mp hc
    exact (omega_wkl_iff_m hF).mpr (scott_of_compact_m ((omega_rca_iff_m hF).mp hr) ((compact_iff_m hF).mp bar))

end YesMetaZFC.Model.Arithmetic.RCA0.Cantor
end _merged_1_CantorSentence

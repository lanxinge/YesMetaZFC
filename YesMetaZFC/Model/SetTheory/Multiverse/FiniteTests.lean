import YesMetaZFC.Model.SetTheory.Multiverse.StandardSystem
import YesMetaZFC.SetTheory.Card.Finite

/-! # 同一组有限参数下的内部有限见证集

外部只给一组有限参数以及一个内部集合 X。把所有标准公式的见证要求
写成一个真正可计算的一元型。只使用可计算饱和性，实际取到 X 的内部有限
子集，对每个在 X 中有解的标准公式都含有一个解。
-/
namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project Internal FirstOrderSemantics
open Logic FirstOrder Automation.SyntaxNatCoding
open Arithmetic.PrimitiveRecursive Arithmetic.Recursive
universe u
local_alias "s" => SetSort.set
local_alias "enc" => formula_encode pure_symbols_l
local_alias "bp" => FirstOrder.NatPairing.pair
attribute [local implicit_reducible] SetTheory.signature
attribute [local irreducible] GhSyntax.read_m gh_words_l
variable {M : SetTheory.Structure.{u}} {Δ : SortContext ℒ}

namespace FiniteTests
private noncomputable def shift_m {Δ : SortContext ℒ} :
    VariableRenaming Δ (s :: s :: s :: Δ) := fun i => .there (.there (.there i))

private noncomputable def raw_m (Δ : SortContext ℒ) (n : Nat) :
    FirstOrder.Formula ℒ [s] Δ :=
  GhSyntax.read_m [s] Δ Δ VariableRenaming.id (n+1) n

noncomputable def test_m (Δ : SortContext ℒ) (n : Nat) :
    FirstOrder.Formula ℒ [s] (s :: s :: s :: Δ) :=
  if enc (raw_m Δ n) = n then GhSyntax.read_m [s] Δ _ shift_m (n+1) n else .falsum

/-- 三个自由变元依次放候选 Y、内部有限子集族和原集合 X。
末项为恒真的长度见证，保证式码的值域可以有界搜索。 -/
private noncomputable def ask_m (Δ : SortContext ℒ) (n : Nat) :
    OpenFormula ℒ (s :: s :: s :: Δ) :=
  .conj (gh_mem_m (.fvar .here) (.fvar (.there .here)))
    (.conj (.imp
      (.existsE s (.conj (gh_mem_m (.bvar .here) (.fvar (.there (.there .here)))) (test_m Δ n)))
      (.existsE s (.conj (gh_mem_m (.bvar .here) (.fvar .here)) (test_m Δ n))))
      (.existsE s (gh_chain_m n)))

theoremₛ test_rec_l (Δ : SortContext ℒ) : Rec_d (fun n => enc (test_m Δ n)) := by
  let r := fun n => enc (test_m Δ n)
  change Rec_d r
  have base := GhSyntax.read_rec_l (Γ := [s]) (Δ := Δ) VariableRenaming.id Rec_d.id_m (fun _ => rfl)
  have shifted := GhSyntax.read_rec_l (Γ := [s]) (Δ := Δ) shift_m
    (Rec_d.id_m.add_m (.const_m 3)) (fun _ => rfl)
  have num : r = fun n => if enc (raw_m Δ n) = n then
      enc (GhSyntax.read_m [s] Δ (s :: s :: s :: Δ) shift_m (n+1) n) else bp 0 0 := by
    funext n
    by_cases h : enc (raw_m Δ n) = n <;> simp only [r,test_m,h,ite_true,ite_false,formula_encode]
  rw [num]
  exact Rec_d.if_eq_m base Rec_d.id_m shifted (.const_m _)

private theorem rec_l (Δ : SortContext ℒ) :
    RecSet_d (fun k => ∃ φ, (∃ n, φ = ask_m Δ n) ∧ enc φ = k) := by
  let W := s :: s :: s :: Δ
  let b (t x y : Nat) := bp t (bp x y)
  let U := enc (gh_mem_m (Γ := []) (Δ := W) (.fvar .here) (.fvar (.there .here)))
  let V := enc (gh_mem_m (Γ := [s]) (Δ := W) (.bvar .here) (.fvar (.there (.there .here))))
  let H := enc (gh_mem_m (Γ := [s]) (Δ := W) (.bvar .here) (.fvar .here))
  let r := fun n => enc (test_m Δ n)
  have eq (n) : enc (ask_m Δ n) = b 5 U (b 5 (b 7
      (b 10 0 (b 5 V (r n))) (b 10 0 (b 5 H (r n)))) (b 10 0 (gh_words_l n))) := by
    rw [← gh_chain_code_l (Γ := []) (Δ := W)]
    rfl
  have recb (t) {f g} (hf : Rec_d f) (hg : Rec_d g) :
      Rec_d (fun n => b t (f n) (g n)) :=
    GhSyntax.rec_pair_l (.const_m _) (GhSyntax.rec_pair_l hf hg)
  have hr : Rec_d r := test_rec_l Δ
  have comp : Rec_d (fun n => enc (ask_m Δ n)) := by
    simp only [eq]
    exact recb 5 (.const_m _) (recb 5 (recb 7
      (recb 10 (.const_m _) (recb 5 (.const_m _) hr))
      (recb 10 (.const_m _) (recb 5 (.const_m _) hr)))
      (recb 10 (.const_m _) (.prim_m gh_words_pr_l)))
  have grow (t x y) : y < b t x y :=
    Nat.lt_trans (GhSyntax.pair_grows_l _ _) (GhSyntax.pair_grows_l _ _)
  have bound n : n ≤ enc (ask_m Δ n) := by
    rw [eq]
    exact Nat.le_trans (gh_words_grow_l _) (Nat.le_of_lt
      (Nat.lt_trans (grow _ _ _) (Nat.lt_trans (grow _ _ _) (grow _ _ _))))
  exact (GhSyntax.rec_range_l comp bound).congr_m
    (fun k => ⟨fun ⟨n,h⟩ => ⟨_,⟨n,rfl⟩,h⟩,fun ⟨_,⟨n,rfl⟩,h⟩ => ⟨n,h⟩⟩)

noncomputable def question_m (Δ : SortContext ℒ) (n : Nat) :
    FirstOrder.Formula ℒ [s] Δ :=
  if enc (raw_m Δ n) = n then raw_m Δ n else .falsum

theoremₛ question_code_l (φ : FirstOrder.Formula ℒ [s] Δ) :
    question_m Δ (enc φ) = φ := by
  have raw : raw_m Δ (enc φ) = φ := (GhSyntax.read_encode_l VariableRenaming.id φ
    (Nat.lt_succ_self _)).trans (GhSyntax.rename_id_l φ)
  simp only [question_m,raw,ite_true]

theoremₛ test_read_l (η : FirstOrder.Env (model_l M) [] Δ)
    (X B Y : M.Domain) (n : Nat) (x : M.Domain) :
    (test_m Δ n).satisfies ((((η.pushFree X).pushFree B).pushFree Y).pushBound x) ↔
      (question_m Δ n).satisfies (η.pushBound x) := by
  let ξ := (((η.pushFree (sort := s) X).pushFree (sort := s) B).pushFree (sort := s) Y)
  by_cases h : enc (raw_m Δ n) = n
  · have eq := GhSyntax.read_encode_l (Θ := s :: s :: s :: Δ) shift_m
      (raw_m Δ n) (k := n+1) (h.symm ▸ Nat.lt_succ_self n)
    rw [h] at eq
    simp only [test_m,question_m,h,ite_true,eq]
    exact FirstOrder.Formula.satisfies_rename (ξ.pushBound (sort := s) x)
      (Renaming.free shift_m) (raw_m Δ n)
  · simp only [test_m,question_m,h,ite_false,FirstOrder.Formula.satisfies]

private theorem read_l (K : M.Models KP) (η : FirstOrder.Env (model_l M) [] Δ)
    (X B Y : M.Domain) (n : Nat) :
    (ask_m Δ n).satisfies (((η.pushFree X).pushFree B).pushFree Y) ↔
      M.mem Y B ∧ ((∃ x, M.mem x X ∧ (question_m Δ n).satisfies (η.pushBound x)) →
        ∃ x, M.mem x Y ∧ (question_m Δ n).satisfies (η.pushBound x)) := by
  let ξ := (((η.pushFree (sort := s) X).pushFree (sort := s) B).pushFree (sort := s) Y)
  have same (x : M.Domain) : (test_m Δ n).satisfies (ξ.pushBound x) ↔
      (question_m Δ n).satisfies (η.pushBound x) := test_read_l η X B Y n x
  obtain ⟨i,hi⟩ := num_exists_l K n
  have pad : ∃ x : M.Domain, (gh_chain_m n).satisfies (ξ.pushBound x) :=
    ⟨i,(gh_chain_truth_l M ξ n i).mpr ((gh_desc_num_l K n hi).mpr (Nat.le_refl _))⟩
  change (M.mem Y B ∧ (((∃ x : M.Domain, M.mem x X ∧ (test_m Δ n).satisfies (ξ.pushBound x)) →
    ∃ x : M.Domain, M.mem x Y ∧ (test_m Δ n).satisfies (ξ.pushBound x)) ∧
      ∃ x : M.Domain, (gh_chain_m n).satisfies (ξ.pushBound x))) ↔ _
  simp only [same,pad,and_true]

/-- 在每个由 ℒ 的标准公式和同一参数列切出的非空部分中，命中一个元素。 -/
defₛ TestCover_l (η : FirstOrder.Env (model_l M) [] Δ) (X Y : M.Domain) : Prop :=
  ∀ φ : FirstOrder.Formula ℒ [s] Δ,
    (∃ x, M.mem x X ∧ φ.satisfies (η.pushBound x)) →
    ∃ x, M.mem x Y ∧ φ.satisfies (η.pushBound x)

/-- 有限可实现性在外部对列表归纳，每步只向内部集合插入一个元素。 -/
private theorem finite_l (Z : M.Models ZF) {ω} (hw : M.IsOmega ω)
    (I : kpair_convention_l.Interpretation M)
    (η : FirstOrder.Env (model_l M) [] Δ) (X : M.Domain)
    (l : List (OpenFormula ℒ (s :: s :: s :: Δ)))
    (h : ∀ φ ∈ l, ∃ n, φ = ask_m Δ n) :
    ∃ Y, M.MemberSubset Y X ∧ Finite_d I ω Y ∧
      ∀ φ ∈ l, ∃ n, φ = ask_m Δ n ∧
        ((∃ x, M.mem x X ∧ (question_m Δ n).satisfies (η.pushBound x)) →
          ∃ x, M.mem x Y ∧ (question_m Δ n).satisfies (η.pushBound x)) := by
  induction l with
  | nil =>
    obtain ⟨o,ho,_⟩ := hw.1.1
    exact ⟨o,fun x m => (ho x m).elim,ZF.finite_empty_l I Z hw ho,fun _ hm => nomatch hm⟩
  | cons φ l ih =>
    obtain ⟨n,rfl⟩ := h _ List.mem_cons_self
    obtain ⟨Y,sub,fin,hits⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    by_cases test : ∃ x, M.mem x X ∧ (question_m Δ n).satisfies (η.pushBound x)
    · obtain ⟨x,hx,ok⟩ := test
      letₛ D := ⟪Y ∪ {x}⟫
      refine ⟨D,?_,ZF.finite_insert_l I Z hw fin hD,?_⟩
      · intro i hi
        rcases (hD i).mp hi with m | rfl
        · exact sub _ m
        · exact hx
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | ht
        · exact ⟨n,rfl,fun _ => ⟨x,(hD x).mpr (Or.inr rfl),ok⟩⟩
        obtain ⟨j,e,hit⟩ := hits _ ht
        refine ⟨j,e,fun yes => ?_⟩
        obtain ⟨y,my,hy⟩ := hit yes
        exact ⟨y,(hD y).mpr (Or.inl my),hy⟩
    · refine ⟨Y,sub,fin,?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | ht
      · exact ⟨n,rfl,fun y => (test y).elim⟩
      · exact hits _ ht

/-- 可计算饱和模型内部的一份有限表，同时响应带指定参数的全部标准一阶测试。 -/
theoremₛ cover_l (Z : M.Models ZF) {ω} (hw : M.IsOmega ω)
    (I : kpair_convention_l.Interpretation M)
    (sat : Mv_saturated_d (model_l M))
    (η : FirstOrder.Env (model_l M) [] Δ) (X : M.Domain) :
    ∃ Y, M.MemberSubset Y X ∧ Finite_d I ω Y ∧ TestCover_l η X Y := by
  letₛ B := ⟪Y ∈ 𝒫(X) | Finite_d(ω,Y)⟫ using I
  let ξ := (η.pushFree (sort := s) X).pushFree (sort := s) B
  obtain ⟨Y,answer⟩ := sat _ ξ (fun φ => ∃ n, φ = ask_m Δ n) (rec_l Δ) (by
    intro l mem
    obtain ⟨D,sub,fin,hit⟩ := finite_l Z hw I η X l mem
    refine ⟨D,fun φ h => ?_⟩
    obtain ⟨n,rfl,ans⟩ := hit φ h
    exact (read_l (ZF.modelsKP Z) η X B D n).mpr ⟨(hB D).mpr ⟨sub,fin⟩,ans⟩)
  have all n := (read_l (ZF.modelsKP Z) η X B Y n).mp (answer _ ⟨n,rfl⟩)
  obtain ⟨sub,fin⟩ := (hB Y).mp (all 0).1
  refine ⟨Y,sub,fin,fun φ => ?_⟩
  simpa only [question_code_l] using (all (enc φ)).2

end FiniteTests
end YesMetaZFC.SetTheory.Multiverse

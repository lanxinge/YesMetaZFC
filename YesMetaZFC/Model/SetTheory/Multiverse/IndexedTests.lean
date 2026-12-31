import YesMetaZFC.Model.SetTheory.Multiverse.TestBinding

/-! # 用标准下标识别全部可定义的单项

在模型内用关系 R 编号。每个标准下标要求该行准确反映一次测试
是否有唯一解。有多个解时保留其中两个即可，因而有限可实现性不使用真谓词。
-/
namespace YesMetaZFC.SetTheory.Multiverse.FiniteTests
open Definitional.Project Internal FirstOrderSemantics Tests
open Logic FirstOrder Automation.SyntaxNatCoding Arithmetic.Recursive
universe u
local_alias "s" => SetSort.set
local_alias "enc" => formula_encode pure_symbols_l
local_alias "bp" => FirstOrder.NatPairing.pair
attribute [local implicit_reducible] SetTheory.signature
attribute [local irreducible] question_m test_m gh_words_l
variable {M : SetTheory.Structure.{u}} {Γ Δ : SortContext ℒ}

private noncomputable def two_m : {f : Definitional.Project.Formula 1 3 // f.FreeClosed} :=
  ⟨set! (i R X) ⟪∃ x y, x ∈ X ∧ y ∈ X ∧ ¬ (x = y) ∧ ⟨i,x⟩[kpair_convention_l] ∈ R ∧
    ⟨i,y⟩[kpair_convention_l] ∈ R⟫, by closedₛ⟩

private theorem two_l (h : Extensional M) (I : kpair_convention_l.Interpretation M)
    (η : FirstOrder.Env (model_l M) Γ Δ) (p q r : FirstOrder.Term ℒ Γ Δ s) :
    (bind_m two_m p q r).satisfies η ↔
      ∃ x y, M.mem x (r.eval η) ∧ M.mem y (r.eval η) ∧ x ≠ y ∧
        M.PairMember I (p.eval η) x (q.eval η) ∧ M.PairMember I (p.eval η) y (q.eval η) := by
  rw [bind_l h]
  simp only [two_m, Definitional.Project.Formula.satisfies_exists_iff,
    Definitional.Project.Formula.satisfies_conj_iff,Definitional.Project.Formula.satisfies_mem_iff,
    Definitional.Project.Formula.satisfies_neg_iff,Definitional.Project.Formula.satisfies_extensionalEq_iff_eq h,
    Definitional.Project.Formula.satisfies_orderedPairMem_iff I]
  rfl

/-- 只对标准 n 编译公式，内部下标由一对隶属链长度界识别。 -/
private noncomputable def at_m (W : Variable Δ s) (φ : FirstOrder.Formula ℒ (s :: Γ) Δ) (n : Nat) :
    FirstOrder.Formula ℒ Γ Δ :=
  .existsE s (.conj (gh_mem_m (.bvar .here) (.fvar W))
    (.conj φ (.conj (.neg (gh_chain_m (n+1))) (gh_chain_m n))))

private theorem at_l (K : M.Models KP) (η : FirstOrder.Env (model_l M) Γ Δ) (W : Variable Δ s)
    (φ : FirstOrder.Formula ℒ (s :: Γ) Δ) {n : Nat} {i : M.Domain}
    (hw : M.IsOmega (η.freeVal W)) (hi : Num_d n i) :
    (at_m W φ n).satisfies η ↔ φ.satisfies (η.pushBound i) := by
  change (∃ x : M.Domain, M.mem x (η.freeVal W) ∧ φ.satisfies (η.pushBound x) ∧
    ¬(gh_chain_m (n+1)).satisfies (η.pushBound (sort := s) x) ∧
      (gh_chain_m n).satisfies (η.pushBound (sort := s) x)) ↔ _
  constructor
  · rintro ⟨x,xw,h,no,yes⟩
    have nx := (gh_chain_truth_l M η n x).mp yes
    have less : ¬ Gh_desc_d M (n+1) x := fun d => no ((gh_chain_truth_l M η _ _).mpr d)
    have hx : Num_d n x := by
      by_cases std : Std_d x
      · obtain ⟨j,nj⟩ := std
        have lo := (gh_desc_num_l K n nj).mp nx
        have upper : ¬ n+1 ≤ j := fun h => less ((gh_desc_num_l K _ nj).mpr h)
        exact (show j = n by omega) ▸ nj
      · exact (less ⟨i,ns_above_l K hw xw std ⟨n,hi⟩,
          (gh_desc_num_l K n hi).mpr (Nat.le_refl _)⟩).elim
    exact num_unique_l K.1 hx hi ▸ h
  · intro h
    exact ⟨i,num_mem_l K.1 hw hi,h,
      fun q => Nat.not_succ_le_self n ((gh_desc_num_l K _ hi).mp ((gh_chain_truth_l M η _ _).mp q)),
      (gh_chain_truth_l M η _ _).mpr ((gh_desc_num_l K n hi).mpr (Nat.le_refl _))⟩

private noncomputable def get_m (Δ : SortContext ℒ) (n : Nat) :
    FirstOrder.Formula ℒ [s] (s :: s :: s :: Δ) :=
  at_m (.there .here) (bind_m pair_m (.bvar .here) (.bvar (.there .here)) (.fvar .here)) n

private noncomputable def predicate_m (Δ : SortContext ℒ) (n : Nat) :
    FirstOrder.Formula ℒ [s] (s :: s :: s :: Δ) :=
  .conj (gh_mem_m (.bvar .here) (.fvar (.there (.there .here)))) (test_m Δ n)

private noncomputable def spec_m (Δ : SortContext ℒ) (n : Nat) :
    OpenFormula ℒ (s :: s :: s :: Δ) :=
  .disj (.forallE s (.iff (get_m Δ n) (predicate_m Δ n)))
    (.conj (.forallE s (.imp (get_m Δ n) (predicate_m Δ n)))
      (at_m (.there .here) (bind_m two_m (.bvar .here) (.fvar .here) (.fvar (.there (.there .here)))) n))

private noncomputable def tag_l (t x y : Nat) := bp t (bp x y)
private theorem rec_tag_l (t) {f g} (a : Rec_d f) (b : Rec_d g) :
    Rec_d (fun n => tag_l t (f n) (g n)) :=
  GhSyntax.rec_pair_l (.const_m _) (GhSyntax.rec_pair_l a b)
private theorem tag_lt_l (t x y) : y < tag_l t x y :=
  Nat.lt_trans (GhSyntax.pair_grows_l _ _) (GhSyntax.pair_grows_l _ _)

private theorem at_rec_l (W : Variable Δ s) (φ : FirstOrder.Formula ℒ (s :: Γ) Δ) :
    Rec_d (fun n => enc (at_m W φ n)) ∧ ∀ n, n ≤ enc (at_m W φ n) := by
  let U := enc (gh_mem_m (.bvar (.here : Variable (s :: Γ) s)) (.fvar W))
  have eq n : enc (at_m W φ n) = tag_l 10 0 (tag_l 5 U (tag_l 5 (enc φ)
      (tag_l 5 (bp 4 (gh_words_l (n+1))) (gh_words_l n)))) := by
    rw [← gh_chain_code_l (Γ := Γ) (Δ := Δ),← gh_chain_code_l (Γ := Γ) (Δ := Δ)]
    rfl
  constructor
  · simp only [eq]
    have hw : Rec_d gh_words_l := .prim_m gh_words_pr_l
    exact rec_tag_l 10 (.const_m _) (rec_tag_l 5 (.const_m _) (rec_tag_l 5 (.const_m _)
      (rec_tag_l 5 (GhSyntax.rec_pair_l (.const_m 4) (hw.comp_m (.prim_m .succ))) hw)))
  · intro n
    rw [eq]
    exact Nat.le_trans (gh_words_grow_l _) (Nat.le_of_lt (Nat.lt_trans (tag_lt_l _ _ _)
      (Nat.lt_trans (tag_lt_l _ _ _) (Nat.lt_trans (tag_lt_l _ _ _) (tag_lt_l _ _ _)))))

private theorem spec_rec_l (Δ : SortContext ℒ) :
    RecSet_d (fun k => ∃ φ, (∃ n, φ = spec_m Δ n) ∧ enc φ = k) := by
  let V := s :: s :: s :: Δ
  let u := bind_m (Γ := [s]) (Δ := V) two_m (.bvar .here) (.fvar .here)
    (.fvar (.there (.there .here)))
  have right := at_rec_l (.there .here) u
  have left : Rec_d (fun n => enc (get_m Δ n)) := (at_rec_l _ _).1
  let U := enc (gh_mem_m (Γ := [s]) (Δ := V) (.bvar .here) (.fvar (.there (.there .here))))
  have body : Rec_d (fun n => enc (predicate_m Δ n)) := rec_tag_l 5 (.const_m U) (test_rec_l Δ)
  let last n := enc (at_m (.there .here) u n)
  have eq n : enc (spec_m Δ n) = tag_l 6
      (tag_l 9 0 (tag_l 8 (enc (get_m Δ n)) (enc (predicate_m Δ n))))
      (tag_l 5 (tag_l 9 0 (tag_l 7 (enc (get_m Δ n)) (enc (predicate_m Δ n)))) (last n)) := rfl
  have comp : Rec_d (fun n => enc (spec_m Δ n)) := by
    simp only [eq]
    exact rec_tag_l 6 (rec_tag_l 9 (.const_m _) (rec_tag_l 8 left body))
      (rec_tag_l 5 (rec_tag_l 9 (.const_m _) (rec_tag_l 7 left body)) right.1)
  have grow n : n ≤ enc (spec_m Δ n) := by
    rw [eq]
    exact Nat.le_trans (right.2 n) (Nat.le_of_lt (Nat.lt_trans (tag_lt_l _ _ _) (tag_lt_l _ _ _)))
  exact (GhSyntax.rec_range_l comp grow).congr_m
    (fun k => ⟨fun ⟨n,h⟩ => ⟨_,⟨n,rfl⟩,h⟩,fun ⟨_,⟨n,rfl⟩,h⟩ => ⟨n,h⟩⟩)

/-- 第一种情形全部记录。第二种情形只保留真的解，且至少有两个。 -/
private def Good (X : M.Domain) (P C : M.Domain → Prop) : Prop :=
  (∀ x, C x ↔ M.mem x X ∧ P x) ∨
  ((∀ x, C x → M.mem x X ∧ P x) ∧
    ∃ x y, M.mem x X ∧ M.mem y X ∧ x ≠ y ∧ C x ∧ C y)

private theorem spec_l (K : M.Models KP) {ω i} (hw : M.IsOmega ω)
    (I : kpair_convention_l.Interpretation M) (η : FirstOrder.Env (model_l M) [] Δ)
    (X R : M.Domain) {n} (hi : Num_d n i) :
    (spec_m Δ n).satisfies (((η.pushFree X).pushFree ω).pushFree R) ↔
    Good X (fun x => (question_m Δ n).satisfies (η.pushBound x))
      (fun x => M.PairMember I i x R) := by
  let ξ := (((η.pushFree (sort := s) X).pushFree (sort := s) ω).pushFree (sort := s) R)
  let V := s :: s :: s :: Δ
  let u := bind_m (Γ := [s]) (Δ := V) two_m (.bvar .here) (.fvar .here)
    (.fvar (.there (.there .here)))
  have hit (x : M.Domain) :
      (get_m Δ n).satisfies (ξ.pushBound x) ↔ M.PairMember I i x R :=
    (at_l K (ξ.pushBound x) (.there .here) _ hw hi).trans (pair_l K.1 I _ _ _ _)
  have read (x : M.Domain) :
      (predicate_m Δ n).satisfies (ξ.pushBound x) ↔
        M.mem x X ∧ (question_m Δ n).satisfies (η.pushBound x) :=
    and_congr Iff.rfl (test_read_l η X ω R n x)
  have two : (at_m (.there .here) u n).satisfies ξ ↔
      ∃ x y, M.mem x X ∧ M.mem y X ∧ x ≠ y ∧ M.PairMember I i x R ∧ M.PairMember I i y R :=
    (at_l K ξ (.there .here) u hw hi).trans (two_l K.1 I _ _ _ _)
  change ((∀ x : M.Domain, (get_m Δ n).satisfies (ξ.pushBound x) ↔
      (predicate_m Δ n).satisfies (ξ.pushBound x)) ∨
      ((∀ x : M.Domain, (get_m Δ n).satisfies (ξ.pushBound x) →
        (predicate_m Δ n).satisfies (ξ.pushBound x)) ∧
          (at_m (.there .here) u n).satisfies ξ)) ↔ _
  simp only [hit,read,two,Good]

private theorem small_answer_l (Z : M.Models ZF) (X : M.Domain) (P : M.Domain → Prop) :
    ∃ Y, Good X P (fun x => M.mem x Y) := by
  by_cases a : ∃ x, M.mem x X ∧ P x
  · obtain ⟨x,hx,px⟩ := a
    by_cases b : ∃ y, M.mem y X ∧ P y ∧ x ≠ y
    · obtain ⟨y,hy,py,ne⟩ := b
      letₛ Y := ⟪{x,y}⟫
      refine ⟨Y,Or.inr ⟨?_,x,y,hx,hy,ne,(hY _).mpr (Or.inl rfl),(hY _).mpr (Or.inr rfl)⟩⟩
      intro z hz
      rcases (hY _).mp hz with rfl | rfl
      · exact ⟨hx,px⟩
      · exact ⟨hy,py⟩
    · letₛ Y := ⟪{x}⟫
      refine ⟨Y,Or.inl (fun y => (hY y).trans ⟨fun e => e.symm ▸ ⟨hx,px⟩,?_⟩)⟩
      exact fun h => Classical.byContradiction fun ne => b ⟨y,h.1,h.2,Ne.symm ne⟩
  · letₛ Y := ⟪∅[M]⟫
    exact ⟨Y,Or.inl (fun y => iff_of_false (hY y) (fun p => a ⟨y,p⟩))⟩

private theorem good_sub_l {X : M.Domain} {P C : M.Domain → Prop}
    (h : Good X P C) (x) (hx : C x) : M.mem x X :=
  h.elim (fun all => ((all x).mp hx).1) (fun two => (two.1 x hx).1)

private theorem finite_spec_l (Z : M.Models ZF) {ω} (hw : M.IsOmega ω)
    (I : kpair_convention_l.Interpretation M) (η : FirstOrder.Env (model_l M) [] Δ)
    (X : M.Domain) (l : List Nat) :
    ∃ R, ∀ n ∈ l, ∀ i, Num_d n i →
      Good X (fun x => (question_m Δ n).satisfies (η.pushBound x)) (fun x => M.PairMember I i x R) := by
  have K := ZF.modelsKP Z
  induction l with
  | nil => exact ⟨X,fun _ h => nomatch h⟩
  | cons n l ih =>
    obtain ⟨R,old⟩ := ih
    obtain ⟨i,hi⟩ := num_exists_l K n
    obtain ⟨Y,hY⟩ := small_answer_l Z X (fun x => (question_m Δ n).satisfies (η.pushBound x))
    letₛ T := ⟪j,x ∈ (ω ∪ X as V) | (j = i ∧ x ∈ Y) ∨ (¬ (j = i) ∧ ⟨j,x⟩[_] ∈ R)⟫ using I with hT,read
    refine ⟨T,?_⟩
    intro m member j hj
    have v := (hV _).mpr (Or.inl (num_mem_l K.1 hw hj))
    by_cases ji : j = i
    · subst j
      have mn := num_injective_l K hj hi
      subst m
      have eq : (fun x => M.PairMember I i x T) = (fun x => M.mem x Y) := by
        funext x
        apply propext
        exact (read i x).trans ⟨fun h => (h.2.2.resolve_right (fun q => q.1 rfl)).2,
          fun h => ⟨v,(hV x).mpr (Or.inr (good_sub_l hY x h)),Or.inl ⟨rfl,h⟩⟩⟩
      rw [eq]
      exact hY
    · have tail : m ∈ l := (List.mem_cons.mp member).resolve_left (fun e => ji
        (num_unique_l K.1 hj (e.symm ▸ hi)))
      have was := old m tail j hj
      have eq : (fun x => M.PairMember I j x T) = (fun x => M.PairMember I j x R) := by
        funext x
        apply propext
        exact (read j x).trans ⟨fun h => (h.2.2.resolve_left (fun q => ji q.1)).2,
          fun h => ⟨v,(hV x).mpr (Or.inr (good_sub_l was x h)),Or.inr ⟨ji,h⟩⟩⟩
      rw [eq]
      exact was

/-- R 的第 i 行恰有一个元素，并且就是 x。 -/
defₛ Single_l (I : kpair_convention_l.Interpretation M) (R i x : M.Domain) : Prop :=
  M.PairMember I i x R ∧ ∀ y, M.PairMember I i y R → y = x

/-- 标准编号的单元素行正好列出 X 内全部带给定参数的可定义元素。
非标准编号没有外部正确性要求。 -/
theoremₛ indexed_l (Z : M.Models ZF) {ω} (hw : M.IsOmega ω)
    (I : kpair_convention_l.Interpretation M) (sat : Mv_saturated_d (model_l M))
    (η : FirstOrder.Env (model_l M) [] Δ) (X : M.Domain) :
    ∃ R, ∀ x, (∃ i, Std_d i ∧ Single_l I R i x) ↔
      M.mem x X ∧ ∃ φ : FirstOrder.Formula ℒ [s] Δ,
        φ.satisfies (η.pushBound x) ∧ ∀ y, M.mem y X → φ.satisfies (η.pushBound y) → y = x := by
  let K := ZF.modelsKP Z
  let ξ := (η.pushFree (sort := s) X).pushFree (sort := s) ω
  obtain ⟨R,ans⟩ := sat _ ξ (fun φ => ∃ n, φ = spec_m Δ n) (spec_rec_l Δ) (by
    intro l member
    have pack : ∃ L : List Nat, l = L.map (spec_m Δ) := by
      induction l with
      | nil => exact ⟨List.nil,rfl⟩
      | cons a l ih =>
        obtain ⟨j,rfl⟩ := member a List.mem_cons_self
        obtain ⟨L,rfl⟩ := ih (fun q h => member q (List.mem_cons_of_mem _ h))
        exact ⟨j :: L,rfl⟩
    obtain ⟨L,rfl⟩ := pack
    obtain ⟨T,meet⟩ := finite_spec_l Z hw I η X L
    refine ⟨T,fun q h => ?_⟩
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,hi⟩ := num_exists_l K n
    exact (spec_l K hw I η X T hi).mpr (meet n hn i hi))
  have ok {n : Nat} {i : M.Domain} (h : Num_d n i) :
      Good X (fun x => (question_m Δ n).satisfies (η.pushBound x)) (fun x => M.PairMember I i x R) :=
    (spec_l K hw I η X R h).mp (ans _ ⟨n,rfl⟩)
  refine ⟨R,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨i,⟨n,hi⟩,one⟩
    rcases ok hi with exact' | ⟨_,y,z,_,_,ne,u,v⟩
    · have h := (exact' x).mp one.1
      refine ⟨h.1,question_m Δ n,?_,?_⟩
      · exact h.2
      · intro y hy py
        exact one.2 y ((exact' y).mpr ⟨hy,py⟩)
    · exact (ne ((one.2 y u).trans (one.2 z v).symm)).elim
  · rintro ⟨hx,φ,p,uniq⟩
    obtain ⟨i,hi⟩ := num_exists_l K (enc φ)
    have answer := ok hi
    rw [question_code_l] at answer
    rcases answer with entry | ⟨sol,y,z,_,_,ne,u,v⟩
    · exact ⟨i,⟨enc φ,hi⟩,(entry x).mpr ⟨hx,p⟩,fun y h =>
        uniq y ((entry _).mp h).1 ((entry _).mp h).2⟩
    · exact (ne ((uniq y (sol _ u).1 (sol _ u).2).trans (uniq z (sol _ v).1 (sol _ v).2).symm)).elim

end YesMetaZFC.SetTheory.Multiverse.FiniteTests

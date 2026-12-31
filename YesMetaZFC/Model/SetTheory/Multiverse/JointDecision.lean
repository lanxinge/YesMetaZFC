import YesMetaZFC.Model.SetTheory.Multiverse.FiniteTests
import YesMetaZFC.Model.Forcing.Truth.Truth
import YesMetaZFC.Model.Forcing.Extension.Choice

/-! # 可计算饱和地模型中，一次决定同一名称组的全部标准公式

固定有限参数列后，所有可定义条件子集都进入一份模型内部有限族。
再在地模型中作有限插入归纳，找到同时判定泛滤是否碰到其中每个集合的条件。
不假设模型内部的自然数外部标准，也没有一张内部的全宇宙真值表。
-/
namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project Internal FirstOrderSemantics Model.Forcing.Internal
open Logic FirstOrder
universe u
attribute [local implicit_reducible] SetTheory.signature
local_alias "s" => SetSort.set
variable {M : SetTheory.Structure.{u}} {n : Nat}

namespace Joint
private theorem index_l (i : Fin n) : (fo_bound_variable i).index = i.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change (fo_bound_variable j).index + 1 = j.val + 1
      rw [ih]

private noncomputable def params_l (ρ : SetTheory.Env M n) (B : M.Domain) :
    FirstOrder.Env (model_l M) [] (s :: fo_bound_context n) :=
  let η : FirstOrder.Env (model_l M) [] (fo_bound_context n) :=
    ⟨(fun i => nomatch i),fun {sort} i => by
      cases sort
      exact ρ.bound ⟨i.index,by simpa only [fo_bound_context,List.length_replicate,Variable.position] using i.position.isLt⟩⟩
  η.pushFree B

private noncomputable def args_m (n : Nat) : Substitution ℒ (fo_bound_context (n+1)) []
    [s,s] (s :: fo_bound_context n) :=
  .map (fun i => match i with
    | .here => .bvar .here
    | .there j => .fvar (.there j)) VariableSubstitution.empty

private noncomputable def tests_m (φ : Definitional.Project.Formula 1 (n+1)) (fc : φ.FreeClosed) :
    FirstOrder.Formula ℒ [s] (s :: fo_bound_context n) :=
  .forallE s (.iff (gh_mem_m (.bvar .here) (.bvar (.there .here)))
    (.conj (gh_mem_m (.bvar .here) (.fvar .here)) ((fo_formula φ fc).substitute (args_m n))))

private theorem tests_l (z : M.Models ZF) (ρ : SetTheory.Env M n) (B X : M.Domain)
    (φ : Definitional.Project.Formula 1 (n+1)) (fc : φ.FreeClosed) :
    (tests_m φ fc).satisfies ((params_l ρ B).pushBound X) ↔
      ∀ p, M.mem p X ↔ M.mem p B ∧ Definitional.Project.Formula.satisfies (ρ.push p) φ := by
  apply forall_congr'
  intro p
  let ξ := ((params_l ρ B).pushBound (sort := s) X).pushBound (sort := s) p
  change (M.mem p X ↔ M.mem p B ∧ ((fo_formula φ fc).substitute (args_m n)).satisfies ξ) ↔ _
  apply iff_congr Iff.rfl
  apply and_congr Iff.rfl
  apply (FirstOrder.Formula.satisfies_substitute ξ _ _).trans
  have eq := FirstOrderSemantics.formula_correct (ℳ := model_l M) z.1 φ fc
    (ξ.pullback (args_m n)) ρ.free
  have env : projectEnv (ξ.pullback (args_m n)) ρ.free = ρ.push p := by
    apply congrArg (fun b : Fin (n+1) → M.Domain => (⟨b,ρ.free⟩ : SetTheory.Env M (n+1)))
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact congrArg ρ.bound (Fin.ext (index_l j))
  rw [env] at eq
  exact eq

/-- 参数个数先固定，公式可有任意标准复杂度。 -/
theoremₛ truth_sets_l (z : M.Models ZF) {ω} (hw : M.IsOmega ω)
    (sat : Mv_saturated_d (model_l M)) (ρ : SetTheory.Env M n) (B : M.Domain) :
    ∃ Y, Finite_d (kpair_interpretation_l M z.1 (KP.exists_pair (ZF.modelsKP z))) ω Y ∧
      ∀ φ : Definitional.Project.Formula 1 (n+1), φ.FreeClosed →
        ∃ D, M.mem D Y ∧ ∀ p, M.mem p D ↔ M.mem p B ∧
          Definitional.Project.Formula.satisfies (ρ.push p) φ := by
  letₛ X := ⟪𝒫(B)⟫
  obtain ⟨Y,_,fin,cover⟩ := FiniteTests.cover_l z hw (kpair_interpretation_l M z.1 (KP.exists_pair (ZF.modelsKP z))) sat (params_l ρ B) X
  refine ⟨Y,fin,fun φ fc => ?_⟩
  obtain ⟨D,d⟩ := defined_set_l M z
    (P := fun p => Definitional.Project.Formula.satisfies (ρ.push p) φ)
    ⟨n,⟨closedₛ[fc] φ⟩,ρ,UnarySchema.read_open φ fc ρ⟩ B
  obtain ⟨S,m,h⟩ := cover (tests_m φ fc)
    ⟨D,(hX D).mpr (fun p q => ((d p).mp q).1),(tests_l z ρ B D φ fc).mpr d⟩
  exact ⟨S,m,(tests_l z ρ B S φ fc).mp h⟩

set_predicate Hit_d[M] / hit_m (B R p D) in M :=
  ⟪∃ q ∈ B, q ∈ D ∧ entry_sat_l(p,q,R)⟫

set_predicate Settled_d[M] / settled_m (B R p D) in M :=
  ⟪Hit_d(B,R,p,D) ∨ ∀ t ∈ B, entry_sat_l(t,p,R) → ¬ Hit_d(B,R,t,D)⟫

set_predicate Covered_d[M] / covered_m (B R Y) in M :=
  ⟪∀ p ∈ B, ∃ q ∈ B, entry_sat_l(q,p,R) ∧ ∀ D ∈ Y, Settled_d(B,R,q,D)⟫

variable {B R z Y p q D : M.Domain} {U V : M.Domain → Prop}
  (O : Cond_order_d M B R z)

include O in
private theorem down_l (pB : M.mem p B) (qB : M.mem q B)
    (le : Entry_d M q p R) (pD : Settled_d M B R p D) : Settled_d M B R q D := by
  rcases pD with ⟨v,vb,m,e⟩ | none
  · exact Or.inl ⟨v,vb,m,O.trans q p v qB pB vb le e⟩
  · exact Or.inr fun t tb l => none t tb (O.trans _ _ _ tb qB pB l le)

include O in
private theorem one_l (pB : M.mem p B) (D : M.Domain) :
    ∃ t, M.mem t B ∧ Entry_d M t p R ∧ Settled_d M B R t D := by
  by_cases ok : ∃ t, M.mem t B ∧ Entry_d M t p R ∧ Hit_d M B R t D
  · obtain ⟨t,tb,e,h⟩ := ok
    exact ⟨t,tb,e,Or.inl h⟩
  · exact ⟨p,pB,O.refl _ pB,Or.inr fun t tb e h => ok ⟨t,tb,e,h⟩⟩

include O in
/-- 任意内部有限多个集合的命中与否，同时在一份加强上决定。 -/
theoremₛ finite_l (Z : M.Models ZF) {ω} (hw : M.IsOmega ω)
    {I : kpair_convention_l.Interpretation M} (fin : Finite_d I ω Y) : Covered_d M B R Y := by
  let ρ : Env M 2 := (⟨fun _ => R,fun _ => R⟩ : Env M 1).push B
  let φ : UnarySchema 2 := {code := closedₛ covered_m (.bound 1) (.bound 2) .newest}
  have rd (T : M.Domain) : φ.denote ρ T ↔ Covered_d M B R T := by
    simp only [schema_eval,φ,covered_sat_l Z.1]
    rfl
  apply (rd _).mp
  refine ZF.finite_ind_l I Z hw φ ρ ?_ ?_ Y fin
  · intro e empty
    exact (rd _).mpr (fun a ab => ⟨a,ab,O.refl _ ab,fun x xe => (empty x xe).elim⟩)
  · intro X d T _ old ins
    apply (rd _).mpr
    intro a ab
    obtain ⟨b,bb,ba,get⟩ := (rd _).mp old a ab
    obtain ⟨c,cb,l,y⟩ := one_l O bb d
    refine ⟨c,cb,O.trans c b a cb bb ab l ba,?_⟩
    intro t tt
    rcases (ins t).mp tt with h | rfl
    · exact down_l O bb cb l (get _ h)
    · exact y

private theorem hit_iff_l (G : Generic_d M B R z U) (g : U p) (h : Settled_d M B R p D) :
    (∃ q, U q ∧ M.mem q D) ↔ Hit_d M B R p D := by
  constructor
  · rintro ⟨q,u,d⟩
    obtain ⟨t,m,tp,tq⟩ := G.directed p q g u
    exact h.resolve_right fun none => none t (G.proper _ m).1 tp ⟨q,(G.proper _ u).1,d,tq⟩
  · rintro ⟨q,b,d,e⟩
    exact ⟨q,G.upward p q g b e,d⟩

/-- 固定一个有限名称组，取一份地面稠密集。每个成员同时决定全部标准公式。
这里零元 B 在域外，适用于按包含序和逆包含序呈现的非零条件集。 -/
theoremₛ dense_decisions_l (Z : M.Models ZF) {ω} (hw : M.IsOmega ω)
    (sat : Mv_saturated_d (model_l M)) (L : Cond_order_d M B R B)
    (ρ : Env M n) :
    ∃ A, (∀ p, M.mem p B → ∃ q, M.mem q B ∧ Entry_d M q p R ∧ M.mem q A) ∧
      ∀ q, M.mem q A → ∀ {U V}, Generic_d M B R B U → Generic_d M B R B V → U q → V q →
        ∀ φ : Definitional.Project.Formula 1 n, φ.FreeClosed →
          ((∃ t, U t ∧ Forces_d M B R B φ ρ t) ↔ ∃ t, V t ∧ Forces_d M B R B φ ρ t) := by
  obtain ⟨Y,fin,collect⟩ := truth_sets_l Z hw sat (((ρ.push B).push R).push B) B
  letₛ A := ⟪q ∈ B | ∀ D ∈ Y, Settled_d(B,R,q,D)⟫
  refine ⟨A,?_,?_⟩
  · intro p pb
    obtain ⟨q,qb,qp,hit⟩ := finite_l L Z hw fin p pb
    exact ⟨q,qb,qp,(hA _).mpr ⟨qb,hit⟩⟩
  intro q qa U V G H g h φ fc
  have get := ((hA q).mp qa).2
  obtain ⟨D,m,law⟩ := collect (force_code_m φ) (force_code_closed_l φ fc)
  have see {A} (a : Generic_d M B R B A) (aq : A q) :
      (∃ t, A t ∧ Forces_d M B R B φ ρ t) ↔ Hit_d M B R q D := by
    rw [← hit_iff_l a aq (get D m)]
    exact ⟨fun ⟨t,u,w⟩ => ⟨t,u,(law t).mpr ⟨(a.proper _ u).1,w⟩⟩,
      fun ⟨t,u,e⟩ => ⟨t,u,((law t).mp e).2⟩⟩
  exact (see G g).trans (see H h).symm

/-- 真值版本，名称列在地面固定，两个值环境分别取自各自的真实商模型。 -/
theoremₛ same_theory_l (Z : M.Models ZF) {ω} (hw : M.IsOmega ω)
    (sat : Mv_saturated_d (model_l M)) (L : Cond_order_d M B R B)
    (ρ : Env M n) (pB : M.mem p B) :
    ∃ q, M.mem q B ∧ Entry_d M q p R ∧
      ∀ {U V}, Generic_d M B R B U → Generic_d M B R B V → U q → V q →
        ∀ (η : Env (extension_l M Z B R B U) n) (ξ : Env (extension_l M Z B R B V) n),
        Env_val_d Z ρ η → Env_val_d Z ρ ξ →
        ∀ φ : Definitional.Project.Formula 1 n, φ.FreeClosed →
          (Definitional.Project.Formula.satisfies η φ ↔ Definitional.Project.Formula.satisfies ξ φ) := by
  obtain ⟨A,dense,same⟩ := dense_decisions_l Z hw sat L ρ
  obtain ⟨q,qb,qp,qa⟩ := dense p pB
  refine ⟨q,qb,qp,?_⟩
  intro U V G H u v η ξ a b φ fc
  exact (forcing_truth_l L Z G φ fc ρ η a).symm.trans
    ((same q qa G H u v φ fc).trans (forcing_truth_l L Z H φ fc ρ ξ b))

/-- 已经给定的任一泛滤都经过这样的条件。 -/
theoremₛ in_filter_l (Z : M.Models ZF) {ω} (hw : M.IsOmega ω)
    (sat : Mv_saturated_d (model_l M)) (L : Cond_order_d M B R B)
    (ρ : Env M n) (G : Generic_d M B R B U) :
    ∃ q, U q ∧ ∀ {V}, Generic_d M B R B V → V q →
      ∀ (η : Env (extension_l M Z B R B U) n) (ξ : Env (extension_l M Z B R B V) n),
        Env_val_d Z ρ η → Env_val_d Z ρ ξ →
        ∀ φ : Definitional.Project.Formula 1 n, φ.FreeClosed →
          (Definitional.Project.Formula.satisfies η φ ↔ Definitional.Project.Formula.satisfies ξ φ) := by
  obtain ⟨A,dense,same⟩ := dense_decisions_l Z hw sat L ρ
  obtain ⟨p,g⟩ := G.inhabited
  obtain ⟨q,u,qa⟩ := G.meets _ g A (by
    intro b e
    obtain ⟨c,cb,l,a⟩ := dense b e.1
    exact ⟨c,⟨cb,fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) B (eq ▸ cb),l⟩,a⟩)
  refine ⟨q,u,?_⟩
  intro V H v η ξ a b φ fc
  exact (forcing_truth_l L Z G φ fc ρ η a).symm.trans
    ((same q qa G H u v φ fc).trans (forcing_truth_l L Z H φ fc ρ ξ b))

end Joint
end YesMetaZFC.SetTheory.Multiverse

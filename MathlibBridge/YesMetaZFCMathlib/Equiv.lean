import YesMetaZFCMathlib.Reading
import Mathlib.Logic.Embedding.Basic

/-! # 从内部单射和双射构造 mathlib 的带结构映射

与正向函数相同，逆向函数的值由关系像给出。仅在需要一阶逆图时才构造对应的集合。
-/
namespace YesMetaZFC.SetTheory.Shallow
open Definitional.Project
universe u uA uB uC
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
variable {A B F G : M.Domain} (f : M.IsSetFunctionFromTo I F A B)
  (i : M.IsSetInjective I F) (s : M.IsSetSurjectiveOnto I F A B)

def embedding (f : M.IsSetFunctionFromTo I F A B) (i : M.IsSetInjective I F) :
    Point.{u,uA} A ↪ Point.{u,uB} B :=
  ⟨act f, (inj_l f).mp i⟩

include i in
private theorem inverse_image_l {a b} (e : M.PairMember I a b F) :
    (fun x => ∃ y, y = b ∧ M.PairMember I x y F) = (fun x => x = a) := by
  funext x
  apply propext
  simp only [exists_eq_left]
  exact ⟨fun h => i x a b h e, fun h => h.symm ▸ e⟩

def backward (i : M.IsSetInjective I F) (s : M.IsSetSurjectiveOnto I F A B)
    (q : Point.{u,uB} B) : Point.{u,uA} A := by
  refine ⟨fun x => ∃ y, q.val y ∧ M.PairMember I x y F, ?_⟩
  obtain ⟨b, hb, h⟩ := q.property
  obtain ⟨a, ha, e⟩ := s b hb
  rw [h]
  exact ⟨a, ha, inverse_image_l i e⟩

theorem backward_l {a b} (ha : M.mem a A) (hb : M.mem b B) (e : M.PairMember I a b F) :
    backward.{u,uA,uB} i s (pt hb) = pt ha :=
  Point.ext (inverse_image_l i e)

def equivalence (f : M.IsSetFunctionFromTo I F A B) (i : M.IsSetInjective I F)
    (s : M.IsSetSurjectiveOnto I F A B) : Point.{u,uA} A ≃ Point.{u,uB} B where
  toFun := act f
  invFun := backward i s
  left_inv p := by
    obtain ⟨a, ha, rfl⟩ := pt_cases_l p
    obtain ⟨b, hb, e⟩ := f.2.2 a ha
    rw [(edge_l f ha hb).mp e]
    exact backward_l i s ha hb e
  right_inv q := by
    obtain ⟨b, hb, rfl⟩ := pt_cases_l q
    obtain ⟨a, ha, e⟩ := s b hb
    rw [backward_l i s ha hb e]
    exact (edge_l f ha hb).mp e

theorem inverse_l (g : M.IsSetFunctionFromTo I G B A) (r : Reverse_d I G F) :
    Maps I G (equivalence.{u,uA,uB} f i s).symm := by
  refine ⟨g, ?_⟩
  funext q
  obtain ⟨b, hb, rfl⟩ := pt_cases_l q
  obtain ⟨a, ha, e⟩ := s b hb
  exact ((edge_l.{u,uB,uA} g hb ha).mp ((r a b).mpr e)).trans (backward_l.{u,uA,uB} i s ha hb e).symm

/-- 只比较同一对端点、同一编码的函数。 -/
theorem Maps.eq_l {u v : Point.{u,uA} A → Point.{u,uB} B} (r : Maps I F u) (q : Maps I G v)
    (h : Extensional M) : F = G ↔ u = v := by
  rw [← r.value, ← q.value]
  constructor
  · rintro rfl
    rfl
  · intro he
    apply Structure.IsSetRelation.eq_of_pairMember_iff h r.graph.1.1 q.graph.1.1
    intro x y
    constructor
    · intro xy
      have a := r.graph.input_mem_of_pairMember xy
      have b := r.graph.output_mem_of_pairMember xy
      exact (edge_l q.graph a b).mpr (he ▸ (edge_l r.graph a b).mp xy)
    · intro xy
      have a := q.graph.input_mem_of_pairMember xy
      have b := q.graph.output_mem_of_pairMember xy
      exact (edge_l r.graph a b).mpr (he.symm ▸ (edge_l q.graph a b).mp xy)

end YesMetaZFC.SetTheory.Shallow

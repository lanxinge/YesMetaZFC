import YesMetaZFC.SetTheory.Ord.CardinalTail
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.LargeMeasureOrder

/-! # 固定首段、略去区间 [a,b) 的序数移位
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
  {κ a b f g x y i j : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z

/-- 首段逐点不动，余段由保序性和满射到 [b,κ) 唯一决定。 -/
set_predicate Ot_shift_d / ot_shift_m[𝒞] (κ a b f) in M using I :=
  ⟪a ∈ b ∧ b ∈ κ ∧ Formula.satisfies_isFunctionFromTo_iff(f,κ,κ) ∧
    (∀ i ∈ a, Formula.satisfies_orderedPairMem_iff(i,i,f)) ∧ Formula.satisfies_orderedPairMem_iff(a,b,f) ∧
    (∀ i j x y, Formula.satisfies_orderedPairMem_iff(i,x,f) → Formula.satisfies_orderedPairMem_iff(j,y,f) → (i ∈ j ↔ x ∈ y)) ∧
    ∀ y ∈ κ, b ∈ y → ∃ x, Formula.satisfies_orderedPairMem_iff(x,y,f)⟫

namespace Ot_shift_d
variable (s : Ot_shift_d I κ a b f)
include s

theoremₛ map_l : M.IsSetFunctionFromTo I f κ κ := s.2.2.1
theoremₛ fix_l (ia : M.mem i a) : M.PairMember I i i f := s.2.2.2.1 i ia
theoremₛ move_l : M.PairMember I a b f := s.2.2.2.2.1
theoremₛ order_l (ix : M.PairMember I i x f) (jy : M.PairMember I j y f) :
    M.mem i j ↔ M.mem x y := s.2.2.2.2.2.1 i j x y ix jy
theoremₛ onto_l (yk : M.mem y κ) (by' : M.mem b y) : ∃ x, M.PairMember I x y f :=
  s.2.2.2.2.2.2 y yk by'

variable (ok : M.IsOrdinal κ)
include Z ok

theoremₛ no_drop_l .. (ix) : ¬ M.mem x i :=
  LargeCardinal.nm_no_drop_l I Z ok (s.map_l I) (fun _ _ _ _ h ix jy => (s.order_l I ix jy).mp h) i x ix

theoremₛ inject_l : M.IsSetInjectionFromTo I f κ κ := by
  refine ⟨s.map_l I, fun i j x ix jx => ?_⟩
  have fn := s.map_l I
  rcases ok.compare_eq_l Z.1 (fn.input_mem_of_pairMember ix) (fn.input_mem_of_pairMember jx) with eq | lt | gt
  · exact eq
  · exact (KP.mem_irrefl_d k x ((s.order_l I ix jx).mp lt)).elim
  · exact (KP.mem_irrefl_d k x ((s.order_l I jx ix).mp gt)).elim

theoremₛ unique_l (t : Ot_shift_d I κ a b g) : f = g := by
  have left := s.map_l I
  have right := t.map_l I
  have same (x : M.Domain) (xk : M.mem x κ) :
      ∀ y z, M.PairMember I x y f → M.PairMember I x z g → y = z := by
    obtainₛ D, read := ⟪i ∈ κ | ∃ y z, ⟨i,y⟩[_] ∈ f ∧ ⟨i,z⟩[_] ∈ g ∧ y ≠ z⟫ using I
    intro y z xy xz
    apply Classical.byContradiction
    intro neq
    obtain_dep ⟨i, id', min⟩ := KP.mem_minimal_exists_d k ⟨x, (read x).mpr ⟨xk,y,z,xy,xz,neq⟩⟩
    obtain_dep ⟨ik, u, v, iu, iv, diff⟩ := (read i).mp id'
    have ih j (ji : M.mem j i) r w (jr : M.PairMember I j r f) (jw : M.PairMember I j w g) : r = w :=
      Classical.byContradiction fun ne => min j ((read j).mpr
        ⟨left.input_mem_of_pairMember jr,r,w,jr,jw,ne⟩) ji
    have ak := ok.transitive b s.2.1 a s.1
    apply diff
    rcases ok.compare_eq_l Z.1 ik ak with rfl | lt | gt
    · exact (left.1.2 _ _ _ iu (s.move_l I)).trans (right.1.2 _ _ _ (t.move_l I) iv)
    · exact (left.1.2 _ _ _ iu (s.fix_l I lt)).trans (right.1.2 _ _ _ (t.fix_l I lt) iv)
    have uk := left.output_mem_of_pairMember iu
    have vk := right.output_mem_of_pairMember iv
    rcases ok.compare_eq_l Z.1 uk vk with eq | lt | gt'
    · exact eq
    · obtain_dep ⟨j, ju⟩ := t.onto_l I uk ((s.order_l I (s.move_l I) iu).mp gt)
      have ji := (t.order_l I ju iv).mpr lt
      obtain_dep ⟨w, _, jw⟩ := left.2.2 j (right.input_mem_of_pairMember ju)
      exact (KP.mem_irrefl_d k u (ih j ji w u jw ju ▸ (s.order_l I jw iu).mp ji)).elim
    · obtain_dep ⟨j, jv⟩ := s.onto_l I vk ((t.order_l I (t.move_l I) iv).mp gt)
      have ji := (s.order_l I jv iu).mpr gt'
      obtain_dep ⟨w, _, jw⟩ := right.2.2 j (left.input_mem_of_pairMember jv)
      exact (KP.mem_irrefl_d k v ((ih j ji v w jv jw).symm ▸ (t.order_l I jw iv).mp ji)).elim
  apply left.1.1.eq_of_pairMember_iff Z.1 right.1.1
  intro i u
  constructor
  · intro iu
    have ik := left.input_mem_of_pairMember iu
    obtain_dep ⟨v, _, iv⟩ := right.2.2 i ik
    exact (same i ik u v iu iv).symm ▸ iv
  · intro iu
    have ik := right.input_mem_of_pairMember iu
    obtain_dep ⟨v, _, iv⟩ := left.2.2 i ik
    exact same i ik v u iv iu ▸ iv

/-- 先跳到 q，再从较低的 a 跳到 b，两次操作等于一次跳到 f(q)。 -/
theoremₛ comp_l {d q t} (r : Ot_shift_d I κ d q g) (da : d = a ∨ M.mem d a)
    (aq : a = q ∨ M.mem a q) (qt : M.PairMember I q t f) :
    ∃ h, Ot_shift_d I κ d t h ∧ ∀ i z, M.PairMember I i z h ↔
      M.mem i κ ∧ ∃ y, M.PairMember I i y g ∧ M.PairMember I y z f := by
  have fn := s.map_l I
  have gn := r.map_l I
  have tk := fn.output_mem_of_pairMember qt
  have bt : b = t ∨ M.mem b t := aq.imp
    (fun (eq : a = q) => fn.1.2 a b t (s.move_l I) (eq.symm ▸ qt)) (s.order_l I (s.move_l I) qt).mp
  have lt : M.mem d t := by
    rcases ok.compare_eq_l Z.1 r.2.1 tk with eq | lt | gt
    · exact eq ▸ r.1
    · exact (ok.mem tk).transitive q lt d r.1
    · exact (s.no_drop_l I Z ok qt gt).elim
  obtainₛ h, hn, read := ⟪f ∘ g⟫ via gn, fn
  refine ⟨h, ⟨lt, tk, hn, ?_, ?_, ?_, ?_⟩, read⟩
  · intro i id'
    have ia := da.elim (fun e => e ▸ id') (fun h => (ok.mem (ok.transitive b s.2.1 a s.1)).transitive d h i id')
    exact (read i i).mpr ⟨gn.input_mem_of_pairMember (r.fix_l I id'), i, r.fix_l I id', s.fix_l I ia⟩
  · exact (read d t).mpr ⟨gn.input_mem_of_pairMember (r.move_l I), q, r.move_l I, qt⟩
  · intro i j u v iu jv
    obtain_dep ⟨_, x, ix, xu⟩ := (read i u).mp iu
    obtain_dep ⟨_, y, jy, yv⟩ := (read j v).mp jv
    exact (r.order_l I ix jy).trans (s.order_l I xu yv)
  · intro z zk tz
    have bz := bt.elim (fun e => e.symm ▸ tz) (fun h => (ok.mem zk).transitive t tz b h)
    obtain_dep ⟨y, yz⟩ := s.onto_l I zk bz
    obtain_dep ⟨x, xy⟩ := r.onto_l I (fn.input_mem_of_pairMember yz) ((s.order_l I qt yz).mpr tz)
    exact ⟨x, (read x z).mpr ⟨gn.input_mem_of_pairMember xy, y, xy, yz⟩⟩

end Ot_shift_d

end YesMetaZFC.SetTheory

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

theoremₛ inject_l : M.IsSetInjectionFromTo I f κ κ :=
  ⟨s.map_l I, fun _ _ x ix jx =>
    (ok.compare_eq_l Z.1 ((s.map_l I).input_mem_of_pairMember ix) ((s.map_l I).input_mem_of_pairMember jx)).elim
      id (fun h => h.elim (fun lt => (KP.mem_irrefl_d k x ((s.order_l I ix jx).mp lt)).elim)
        (fun gt => (KP.mem_irrefl_d k x ((s.order_l I jx ix).mp gt)).elim))⟩

theoremₛ unique_l (t : Ot_shift_d I κ a b g) : f = g := by
  have left := s.map_l I
  have right := t.map_l I
  have same (x : M.Domain) (xk : M.mem x κ) :
      ∀ y z, M.PairMember I x y f → M.PairMember I x z g → y = z := by
    letₛ D := ⟪i ∈ κ | ∃ y z, ⟨i,y⟩[_] ∈ f ∧ ⟨i,z⟩[_] ∈ g ∧ y ≠ z⟫ using I with read
    intro y z xy xz
    apply Classical.byContradiction
    intro neq
    obtain_dep ⟨i, id', min⟩ := KP.mem_minimal_exists_d k ⟨x, (read x).mpr ⟨xk, y, z, xy, xz, neq⟩⟩
    obtain_dep ⟨ik, u, v, iu, iv, diff⟩ := (read i).mp id'
    have ih j (ji : M.mem j i) r w (jr : M.PairMember I j r f) (jw : M.PairMember I j w g) : r = w :=
      Classical.byContradiction fun ne => min j ((read j).mpr ⟨left.input_mem_of_pairMember jr, r, w, jr, jw, ne⟩) ji
    have ak := ok.transitive b s.2.1 a s.1
    apply diff
    rcases ok.compare_eq_l Z.1 ik ak with rfl | lt | gt
    · exact (left.1.2 _ _ _ iu (s.move_l I)).trans (right.1.2 _ _ _ (t.move_l I) iv)
    · exact (left.1.2 _ _ _ iu (s.fix_l I lt)).trans (right.1.2 _ _ _ (t.fix_l I lt) iv)
    have contra {f₁ f₂ u₁ u₂} (s₁ : Ot_shift_d I κ a b f₁) (s₂ : Ot_shift_d I κ a b f₂)
        (hi₁ : M.PairMember I i u₁ f₁) (hi₂ : M.PairMember I i u₂ f₂) (hu : M.mem u₁ u₂)
        (hih : ∀ j, M.mem j i → ∀ r w, M.PairMember I j r f₁ → M.PairMember I j w f₂ → r = w) : False := by
      obtain_dep ⟨j, ju⟩ := s₂.onto_l I ((s₁.map_l I).output_mem_of_pairMember hi₁) ((s₁.order_l I (s₁.move_l I) hi₁).mp gt)
      have ji := (s₂.order_l I ju hi₂).mpr hu
      obtain_dep ⟨w, _, jw⟩ := (s₁.map_l I).2.2 j ((s₂.map_l I).input_mem_of_pairMember ju)
      exact KP.mem_irrefl_d k u₁ (hih j ji w u₁ jw ju ▸ (s₁.order_l I jw hi₁).mp ji)
    rcases ok.compare_eq_l Z.1 (left.output_mem_of_pairMember iu) (right.output_mem_of_pairMember iv) with eq | lt | gt'
    · exact eq
    · exact (contra s t iu iv lt ih).elim
    · exact (contra t s iv iu gt' (fun j ji r w jr jw => (ih j ji w r jw jr).symm)).elim
  have step {f₁ f₂} (fn₁ : M.IsSetFunctionFromTo I f₁ κ κ) (fn₂ : M.IsSetFunctionFromTo I f₂ κ κ)
      (hs : ∀ x, M.mem x κ → ∀ y z, M.PairMember I x y f₁ → M.PairMember I x z f₂ → y = z)
      {i u} (iu : M.PairMember I i u f₁) : M.PairMember I i u f₂ := by
    have ik := fn₁.input_mem_of_pairMember iu
    obtain_dep ⟨v, _, iv⟩ := fn₂.2.2 i ik
    exact (hs i ik u v iu iv).symm ▸ iv
  exact left.1.1.eq_of_pairMember_iff Z.1 right.1.1 fun _ _ =>
    ⟨step left right same, step right left fun x xk y z h₁ h₂ => (same x xk z y h₂ h₁).symm⟩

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
  have lt : M.mem d t := (ok.compare_eq_l Z.1 r.2.1 tk).elim (fun eq => eq ▸ r.1)
    (fun h => h.elim (fun lt => (ok.mem tk).transitive q lt d r.1) (fun gt => (s.no_drop_l I Z ok qt gt).elim))
  letₛ h := ⟪f ∘ g⟫ via gn, fn with hn, read
  refine ⟨h, ⟨lt, tk, hn, fun i id' => ?_, ?_, fun i j u v iu jv => ?_, fun z zk tz => ?_⟩, read⟩
  · have ia := da.elim (fun e => e ▸ id') (fun h => (ok.mem (ok.transitive b s.2.1 a s.1)).transitive d h i id')
    exact (read i i).mpr ⟨gn.input_mem_of_pairMember (r.fix_l I id'), i, r.fix_l I id', s.fix_l I ia⟩
  · exact (read d t).mpr ⟨gn.input_mem_of_pairMember (r.move_l I), q, r.move_l I, qt⟩
  · obtain_dep ⟨_, x, ix, xu⟩ := (read i u).mp iu
    obtain_dep ⟨_, y, jy, yv⟩ := (read j v).mp jv
    exact (r.order_l I ix jy).trans (s.order_l I xu yv)
  · have bz := bt.elim (fun e => e.symm ▸ tz) (fun h => (ok.mem zk).transitive t tz b h)
    obtain_dep ⟨y, yz⟩ := s.onto_l I zk bz
    obtain_dep ⟨x, xy⟩ := r.onto_l I (fn.input_mem_of_pairMember yz) ((s.order_l I qt yz).mpr tz)
    exact ⟨x, (read x z).mpr ⟨gn.input_mem_of_pairMember xy, y, xy, yz⟩⟩

end Ot_shift_d

end YesMetaZFC.SetTheory

import YesMetaZFC.SetTheory.Descriptive.Partition.SectionRank
import YesMetaZFC.SetTheory.Collapse.RelationEvaluationExistence
open scoped YesMetaZFC.Tactic.Slim

/-! # 将截面标号补成统一长度 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

set_predicate Ke_above_d / ke_above_m (A G i y) in M :=
  ⟪y ∈ A ∧ ∀ j ∈ i, ∀ t, Rd_entry_d(j,t,G) → t ∈ y⟫

set_predicate Ke_step_d / ke_step_m (A α f G i y) in M :=
  ⟪(i ∈ α ∧ Rd_entry_d(i,y,f)) ∨
    (i ∉ α ∧ Ke_above_d(A,G,i,y) ∧ (∀ x ∈ y, ¬ Ke_above_d(A,G,i,x)))⟫

variable {τ δ α A f : M.Domain} (cap : Kp_bound_d I τ δ) (ot : M.IsOrdinal τ)
    (sub : M.MemberSubset A δ) (un : Oc_unbounded_d δ A)
include cap ot sub un

theoremₛ Kp_bound_d.extend_l (oa : M.IsOrdinal α) (small : M.MemberSubset α τ)
    (inc : Kp_inc_d α A f) :
    ∃ g, Kp_inc_d τ A g ∧ ∀ i y, Rd_entry_d i y f → Rd_entry_d i y g := by
  obtain ⟨R,wf,edge⟩ := wf_membership_l Z τ
  let ρ : Env M 3 := envₛ[A,α,f]
  let φ : BinarySchema 4 := {code := closedₛ ke_step_m (.bound 3) (.bound 4) (.bound 5) (.bound 2) (.bound 1) .newest}
  have sat G i y : φ.denote (ρ.push G) i y ↔ Ke_step_d A α f G i y := readₛ ke_step_sat_l Z.1 ..
  have total i G (hi : M.mem i τ) (fn : M.IsSetFunction I G)
      (ready : ∀ j, M.mem j τ → Rd_entry_d j i R → ∃ a, M.mem a A ∧ M.PairMember I j a G) :
      ∃ y, M.mem y A ∧ φ.denote (ρ.push G) i y := by
    by_cases old : M.mem i α
    · obtain ⟨y,hy,iy⟩ := inc.1.2.1 _ old
      exact ⟨y,hy,(sat G i y).mpr (Or.inl ⟨old,iy⟩)⟩
    have fill j (ji : M.mem j i) :=
      ready _ (ot.transitive _ hi _ ji) ((edge j i).mpr ⟨ot.transitive _ hi _ ji,hi,ji⟩)
    obtainₛ (point) p,fp,read := ⟪j ∈ i ↦ a ∈ δ | Rd_entry_d(j,a,G)⟫ using I
    case value =>
      intro j ji
      obtain ⟨a,ha,ja⟩ := fill j ji
      exact ⟨a,sub _ ha,ja,fun b jb => fn.2 j a b ja jb⟩
    obtain ⟨b,hb,lt⟩ := cap.partial_l Z fp.1 fun j a ja =>
      ⟨ot.transitive _ hi _ ((read j a).mp ja).1,fp.output_mem_of_pairMember ja⟩
    obtain ⟨y,hy,by'⟩ := un _ hb
    letₛ Q := ⟪x ∈ A | Ke_above_d(A,G,i,x)⟫
    have ok : Ke_above_d A G i y := ⟨hy,fun j ji t jt =>
      (cap.ord.mem (sub y hy)).transitive _ by' _ (lt j t ((read j t).mpr ⟨ji,jt⟩))⟩
    obtain ⟨x,hx,min⟩ := KP.mem_minimal_exists_d k ⟨y,(hQ y).mpr ⟨hy,ok⟩⟩
    obtain ⟨xa,good⟩ := (hQ x).mp hx
    exact ⟨x,xa,(sat G i x).mpr (Or.inr ⟨old,good,fun t tx ht => min t ((hQ t).mpr ⟨ht.1,ht⟩) tx⟩)⟩
  have unique i G H y z (hi : M.mem i τ) (_ : M.IsSetFunction I G) (_ : M.IsSetFunction I H)
      (eq : ∀ j a, M.mem j τ → Rd_entry_d j i R → (M.PairMember I j a G ↔ M.PairMember I j a H))
      (gy : φ.denote (ρ.push G) i y) (hz : φ.denote (ρ.push H) i z) : y = z := by
    have agree j a (ji : M.mem j i) := eq j a (ot.transitive _ hi _ ji)
      ((edge j i).mpr ⟨ot.transitive _ hi _ ji,hi,ji⟩)
    rcases (sat G i y).mp gy with ⟨ia,iy⟩ | ⟨ia,ay,min⟩ <;>
      rcases (sat H i z).mp hz with ⟨ha,iz⟩ | ⟨ha,az,least⟩
    · exact (fn0_function_l k inc.1).1.2 _ _ _ iy iz
    · exact (ha ia).elim
    · exact (ia ha).elim
    rcases cap.ord.compare_eq_l Z.1 (sub _ ay.1) (sub _ az.1) with h | yz | zy
    · exact h
    · exact (least y yz ⟨ay.1,fun j ji a ja => ay.2 j ji a ((agree j a ji).mpr ja)⟩).elim
    · exact (min z zy ⟨az.1,fun j ji a ja => az.2 j ji a ((agree j a ji).mp ja)⟩).elim
  obtain ⟨g,fg,step⟩ := wf_bounded_recursion_l I (ht := total) (hu := unique) Z wf
  have keep {i y} (ia : M.mem i α) (iy : Rd_entry_d i y g) : Rd_entry_d i y f :=
    ((sat g i y).mp (step i y iy)).elim And.right (fun h => (h.1 ia).elim)
  refine ⟨g,⟨fn0_of_function_l k fg,?_⟩,fun i y iy => ?_⟩
  · intro i j x y ix jy ij
    rcases (sat g j y).mp (step j y jy) with ⟨ja,h⟩ | ⟨_,above,_⟩
    · exact inc.2 i j x y (keep (oa.transitive _ ja _ ij) ix) h ij
    · exact above.2 i ij x ix
  · have ia := (inc.1.bound_l iy).1
    obtain ⟨x,_,ix⟩ := fg.2.2 i (small i ia)
    exact (fn0_function_l k inc.1).1.2 i x y (keep ia ix) iy ▸ ix

theoremₛ Kp_bound_d.increasing_l : ∃ g, Kp_inc_d τ A g := by
  obtain ⟨e,he⟩ := KP.exists_empty k
  have no {i a} (ia : Rd_entry_d i a e) : False := ia.elim fun p hp => he p hp.2
  have empty : Kp_inc_d e A e :=
    ⟨⟨fun p hp => (he p hp).elim,fun i hi => (he i hi).elim,fun i hi => (he i hi).elim⟩,
      fun _ _ _ _ ia => (no ia).elim⟩
  obtain ⟨g,h,_⟩ := cap.extend_l Z ot sub un (Structure.IsOrdinal.of_no_members he)
    (fun i hi => (he i hi).elim) empty
  exact ⟨g,h⟩

end YesMetaZFC.SetTheory.Descriptive

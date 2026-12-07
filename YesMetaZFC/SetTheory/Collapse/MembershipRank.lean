import YesMetaZFC.SetTheory.Collapse.RelationExistence
import YesMetaZFC.SetTheory.KP.Natural

/-! # 弱源内传递成员路径的序数界 -/
namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

private set_predicate Rk_in_closure_d / rk_in_closure_m (b a) in M :=
  ⟪∀ T, Formula.satisfies_isTransitive_iff(T) → a ∈ T → b ∈ T⟫

private theorem rk_closure_path_l (K : M.Models KP) (sep : Sep_schema_d M)
    (wf : _root_.WellFounded M.mem) (a b : M.Domain) :
    Rk_in_closure_d b a ↔ b = a ∨ Relation.TransGen M.mem b a := by
  constructor
  · induction a using wf.induction generalizing b with
    | h a ih =>
      intro hb
      obtain_dep ⟨T,tr,aT⟩ := KPi.transitive_cover_l (KPi.models_iff_l.mpr ⟨K,fun _ _ s x => wf.induction x s⟩) a
      let φ : UnarySchema 1 := {
        code := closedₛ .disj (Formula.extensionalEq .newest (.bound 1))
          (Formula.existsMem (.bound 1) (rk_in_closure_m (.bound 1) .newest)) }
      let ρ : Env M 1 := ⟨fun _ => a,fun _ => a⟩
      have read x : φ.denote ρ x ↔ x = a ∨ ∃ y, M.mem y a ∧ Rk_in_closure_d x y := by
        simp only [φ,schema_eval,Formula.satisfies_disj_iff,Formula.satisfies_extensionalEq_iff_eq K.1,
          Formula.satisfies_existsMem_iff,rk_in_closure_sat_l]
        rfl
      obtain ⟨D,cut⟩ := sep φ ρ T
      have spec x : M.mem x D ↔ x = a ∨ ∃ y, M.mem y a ∧ Rk_in_closure_d x y := by
        refine ((cut x).trans (and_congr_right fun _ => read x)).trans ⟨And.right,fun hx => ⟨?_,hx⟩⟩
        rcases hx with rfl | ⟨y,ya,h⟩
        · exact aT
        · exact h T tr (tr a aT y ya)
      have trans : M.TransitiveSet D := by
        intro x xD y yx
        apply (spec y).mpr
        rcases (spec x).mp xD with rfl | ⟨t,ta,h⟩
        · exact .inr ⟨y,yx,fun _ _ z => z⟩
        · exact .inr ⟨t,ta,fun S tr tS => tr x (h S tr tS) y yx⟩
      rcases (spec b).mp (hb D trans ((spec a).mpr (.inl rfl))) with e | ⟨y,ya,h⟩
      · exact .inl e
      · exact .inr ((ih y ya b h).elim (fun e => e.symm ▸ Relation.TransGen.single ya) (fun p => .tail p ya))
  · rintro (rfl | p) T tr aT
    · exact aT
    · induction p with
      | single h => exact tr _ aT _ h
      | tail _ h ih => exact ih (tr _ aT _ h)

/-- 给定集合上存在满射到序数的秩，严格降低所有成员路径的秩。 -/
theorem kp_set_membership_rank_l (K : M.Models KP) (sep : Sep_schema_d M)
    (wf : _root_.WellFounded M.mem) (T : M.Domain) :
    ∃ θ F, M.IsOrdinal θ ∧ Fn0_d T θ F ∧ M.IsSetSurjectiveOnto (kp_pair_l K) F T θ ∧
      ∀ x y ξ η, Rd_entry_d x ξ F → Rd_entry_d y η F → Relation.TransGen M.mem x y → M.mem ξ η := by
  obtain ⟨P,prod⟩ := KP.kprod_exists_l K T T
  let φ : UnarySchema 1 := {code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 2)
    (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
      (.conj (.neg (Formula.extensionalEq (.bound 1) .newest)) (rk_in_closure_m (.bound 1) .newest))))}
  let ρ : Env M 1 := ⟨fun _ => T,fun _ => T⟩
  have read q : φ.denote ρ q ↔ ∃ x, M.mem x T ∧ ∃ y, M.mem y T ∧
      KPair_d M q x y ∧ x ≠ y ∧ Rk_in_closure_d x y := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l K.1,Formula.satisfies_neg_iff,Formula.satisfies_extensionalEq_iff_eq K.1,rk_in_closure_sat_l]
    rfl
  obtain ⟨R,cut⟩ := sep φ ρ P
  have acyclic x : ¬ Relation.TransGen M.mem x x := by
    induction x using wf.transGen.induction with
    | h x ih => exact fun e => ih x e e
  have rel x y : Rd_entry_d x y R ↔ M.mem x T ∧ M.mem y T ∧ Relation.TransGen M.mem x y := by
    constructor
    · rintro ⟨q,tag,hq⟩
      obtain_dep ⟨x',xT,y',yT,p,ne,r⟩ := (read q).mp ((cut q).mp hq).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag p
      exact ⟨xT,yT,((rk_closure_path_l K sep wf y x).mp r).resolve_left ne⟩
    · rintro ⟨xT,yT,h⟩
      obtain ⟨q,tag⟩ := (kp_pair_l K).total x y
      have ne : x ≠ y := fun e => acyclic y (e ▸ h)
      exact ⟨q,tag,(cut q).mpr ⟨(prod q).mpr ⟨x,xT,y,yT,tag⟩,
        (read q).mpr ⟨x,xT,y,yT,tag,ne,(rk_closure_path_l K sep wf y x).mpr (.inr h)⟩⟩⟩
  have well : Wf_rel_d T R := by
    intro A sub
    rintro ⟨x,hx⟩
    have minimal x (hx : M.mem x A) : ∃ y, M.mem y A ∧ ∀ b, M.mem b A → ¬ Rd_entry_d b y R := by
      induction x using wf.transGen.induction with
      | h x ih =>
        by_cases h : ∃ y, M.mem y A ∧ Rd_entry_d y x R
        · obtain_dep ⟨y,hy,yx⟩ := h
          exact ih y ((rel y x).mp yx).2.2 hy
        · exact ⟨x,hx,fun a ha hax => h ⟨a,ha,hax⟩⟩
    exact minimal x hx
  obtain_dep ⟨θ,F,fn,graph,range,trans⟩ := wc_collapse_l K sep well
  have dec {a b ξ η} (aξ : Rd_entry_d a ξ F) (bη : Rd_entry_d b η F)
      (ab : Relation.TransGen M.mem a b) : M.mem ξ η :=
    ((graph.2 b η bη).2.2 ξ).mpr ⟨a,(fn.bound_l aξ).1,
      (rel a b).mpr ⟨(fn.bound_l aξ).1,(fn.bound_l bη).1,ab⟩,aξ⟩
  have ord x β (xβ : Rd_entry_d x β F) : M.IsOrdinal β := by
    induction x using wf.transGen.induction generalizing β with
    | h x ih =>
      have lower y (yβ : M.mem y β) := ((graph.2 x β xβ).2.2 y).mp yβ
      apply KP.ordinal_of_transitive_l K
      · intro y yβ z zy
        obtain_dep ⟨a,_,ax,ay⟩ := lower y yβ
        obtain_dep ⟨b,_,ba,bz⟩ := ((graph.2 a y ay).2.2 z).mp zy
        exact dec bz xβ (((rel b a).mp ba).2.2.trans ((rel a x).mp ax).2.2)
      · intro y yβ
        obtain_dep ⟨a,_,ax,ay⟩ := lower y yβ
        exact ih a ((rel a x).mp ax).2.2 y ay
  exact_pack ⟨θ,F,KP.ordinal_of_transitive_l K trans (fun β h =>
    ((range β).mp h).elim fun x xβ => ord x β xβ),fn,fun β h => by
      obtain ⟨x,xβ⟩ := (range β).mp h
      exact ⟨x,(fn.bound_l xβ).1,xβ⟩,fun _ _ _ _ => dec⟩

/-- 沿任意有限条成员边严格下降的原序数赋值。 -/
theorem kp_membership_rank_l (K : M.Models KP) (sep : Sep_schema_d M)
    (wf : _root_.WellFounded M.mem) (a : M.Domain) :
    ∃ T θ F, M.TransitiveSet T ∧ M.mem a T ∧ M.IsOrdinal θ ∧ Fn0_d T θ F ∧
      ∀ x y ξ η, Rd_entry_d x ξ F → Rd_entry_d y η F → Relation.TransGen M.mem x y → M.mem ξ η := by
  obtain_dep ⟨T,tr,aT⟩ := KPi.transitive_cover_l (KPi.models_iff_l.mpr ⟨K,fun _ _ s x => wf.induction x s⟩) a
  obtain_dep ⟨θ,F,ord,fn,_,dec⟩ := kp_set_membership_rank_l K sep wf T
  exact_pack ⟨T,θ,F,tr,aT,ord,fn,dec⟩

end YesMetaZFC.SetTheory

import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTraceDelta

/-! # 局部谓词迹上的有界 Σ₁ 见证

将有限串无界存在量词限制到同一个传递界。每个真断言都有有限见证列，
任意容纳该列和原参数的传递界都验证同一个有界译式。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

def Pr_trace_env_d {c X A R : M.Domain} {hs : Spred_d I c X A R} {n m}
    (r : Fin n → Fin m) (B P : Term m) (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) n)
    (η : Env M m) : Prop :=
  M.TransitiveSet (B.eval η) ∧ M.MemberSubset (B.eval η) X ∧
    (∀ i, (ρ.bound i).val = η.bound (r i) ∧ M.mem (ρ.bound i).val (B.eval η)) ∧
    (∀ x, M.mem x (B.eval η) → (M.mem x A ↔ M.mem x (P.eval η)))

private theorem Pr_trace_env_d.push_l {c X A R : M.Domain} {hs : Spred_d I c X A R} {n m}
    {r : Fin n → Fin m} {B P : Term m} {ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) n} {η : Env M m}
    (h : Pr_trace_env_d I (hs := hs) r B P ρ η) {x : {x // M.mem x X}} (hx : M.mem x.val (B.eval η)) :
    Pr_trace_env_d I (hs := hs) (Fin.cases 0 (fun j => (r j).succ)) B.weaken P.weaken (ρ.push x) (η.push x.val) := by
  simp only [Pr_trace_env_d, Definitional.Term.eval_weaken] at h ⊢
  exact ⟨h.1, h.2.1, Fin.cases ⟨rfl, hx⟩ h.2.2.1, h.2.2.2⟩

def Pr_trace_witness_d {n m} (r : Fin n → Fin m) (B P : Term m) (p : Formula 1 n) (q : Formula 1 m) : Prop :=
  ∀ {c X A R : M.Domain} (_k : M.Models KP) (hs : Spred_d I c X A R) (_tx : M.TransitiveSet X)
    (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) n),
    (∀ η, Pr_trace_env_d I (hs := hs) r B P ρ η → Formula.satisfies η q → Formula.satisfies ρ p) ∧
    (Formula.satisfies ρ p → ∃ L : List {x // M.mem x X}, ∀ η, Pr_trace_env_d I (hs := hs) r B P ρ η →
      (∀ x ∈ L, M.mem x.val (B.eval η)) → Formula.satisfies η q)

theorem pr_trace_sigma_l {n} {p : Formula 1 n} (ds : Pr_sigma1_d p) :
    p.FreeClosed → ∀ {m} (r : Fin n → Fin m) (B P : Term m), B.freeSupport = [] → P.freeSupport = [] →
      ∃ q : Formula 1 m, q.IsDelta0 ∧ q.FreeClosed ∧ Pr_trace_witness_d I r B P p q := by
  induction ds with
  | bounded dp =>
    intro hc m r B P hb hp
    obtain ⟨q, dq, cq, read⟩ := pr_trace_delta_l I dp hc r P hp
    refine ⟨q, dq, cq, fun k hs tx ρ => ⟨?_, ?_⟩⟩
    · exact fun η h => (read k hs tx h.1 ρ η h.2.2.1 h.2.2.2).mpr
    · exact fun hx => ⟨[], fun η h _ => (read k hs tx h.1 ρ η h.2.2.1 h.2.2.2).mp hx⟩
  | existsE dp ih =>
    intro hc m r B P hb hp
    obtain ⟨q, dq, cq, read⟩ := ih hc (Fin.cases 0 (fun j => (r j).succ)) B.weaken P.weaken
      ((Definitional.Term.freeSupport_weaken B).trans hb) ((Definitional.Term.freeSupport_weaken P).trans hp)
    refine ⟨Formula.existsMem B q, .existsMem _ dq, (Formula.existsMem_freeClosed _ _).mpr ⟨hb, cq⟩,
      fun k hs tx ρ => ⟨?_, ?_⟩⟩
    · intro η h sat
      obtain ⟨y, hy, hq⟩ := (Formula.satisfies_existsMem_iff ..).mp sat
      let x := (⟨y, h.2.1 y hy⟩ : {x // M.mem x _})
      exact (Formula.satisfies_exists_iff ..).mpr
        ⟨x, (read k hs tx (ρ.push x)).1 (η.push y) (h.push_l I hy) hq⟩
    · intro sat
      obtain ⟨x, hx⟩ := (Formula.satisfies_exists_iff ..).mp sat
      obtain ⟨L, cover⟩ := (read k hs tx (ρ.push x)).2 hx
      refine ⟨x :: L, fun η h inside => ?_⟩
      have hxB := inside x (List.mem_cons_self ..)
      exact (Formula.satisfies_existsMem_iff ..).mpr ⟨x.val, hxB,
        cover (η.push x.val) (h.push_l I hxB) (fun y hy => by
          simpa only [Definitional.Term.eval_weaken] using inside y (List.mem_cons_of_mem _ hy))⟩

end YesMetaZFC.SetTheory.InnerModel

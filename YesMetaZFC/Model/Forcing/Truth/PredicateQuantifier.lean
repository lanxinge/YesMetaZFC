import YesMetaZFC.Model.Forcing.Truth.PredicateRead

/-! # 同一外层泛型对局部名字量词的求值 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u v
variable {M : Structure.{u}} {Q T z : M.Domain} {G : M.Domain → Prop}

theorem pf_eval_congr_l {P S : M.Domain → Prop} {a : Prop}
    (g : Generic_d M Q T z G) (e : ∀ p, M.mem p Q → (P p ↔ S p)) (h : Eval_d M Q T z G P a) :
    Eval_d M Q T z G S a := by
  refine ⟨⟨fun p q hp hq hS => (e q hq.1).mp (h.1.1 p q hp hq ((e p hp).mpr hS)),?_⟩,?_⟩
  · intro p hp nz d
    exact (e p hp).mp (h.1.2 p hp nz (fun q hq => by
      obtain ⟨r,hr,rs⟩ := d q hq
      exact ⟨r,hr,(e r hr.1).mpr rs⟩))
  · exact (exists_congr fun p => and_congr_right fun gp => (e p (g.proper p gp).1).symm).trans h.2

theorem pf_defined_guard_l (Z : M.Models ZF) {P S : M.Domain → Prop} (h : Defined_d M P)
    (e : ∀ p, M.mem p Q → (P p ↔ S p)) : Defined_d M (fun p => M.mem p Q ∧ S p) := by
  obtain ⟨D,ds⟩ := defined_set_l M Z h Q
  let φ : UnarySchema 1 := {body := .mem .newest (.bound 1)}
  exact ⟨1,φ,⟨fun _ => D,fun _ => D⟩,fun p => (ds p).trans (and_congr_right (e p))⟩

/-- 量词可以遍历局部名字。决定集与反例集只需在实际偏序上有地面分离公式。 -/
theorem pf_eval_all_l (O : Cond_order_d M Q T z) (Z : M.Models ZF) (g : Generic_d M Q T z G)
    {K : Type v} {P : K → M.Domain → Prop} {A : K → Prop}
    (defAll : Defined_d M (fun p => M.mem p Q ∧ ∀ x, P x p))
    (defCounter : Defined_d M (fun p => M.mem p Q ∧ ∃ x, Neg_d M Q T z (P x) p))
    (h : ∀ x, Eval_d M Q T z G (P x) (A x)) : Eval_d M Q T z G (fun p => ∀ x, P x p) (∀ x, A x) := by
  refine ⟨⟨fun p q hp hq a x => (h x).1.1 p q hp hq (a x),?_⟩,?_⟩
  · intro p hp nz d x
    exact (h x).1.2 p hp nz (fun q hq => (d q hq).elim fun r hr => ⟨r,hr.1,hr.2 x⟩)
  · constructor
    · rintro ⟨p,gp,all⟩ x
      exact (h x).2.mp ⟨p,gp,all x⟩
    · intro a
      apply Classical.byContradiction
      intro no
      obtain ⟨p,gp,hn⟩ := (generic_decide_l O Z g defAll).elim
        (fun ⟨p,gp,hp⟩ => False.elim (no ⟨p,gp,hp.2⟩)) id
      obtain ⟨q,gq,_,x,counter⟩ := generic_pick_l Z g defCounter gp (by
        intro q hq
        apply Classical.byContradiction
        intro nd
        apply hn q hq
        refine ⟨hq.1,fun x => (h x).1.2 q hq.1 hq.2.1 ?_⟩
        intro r hr
        apply Classical.byContradiction
        intro nx
        exact nd ⟨r,hr,hr.1,x,fun s hs ps => nx ⟨s,hs,ps⟩⟩)
      obtain ⟨r,gr,px⟩ := (h x).2.mpr (a x)
      obtain ⟨s,gs,sq,sr⟩ := g.directed q r gq gr
      have hs := g.proper s gs
      exact counter s ⟨hs.1,hs.2,sq⟩ ((h x).1.1 r s (g.proper r gr).1 ⟨hs.1,hs.2,sr⟩ px)

end YesMetaZFC.Model.Forcing.Internal

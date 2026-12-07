import YesMetaZFC.Model.Henkin.Construction
import YesMetaZFC.Tactic.ObtainDep

/-! # 同时满足可数稠密要求的 Henkin 完成 -/
namespace YesMetaZFC.Logic.FirstOrder.Completeness.Henkin
open HenkinSignature
set_option autoImplicit false
universe u v w x
variable {σ : Signature.{u,v,w}} [DecidableEq σ.SortSymbol]
variable {T : Theory (HSignature σ)} {B : Background T}

/-- 每项要求由一个参数指定句子。完成同时保留所选参数、公式决定与存在见证。 -/
theorem exists_dense_result_m {D : Type x} (s : Schedule σ) (side : Nat → D → Sentence (HSignature σ))
    (dense : ∀ n (Γ : Stage B), ∃ d, Derives.Consistent T (side n d :: Γ.sentences)) :
    ∃ (r : Result B) (d : Nat → D), ∀ n, r.candidate (side n (d n)) := by
  have step (n : Nat) (Γ : Stage B) :
      Nonempty (Σ e : Extension Γ (s.sentence n), {d : D // side n d ∈ e.next.sentences}) := by
    obtain ⟨e⟩ := Extension.nonempty Γ (s.sentence n)
    obtain ⟨d, hc⟩ := dense n e.next
    let φ := side n d
    exact ⟨⟨{
      next := Stage.seed B (φ :: e.next.sentences) hc
      subset := fun ψ hp => List.mem_cons_of_mem φ (e.subset ψ hp)
      decision := e.decision.imp (List.mem_cons_of_mem φ) (List.mem_cons_of_mem φ)
      witness := fun r ψ hs hm => (e.witness r ψ hs hm).imp fun _ => List.mem_cons_of_mem φ
    }, ⟨d, List.mem_cons_self⟩⟩⟩
  let next (n : Nat) (Γ : Stage B) := Classical.choice (step n Γ)
  let Γ (n : Nat) : Stage B :=
    Nat.rec (Stage.initial B) (fun n G => (next n G).1.next) n
  have monotone {n m : Nat} (h : n ≤ m) {φ : Sentence (HSignature σ)}
      (hm : φ ∈ (Γ n).sentences) : φ ∈ (Γ m).sentences := by
    induction h with
    | refl => exact hm
    | @step m _ ih => exact (next m (Γ m)).1.subset φ ih
  let C : Theory (HSignature σ) := fun φ => ∃ n, φ ∈ (Γ n).sentences
  have covers (Δ : List (Sentence (HSignature σ))) (hΔ : ∀ φ ∈ Δ, C φ) :
      ∃ n, ∀ φ ∈ Δ, φ ∈ (Γ n).sentences := by
    induction Δ with
    | nil => exact ⟨0, by intro _ h; cases h⟩
    | cons φ Δ ih =>
      obtain ⟨n, hn⟩ := hΔ φ List.mem_cons_self
      obtain ⟨m, hm⟩ := ih (fun ψ hψ => hΔ ψ (List.mem_cons_of_mem φ hψ))
      refine ⟨max n m, fun ψ hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact monotone (Nat.le_max_left _ _) hn
      · exact monotone (Nat.le_max_right _ _) (hm ψ hp)
  refine ⟨{
    candidate := C
    wf := ⟨fun Δ hΔ => by
      obtain ⟨n, hn⟩ := covers Δ hΔ
      exact Derives.Consistent.mono (Γ n).consistent hn⟩
    decides := ?_
    witnessed := ?_
  }, fun n => (next n (Γ n)).2.val, ?_⟩
  · intro φ
    obtain_dep ⟨n, _, e⟩ := s.cofinal φ 0
    have h : C (s.sentence n) ∨ C (.neg (s.sentence n)) :=
      (next n (Γ n)).1.decision.imp (fun hm => ⟨n + 1, hm⟩) (fun hm => ⟨n + 1, hm⟩)
    exact (congrArg (fun ψ => C ψ ∨ C (.neg ψ)) e).mp h
  · intro t φ h
    obtain ⟨n, hn⟩ := h
    obtain_dep ⟨m, hm, e⟩ := s.cofinal (.existsE t φ) n
    have hi : s.sentence m ∈ (Γ m).sentences := e.symm ▸ monotone hm hn
    obtain ⟨j, hj⟩ := (next m (Γ m)).1.witness t φ e hi
    exact ⟨j, m + 1, hj⟩
  · exact fun n => ⟨n + 1, (next n (Γ n)).2.property⟩

end YesMetaZFC.Logic.FirstOrder.Completeness.Henkin

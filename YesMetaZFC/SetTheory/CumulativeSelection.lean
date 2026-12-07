import YesMetaZFC.SetTheory.CumulativeRank
import YesMetaZFC.SetTheory.Definitional.Project.Predicate
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 可定义非空类的最早层候选集合

在第一个含见证的累积层中分离全部见证，得到唯一、非空的模型内集合。
这是 Scott 式集合收紧：不从中任选一个元素，也不假定全局选择函数。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

section
variable (hE : Extensional M) {k : Nat} (φ : UnarySchema k)

set_predicate V_hits_d / v_hits_m[𝒞] (e:assign[k] α) in M using I, hE, φ :=
  ⟪∃ V, v_sat_l(α, V) ∧ ∃ x, x ∈ V ∧ pred_sat_l(e, x)⟫

end

@[simp] theorem v_hits_closed_l (𝒞 : OrderedPairConvention) {k n} (φ : UnarySchema k) (e : Fin k → Term n) (α : Term n)
    (he : ∀ i, (e i).freeSupport = []) (hα : α.freeSupport = []) : (v_hits_m 𝒞 φ e α).FreeClosed := by
  simp -implicitDefEqProofs [v_hits_m, Definitional.Formula.FreeClosed, he, hα]

section
variable (hE : Extensional M) {k : Nat} (φ : UnarySchema k)

set_predicate V_min_d / v_min_m[𝒞] (e:assign[k] α S) in M using I, hE, φ :=
  ⟪∃ V, v_sat_l(α, V) ∧ (∃ x, x ∈ S) ∧ (∀ x, x ∈ S ↔ x ∈ V ∧ pred_sat_l(e, x)) ∧
    ∀ β, v_hits_sat_l(e, β) → α ⊆ β⟫

end
@[simp] theorem v_min_closed_l (𝒞 : OrderedPairConvention) {k n} (φ : UnarySchema k) (e : Fin k → Term n) (α S : Term n)
    (he : ∀ i, (e i).freeSupport = []) (hα : α.freeSupport = []) (hS : S.freeSupport = []) :
    (v_min_m 𝒞 φ e α S).FreeClosed := by
  simp -implicitDefEqProofs [v_min_m, Definitional.Formula.FreeClosed, he, hα, hS]

theorem v_min_congr_l {n m} {φ : UnarySchema n} {ψ : UnarySchema m} {ρ : Env M n} {η : Env M m}
    (h : ∀ x, φ.denote ρ x ↔ ψ.denote η x) (α S) : V_min_d I φ ρ α S ↔ V_min_d I ψ η α S := by
  have go {n m} {φ : UnarySchema n} {ψ : UnarySchema m} {ρ : Env M n} {η : Env M m}
      (h : ∀ x, φ.denote ρ x ↔ ψ.denote η x) (hs : V_min_d I φ ρ α S) : V_min_d I ψ η α S := by
    obtain_dep ⟨V, hV, hn, hS, hl⟩ := hs
    refine ⟨V, hV, hn, fun x => (hS x).trans (and_congr_right fun _ => h x), ?_⟩
    rintro β ⟨W, hW, x, hx, hψ⟩
    exact hl β ⟨W, hW, x, hx, (h x).mpr hψ⟩
  exact ⟨go h, go (fun x => (h x).symm)⟩

namespace ZF

theorem v_min_exists_l (hZF : M.Models ZF) {n} (φ : UnarySchema n) (ρ : Env M n)
    (hne : ∃ x, φ.denote ρ x) : ∃ α S, V_min_d I φ ρ α S := by
  obtain_dep ⟨x, hx⟩ := hne
  obtain_dep ⟨γ, V, hV, hxV⟩ := v_cover_l I hZF x
  obtain ⟨δ, hδ⟩ := KP.exists_successor (modelsKP hZF) γ
  have hδo := KP.successor_isOrdinal (modelsKP hZF) (v_ordinal_l I hV) hδ
  let e : Fin n → Term (n+1) := fun i => .bound ⟨i.val+1, by omega⟩
  let θ : UnarySchema n := {
    code := closedₛ[v_hits_closed_l _ _ _ _ (fun _ => rfl) rfl] v_hits_m 𝒞 φ e .newest }
  have hθ β : θ.denote ρ β ↔ V_hits_d I φ ρ β := by
    have he : (⟨fun i => (e i).eval (ρ.push β), (ρ.push β).free⟩ : Env M n) = ρ := by cases ρ; rfl
    simp only [schema_read, θ, v_hits_sat_l I hZF.1, he]
    rfl
  obtain_dep ⟨A, hA'⟩ := separation_exists_d hZF θ ρ δ
  have hA β : M.mem β A ↔ M.mem β δ ∧ V_hits_d I φ ρ β :=
    (hA' β).trans (and_congr_right fun _ => hθ β)
  obtain_dep ⟨α, hα, hLeast⟩ := hδo.wellOrder.least A (fun β hβ => ((hA β).mp hβ).1)
    ⟨γ, (hA γ).mpr ⟨hδ.predecessor_mem, V, hV, x, hxV, hx⟩⟩
  obtain_dep ⟨W, hW, y, hyW, hy⟩ := ((hA α).mp hα).2
  obtain_dep ⟨S, hS⟩ := separation_exists_d hZF φ ρ W
  refine_pack ⟨α, S, W, hW, ⟨y, (hS y).mpr ⟨hyW, hy⟩⟩, hS, ?_⟩
  rintro β ⟨U, hU, z, hzU, hz⟩
  have of_le (hle : M.SameMembers α β ∨ M.mem α β) : M.MemberSubset α β := by
    rcases hle with hle | hle
    · exact fun i hi => (hle i).mp hi
    · exact (v_ordinal_l I hU).transitive.memberSubset hle
  rcases Structure.IsOrdinal.trichotomy hZF.1 (v_ordinal_l I hW) (v_ordinal_l I hU)
      (KP.difference_exists_d (modelsKP hZF)) (KP.intersection_exists_d (modelsKP hZF) α β) with he | he | he
  · exact of_le (Or.inl he)
  · exact of_le (Or.inr he)
  · exact of_le (hLeast β ((hA β).mpr ⟨hδo.transitive α ((hA α).mp hα).1 β he, U, hU, z, hzU, hz⟩))

theorem v_min_unique_l (hZF : M.Models ZF) {n} {φ : UnarySchema n} {ρ : Env M n} {α S β T}
    (h : V_min_d I φ ρ α S) (h' : V_min_d I φ ρ β T) : α = β ∧ S = T := by
  obtain_dep ⟨V, hV, ⟨x, hx⟩, hS, hα⟩ := h
  obtain_dep ⟨W, hW, ⟨y, hy⟩, hT, hβ⟩ := h'
  have hab := hα β ⟨W, hW, y, (hT y).mp hy⟩
  have hba := hβ α ⟨V, hV, x, (hS x).mp hx⟩
  have he := hZF.1.eq_of_same_members α β (fun i => ⟨hab i, hba i⟩)
  subst β
  have he := v_unique_l I hZF hV hW
  subst W
  exact ⟨rfl, hZF.1.eq_of_same_members S T (fun z => (hS z).trans (hT z).symm)⟩

end ZF
end YesMetaZFC.SetTheory

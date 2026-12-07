import YesMetaZFC.Model.SetTheory.OmegaLogic.Rank
import YesMetaZFC.Model.Forcing.Ground.Ordinals
import YesMetaZFC.Model.Forcing.Truth.ClosedTruth
import YesMetaZFC.SetTheory.Boolean.CompleteSyntax

/-! # Ω 后承的布尔力迫语义

秩层公式使用地参数的规范名称。Ω 后承遍历模型内的完备布尔代数和序数，
在代数的非零最大元处检验前提与结论的力迫关系。
-/
namespace YesMetaZFC.SetTheory.OmegaLogic
open Definitional.Project Model.Forcing.Internal
universe u

noncomputable def ol_rank_body_m : Formula 1 3 := ol_rank_m kpair_convention_l (.bound 2) (.bound 1) .newest

noncomputable def ol_sentence_body_m : Formula 1 3 := ol_sentence_m kpair_convention_l (.bound 2) (.bound 1) .newest

theorem ol_rank_body_closed_l : ol_rank_body_m.FreeClosed := ol_rank_m_freeClosed _ _ _ _ rfl rfl rfl

theorem ol_sentence_body_closed_l : ol_sentence_body_m.FreeClosed :=
  ol_sentence_m_freeClosed _ _ _ _ rfl rfl rfl

variable {M : Structure.{u}}

section
variable (φ : Formula 1 3) (hc : φ.FreeClosed)

set_predicate Ol_force_d / ol_force_m (B R z p ω α a) in M using hc :=
  ⟪∃ w s t, check_sat_l(p, ω, w) ∧ check_sat_l(p, α, s) ∧ check_sat_l(p, a, t) ∧
    force_at_anchor_sat_l(rowₛ[t,s,w], B, R, z, p, p)⟫

end

theorem ol_force_rank_sat_l (hE : Extensional M) {n} (ρ : Env M n) (B R z p ω α T : Term n) :
    Formula.satisfies ρ (ol_force_m ol_rank_body_m B R z p ω α T) ↔
      Ol_force_d ol_rank_body_m (B.eval ρ) (R.eval ρ) (z.eval ρ) (p.eval ρ) (ω.eval ρ) (α.eval ρ) (T.eval ρ) :=
  ol_force_sat_l ol_rank_body_m ol_rank_body_closed_l hE ρ B R z p ω α T

theorem ol_force_sentence_sat_l (hE : Extensional M) {n} (ρ : Env M n) (B R z p ω α a : Term n) :
    Formula.satisfies ρ (ol_force_m ol_sentence_body_m B R z p ω α a) ↔
      Ol_force_d ol_sentence_body_m (B.eval ρ) (R.eval ρ) (z.eval ρ) (p.eval ρ) (ω.eval ρ) (α.eval ρ) (a.eval ρ) :=
  ol_force_sat_l ol_sentence_body_m ol_sentence_body_closed_l hE ρ B R z p ω α a

@[simp] private theorem ol_rank_force_closed_l {n} (B R z p ω α T : Term n)
    (hB : B.freeSupport = []) (hR : R.freeSupport = []) (hz : z.freeSupport = [])
    (hp : p.freeSupport = []) (hω : ω.freeSupport = []) (hα : α.freeSupport = [])
    (hT : T.freeSupport = []) : (ol_force_m ol_rank_body_m B R z p ω α T).FreeClosed := by
  apply ol_force_m_freeClosed <;> first | exact ol_rank_body_closed_l | assumption

@[simp] private theorem ol_sentence_force_closed_l {n} (B R z p ω α a : Term n)
    (hB : B.freeSupport = []) (hR : R.freeSupport = []) (hz : z.freeSupport = [])
    (hp : p.freeSupport = []) (hω : ω.freeSupport = []) (hα : α.freeSupport = [])
    (ha : a.freeSupport = []) : (ol_force_m ol_sentence_body_m B R z p ω α a).FreeClosed := by
  apply ol_force_m_freeClosed <;> first | exact ol_sentence_body_closed_l | assumption

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Ol_valid_d / ol_valid_m (ω T a) in M using I :=
  ⟪∀ B R z, BooleanZF.cba_sat_l(B, R, z) → ∀ α, Formula.satisfies_isOrdinal_iff(α) →
    ∀ p ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(p, z) → (∀ q ∈ B, entry_sat_l(q, p, R)) →
    ol_force_rank_sat_l(B, R, z, p, ω, α, T) → ol_force_sentence_sat_l(B, R, z, p, ω, α, a)⟫

/-- 指定规范名称的任意赋值都给出同一个条件力迫关系。 -/
theorem ol_force_env_l (hZF : M.Models ZF) {B R z p ω α a : M.Domain}
    (φ : Formula 1 3) (hc : φ.FreeClosed) (ρ : Env M 3)
    (hρ : ∀ i, Check_d M p ([a, α, ω].get i) (ρ.bound i)) :
    Ol_force_d φ B R z p ω α a ↔ Forces_d M B R z φ ρ p := by
  constructor
  · rintro ⟨w, s, t, hw, hs, ht, h⟩
    have eq x u v := check_unique_l M hZF.1 (check_ind_l M hZF) p x u v
    exact (forces_env_l hZF.1 φ hc _ ρ (Fin.cases (eq a t _ ht (hρ 0))
      (Fin.cases (eq α s _ hs (hρ 1)) (Fin.cases (eq ω w _ hw (hρ 2)) (fun i => i.elim0)))) p).mp h
  · intro h
    refine_pack ⟨ρ.bound 2, ρ.bound 1, ρ.bound 0, hρ 2, hρ 1, hρ 0, ?_⟩
    exact (forces_env_l hZF.1 φ hc ρ _
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))) p).mp h

/-- 规范参数在泛型扩张中按地模型嵌入读取。 -/
theorem ol_force_truth_l {B R z : M.Domain} (O : Cond_order_d M B R z) (hZF : M.Models ZF)
    {G} (hG : Generic_d M B R z G) {b} (hb : G b)
    (j : M.Domain → (extension_l M hZF B R z G).Domain)
    (hj : ∀ a t, Check_d M b a t → Qval_d M B R z G t (j a))
    (φ : Formula 1 3) (hc : φ.FreeClosed) (ω α a : M.Domain) :
    (∃ p, G p ∧ Ol_force_d φ B R z p ω α a) ↔
      Formula.satisfies ⟨fun i => j ([a, α, ω].get i), fun _ => j a⟩ φ := by
  let η : Env (extension_l M hZF B R z G) 3 := ⟨fun i => j ([a, α, ω].get i), fun _ => j a⟩
  constructor
  · rintro ⟨p, hp, h⟩
    obtain_dep ⟨ρ, hρ, _⟩ := check_env_l hZF (hG.proper p hp).1 (fun i => [a, α, ω].get i)
    have read := check_map_change_l O hZF hG hb hp j hj
    exact (forcing_closed_truth_l hZF O hG φ hc ρ η (fun i => read _ _ (hρ i))).mp
      ⟨p, hp, (ol_force_env_l hZF φ hc ρ hρ).mp h⟩
  · intro h
    obtain_dep ⟨ρ, hρ, hn⟩ := check_env_l hZF (hG.proper b hb).1 (fun i => [a, α, ω].get i)
    obtain_dep ⟨p, hp, hφ⟩ := (forcing_closed_truth_l hZF O hG φ hc ρ η (fun i => hj _ _ (hρ i))).mpr h
    obtain_dep ⟨q, hq, hqp, hqb⟩ := hG.directed p b hp hb
    have hq' := hG.proper q hq
    obtain_dep ⟨τ, hτ, _⟩ := check_env_l hZF hq'.1 (fun i => [a, α, ω].get i)
    have v := (forces_regular_l O hZF φ ρ hn).1 p q (hG.proper p hp).1 ⟨hq'.1, hq'.2, hqp⟩ hφ
    have hτφ := (check_forces_bases_l O hZF φ hc _ ρ τ (hG.proper b hb).1 hq'.1 hρ hτ
      ⟨hq'.1, hq'.2, hqb⟩ (O.refl q hq'.1)).mp v
    exact ⟨q, hq, (ol_force_env_l hZF φ hc τ hτ).mpr hτφ⟩

end YesMetaZFC.SetTheory.OmegaLogic

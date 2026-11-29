import YesMetaZFC.Model.Forcing.Applications.Cohen.Presentation
import YesMetaZFC.Model.Forcing.Maximum.Normal
import YesMetaZFC.Model.Forcing.TwoStep.Top
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 规范 Cohen 名称的原公式规格

条件集、序关系与顶名称均为规范固定点，且在每个正条件下实现 Cohen 规格。
该关系以实际原公式表达，供内部集合构造与超限递归直接使用。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

def cohen_env_l (κ A T : M.Domain) : Env M 3 :=
  ((⟨fun _ => κ, fun _ => κ⟩ : Env M 1).push T).push A

def Cohen_names_d (I : kpair_convention_l.Interpretation M) (B R z κ A T t : M.Domain) : Prop :=
  (Name_d M B A ∧ Name_d M B T ∧ Name_d M B t) ∧
  (∀ s, s = A ∨ s = T ∨ s = t → Norm_name_d M I B R z s s) ∧
  (∀ p, M.mem p B → p ≠ z →
    Forces_d M B R z (cohen_m (.bound 2) .newest (.bound 1)) (cohen_env_l κ A T) p) ∧
  (∀ p, M.mem p B → p ≠ z →
    Forces_d M B R z (preord_m .newest (.bound 1)) (ord_env_l M A T) p) ∧
  ∀ p, M.mem p B → p ≠ z →
    Forces_d M B R z (top_m (.bound 1) (.bound 2) .newest) (top_env_l A T t) p

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Cohen_names_check_d / cohen_names_m (B R z κ A T t) in M using I satisfies cohen_names_read_l :=
  ⟪(name_sat_l(B, A) ∧ name_sat_l(B, T) ∧ name_sat_l(B, t)) ∧ (norm_name_sat_l(B, R, z, A, A) ∧
    norm_name_sat_l(B, R, z, T, T) ∧ norm_name_sat_l(B, R, z, t, t)) ∧
    force_all_anchor_sat_l[⟨cohen_m (.bound 2) .newest (.bound 1), cohen_m_freeClosed _ _ _ rfl rfl rfl⟩]
      (rowₛ[A,T,κ], B, R, z) ∧
    force_all_anchor_sat_l[⟨preord_m .newest (.bound 1), preord_m_freeClosed _ _ rfl rfl⟩]
      (rowₛ[A,T], B, R, z) ∧
    force_all_anchor_sat_l[⟨top_m (.bound 1) (.bound 2) .newest, top_m_freeClosed _ _ _ rfl rfl rfl⟩]
      (rowₛ[t,A,T], B, R, z)⟫

@[simp] theorem cohen_names_closed_l {n} (B R z κ A T t : Term n)
    (hB : B.freeSupport = []) (hR : R.freeSupport = []) (hz : z.freeSupport = [])
    (hκ : κ.freeSupport = []) (hA : A.freeSupport = []) (hT : T.freeSupport = []) (ht : t.freeSupport = []) :
    (cohen_names_m B R z κ A T t).FreeClosed :=
  cohen_names_m_freeClosed B R z κ A T t hB hR hz hκ hA hT ht

theorem cohen_names_sat_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M) {n}
    (ρ : Env M n) (B R z κ A T t : Term n) : Formula.satisfies ρ (cohen_names_m B R z κ A T t) ↔
      Cohen_names_d I (B.eval ρ) (R.eval ρ) (z.eval ρ) (κ.eval ρ) (A.eval ρ) (T.eval ρ) (t.eval ρ) := by
  simp only [cohen_names_read_l I hE, Cohen_names_check_d]
  have hc p := forces_env_l (B := B.eval ρ) (R := R.eval ρ) (z := z.eval ρ) hE
    (cohen_m (.bound 2) .newest (.bound 1)) (cohen_m_freeClosed _ _ _ rfl rfl rfl)
    (⟨Surface.sp_cons (A.eval ρ) (Surface.sp_cons (T.eval ρ) (Surface.sp_cons (κ.eval ρ) (Fin.elim0))), fun _ => B.eval ρ⟩ : Env M 3)
    (cohen_env_l (κ.eval ρ) (A.eval ρ) (T.eval ρ))
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))) p
  have hp p := forces_env_l (B := B.eval ρ) (R := R.eval ρ) (z := z.eval ρ) hE
    (preord_m .newest (.bound 1)) (preord_m_freeClosed _ _ rfl rfl)
    (⟨Surface.sp_cons (A.eval ρ) (Surface.sp_cons (T.eval ρ) (Fin.elim0)), fun _ => B.eval ρ⟩ : Env M 2)
    (ord_env_l M (A.eval ρ) (T.eval ρ)) (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) p
  have ht p := forces_env_l (B := B.eval ρ) (R := R.eval ρ) (z := z.eval ρ) hE
    (top_m (.bound 1) (.bound 2) .newest) (top_m_freeClosed _ _ _ rfl rfl rfl)
    (⟨Surface.sp_cons (t.eval ρ) (Surface.sp_cons (A.eval ρ) (Surface.sp_cons (T.eval ρ) (Fin.elim0))), fun _ => B.eval ρ⟩ : Env M 3)
    (top_env_l (A.eval ρ) (T.eval ρ) (t.eval ρ))
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))) p
  simp only [hc, hp, ht]
  refine ⟨fun h => ⟨h.1, ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, fun h => ?_⟩
  · intro s hs
    exact hs.elim (fun he => he.symm ▸ h.2.1.1)
      (fun hs => hs.elim (fun he => he.symm ▸ h.2.1.2.1) (fun he => he.symm ▸ h.2.1.2.2))
  · exact ⟨h.1, ⟨h.2.1 _ (Or.inl rfl), h.2.1 _ (Or.inr (Or.inl rfl)),
      h.2.1 _ (Or.inr (Or.inr rfl))⟩, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end YesMetaZFC.Model.Forcing.Internal

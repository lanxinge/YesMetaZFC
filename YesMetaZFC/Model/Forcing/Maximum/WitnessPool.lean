import YesMetaZFC.Model.Forcing.Names.PairConstruction

/-! # 原 ZF 中的有界局部见证池

原收集模式把每个条件上出现的原公式见证收紧到一个实际名称。条目保留原
见证条件作为权重，供一般最大值与唯一见证的混合构造共用。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z : M.Domain}

theoremₛ witness_pool_l (hZF : M.Models ZF) {n} (φ : UnarySchema n) (ρ : Env M n) :
    ∃ A, Name_d M B A ∧
      (∀ s p, Entry_d M s p A → Forces_d M B R z φ.code.erase (ρ.push s) p) ∧
      ∀ p, M.mem p B → ∀ v, Name_d M B v → Forces_d M B R z φ.code.erase (ρ.push v) p →
        ∃ s, Entry_d M s p A := by
  classical
  obtainₛ e, he := ⟪∅[M]⟫
  have hen := name_empty_l M (KP.exists_pair (ZF.modelsKP hZF)) B e he
  let δ := ((ρ.push B).push R).push z
  let es : Fin n → Term (n+5) := fun i => .bound ⟨i.val+5, by omega⟩
  have hδ a b : (⟨fun i => (es i).eval ((δ.push a).push b), ((δ.push a).push b).free⟩ : Env M n) = ρ := by
    cases ρ; rfl
  obtainₛ S₀, hS₀ := ⟪∀ p ∈ B, ∃ t ∈ S₀, witness_sat_l[φ] (ρ, B, R, z, p, t)⟫
  case total =>
    intro p _
    by_cases h : ∃ v, Name_d M B v ∧ Forces_d M B R z φ.code.erase (ρ.push v) p
    · obtain_dep ⟨v, hv, hφ⟩ := h
      exact ⟨v, hv, fun _ _ _ => hφ⟩
    · exact ⟨e, hen, fun v hn hφ => (h ⟨v, hn, hφ⟩).elim⟩
  obtainₛ S, hS := ⟪s ∈ S₀ | Name_d(B, s)⟫
  let χ : BinarySchema (n+3) := {
    code := closedₛ[force_at_closed_l _ _ _ _ _ _ φ.code.closed (Fin.cases rfl (fun _ => rfl)) rfl rfl rfl rfl] force_at_m φ.code.erase (Fin.cases (.bound 1) es) (.bound 4) (.bound 3) (.bound 2) .newest }
  have hχ s p : χ.denote δ s p ↔ Forces_d M B R z φ.code.erase (ρ.push s) p := by
    simp only [schema_eval, χ, force_at_sat_l, args_cons_l, hδ]
    rfl
  obtain_dep ⟨A, hA, _, hAE⟩ := name_comp_l M hZF χ δ B S (fun s hs => ((hS s).mp hs).2)
  refine ⟨A, hA, fun s p hsp => (hχ s p).mp (((hAE s p).mp hsp).2.2), ?_⟩
  intro p hp v hv hφ
  obtain_dep ⟨s, hs, hw⟩ := hS₀ p hp
  obtain ⟨hsN, hw⟩ := hw
  exact ⟨s, (hAE s p).mpr ⟨(hS s).mpr ⟨hs, hsN⟩, hp, (hχ s p).mpr (hw v hv hφ)⟩⟩

end YesMetaZFC.Model.Forcing.Internal

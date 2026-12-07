import YesMetaZFC.SetTheory.LargeCardinal.Game.SavedNode
import YesMetaZFC.SetTheory.LargeCardinal.Game.Basis

/-! # 历史行的共同根图与固定低层

每行保留其反射层来自同一根的实际图，并记录旧回答域高于固定锚点。
旧根图随树的真正扩张保留；新行使用产生该行的奇数结点根图。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

noncomputable def Tg_saved_high_d (Y R ω V q γ : M.Domain) : Prop :=
  ∃ v : Fin 54 → M.Domain, Tg_saved_code_d Y R ω V q v ∧ M.MemberSubset γ (v 15)

set_predicate existing Tg_saved_high_d / tg_saved_high0_m (Y R ω V q γ) bound in M :=
  ⟪∃ v : 54, tg_saved_code_sat_l(Y, R, ω, V, q, v) ∧ γ ⊆ v[15]⟫

theorem tg_saved_high0_closed_l : tg_saved_high0_m.FreeClosed := tg_saved_high0_m_freeClosed

noncomputable def tg_saved_high_m {d} (Y R ω V q γ : Term d) : Formula 1 d :=
  tg_saved_high0_m.bind (fun i => [Y,R,ω,V,q,γ].get i)

@[simp] theorem tg_saved_high_closed_l {d} (Y R ω V q γ : Term d)
    (hY : Y.freeSupport = []) (hR : R.freeSupport = []) (hω : ω.freeSupport = []) (hV : V.freeSupport = []) (hq : q.freeSupport = []) (hγ : γ.freeSupport = []) : (tg_saved_high_m Y R ω V q γ).FreeClosed :=
  (Definitional.Formula.freeClosed_bind_iff_of_closed _ (Fin.cases hY (Fin.cases hR (Fin.cases hω (Fin.cases hV (Fin.cases hq (Fin.cases hγ (fun i => Fin.elim0 i))))))) _).mpr tg_saved_high0_closed_l

theorem tg_saved_high_sat_l {d} (ρ : Env M d) (Y R ω V q γ : Term d) :
    Formula.satisfies ρ (tg_saved_high_m Y R ω V q γ) ↔ Tg_saved_high_d (Y.eval ρ) (R.eval ρ) (ω.eval ρ) (V.eval ρ) (q.eval ρ) (γ.eval ρ) := by
  rw [tg_saved_high_m, Formula.satisfies_bind, tg_saved_high0_sat_l]
  rfl

variable (I : kpair_convention_l.Interpretation M)

set_predicate Tg_past_roots_d / tg_past_roots_m (ω H G o Cᵣ γ Z) in M using I :=
  ⟪∀ m i Y R μ K η C L V q, Tg_past_at_d(H, m, i, Y, R, μ, K, η, C, L, V, q) →
    (∃ π, It_map_d(G, o, i, π) ∧ esp_entry(Cᵣ, C, π) ∧
    Tg_anchor_d(γ, Z, Y, R, π)) ∧ tg_saved_high_sat_l(Y, R, ω, V, q, γ)⟫

theorem tg_past_roots_empty_l {ω H G o Cᵣ γ Z : M.Domain} (empty : ∀ x, ¬ M.mem x H) :
    Tg_past_roots_d I ω H G o Cᵣ γ Z :=
  fun _ _ _ _ _ _ _ _ _ _ _ ⟨_, ⟨p, _, hp⟩, _⟩ => (empty p hp).elim

theorem Tg_past_roots_d.extend_l {ω H G G' o Cᵣ γ Z : M.Domain} (roots : Tg_past_roots_d I ω H G o Cᵣ γ Z)
    (keep : ∀ i π, It_map_d G o i π → It_map_d G' o i π) : Tg_past_roots_d I ω H G' o Cᵣ γ Z := by
  intro m i Y R μ K η C L V q row
  obtain_dep ⟨⟨π, edge, image, anchor⟩, high⟩ := roots m i Y R μ K η C L V q row
  exact ⟨⟨π, keep i π edge, image, anchor⟩, high⟩

variable (hZF : M.Models ZF)

/-- 实际追加的同一行保存它的根图和回答域下界。 -/
theorem Tg_past_roots_d.push_l {ω n H n' H' X b G o Cᵣ γ Z i Y R μ K η C L V q π : M.Domain}
    (updated : Tg_past_d hZF ω n' H' X b) (succ : M.SuccessorOf n' n)
    (newest : Tg_past_at_d H' n i Y R μ K η C L V q)
    (entries : ∀ m r, M.mem m n → (Rd_entry_d m r H' ↔ Rd_entry_d m r H))
    (roots : Tg_past_roots_d I ω H G o Cᵣ γ Z)
    (edge : It_map_d G o i π) (image : Rd_entry_d Cᵣ C π) (anchor : Tg_anchor_d I γ Z Y R π)
    (high : Tg_saved_high_d Y R ω V q γ) : Tg_past_roots_d I ω H' G o Cᵣ γ Z := by
  intro m i₀ Y₀ R₀ μ₀ K₀ η₀ C₀ L₀ V₀ q₀ row
  obtain_dep ⟨r, hr, cell⟩ := row
  rcases (succ m).mp ((updated.sequence.2.2 m).mpr ⟨r, hr⟩) with lt | eq
  · exact roots m i₀ Y₀ R₀ μ₀ K₀ η₀ C₀ L₀ V₀ q₀ ⟨r, (entries m r lt).mp hr, cell⟩
  · have eq := hZF.1.eq_of_same_members m n eq
    subst m
    obtain_dep ⟨s, hs, cell'⟩ := newest
    have eq := updated.sequence.2.1.2 n r s hr hs
    subst s
    have eq := rt_tuple_inj_l cell cell'
    have ei : i₀ = i := congrFun eq 0; have eY : Y₀ = Y := congrFun eq 1
    have eR : R₀ = R := congrFun eq 2
    have eC : C₀ = C := congrFun eq 6; have eV : V₀ = V := congrFun eq 8; have eq' : q₀ = q := congrFun eq 9
    subst i₀ Y₀ R₀ C₀ V₀ q₀
    exact ⟨⟨π, edge, image, anchor⟩, high⟩

end YesMetaZFC.SetTheory.LargeCardinal

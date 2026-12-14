import YesMetaZFC.SetTheory.Ideal.ClubIntersection
import YesMetaZFC.SetTheory.DependentChoice

/-! # 正则基数上的二元见证闭点

逐行选择见证，再按行号对各自的闭点集取对角交。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {ω κ : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ oc_binary_club_l (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
    {n} (φ : BinarySchema (n+1)) (ρ : Env M n)
    (total : ∀ i, M.mem i κ → ∀ x, M.mem x κ → ∃ y, M.mem y κ ∧ φ.denote (ρ.push i) x y) :
    ∃ H, Oc_club_d κ H ∧ ∀ a, M.mem a H → ∀ i, M.mem i a →
      ∀ x, M.mem x a → ∃ y, M.mem y a ∧ φ.denote (ρ.push i) x y := by
  obtainₛ P, pow := ⟪𝒫(κ)⟫
  let σ : Fin (n+1) → Term (n+6) := Fin.cases (.bound 4) (fun t => .bound ⟨t.val+6,by omega⟩)
  let ψ : BinarySchema (n+1) := ⟨closedₛ[by
      refine ⟨oc_club_m_freeClosed _ _ rfl rfl,?_⟩
      simp -implicitDefEqProofs
      exact binary_pred_closed_l _ _ _ _ (Fin.cases rfl (fun _ => rfl)) rfl rfl]
    .conj (oc_club_m (.bound 2) .newest) (Formula.forallMem .newest (Formula.forallMem .newest
      (Formula.existsMem (.bound 1) (binary_pred_m φ σ (.bound 1) .newest))))⟩
  have read i D : ψ.denote (ρ.push κ) i D ↔ Oc_club_d κ D ∧
      ∀ a, M.mem a D → ∀ x, M.mem x a → ∃ y, M.mem y a ∧ φ.denote (ρ.push i) x y := by
    simp only [ψ,schema_eval,Formula.satisfies_conj_iff,oc_club_sat_l,Formula.satisfies_forallMem_iff,
      Formula.satisfies_existsMem_iff,binary_pred_sat_l]
    refine and_congr Iff.rfl (forall_congr' fun a => imp_congr_right fun _ =>
      forall_congr' fun x => imp_congr_right fun _ => exists_congr fun y => and_congr_right fun _ => ?_)
    exact Formula.closed_env_l _ φ.code.closed (funext (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun _ => rfl)))))
  obtain_dep ⟨g,fg,hit⟩ := ZFC.uniformize_formula_l I C ψ (ρ.push κ) (X := κ) (Y := P) (by
    intro i ik
    obtain_dep ⟨f,fn,sel⟩ := ZFC.uniformize_formula_l I C φ (ρ.push i) (total i ik)
    obtain_dep ⟨D,cd,fix⟩ := oc_fn_club_l I Z hw wk reg (fn0_of_function_l k fn)
    refine ⟨D,(pow D).mpr cd.1.1,(read i D).mpr ⟨cd,fun a ad x xa => ?_⟩⟩
    obtain_dep ⟨y,_,xy⟩ := fn.2.2 x (reg.isCardinal.1.transitive a (cd.1.1 a ad) x xa)
    exact ⟨y,((fix a).mp ad).2.2 x y xa xy,sel x y xy⟩)
  obtain_dep ⟨H,ch,diag⟩ := oc_diagonal_club_l I Z hw wk reg (fn0_of_function_l k fg)
    (fun i D id => ((read i D).mp (hit i D id)).1)
  refine ⟨H,ch,fun a ah i ia => ?_⟩
  obtain_dep ⟨D,_,id⟩ := fg.2.2 i (reg.isCardinal.1.transitive a (ch.1.1 a ah) i ia)
  exact ((read i D).mp (hit i D id)).2 a (((diag a).mp ah).2 i D ia id)

end YesMetaZFC.SetTheory.Ideal

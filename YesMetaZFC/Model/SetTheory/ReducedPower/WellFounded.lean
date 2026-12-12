import YesMetaZFC.Model.SetTheory.ReducedPower.SourceModel
import YesMetaZFC.SetTheory.Collapse.RelationSequence

/-! # 可数交非空的滤基保持原关系的良基性

从商中的下降列同时选择实际代表函数及每一条边的测度见证。在见证
的共同点求所有代表函数的值，便得到原关系中的下降列。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
private set_predicate Rp_descent_row_d / rp_descent_row_m (a X R i B) in M using (kp_pair_l k), k.1 :=
  ⟪∃ j f g, KP.succ0_sat_l(j,i) ∧ Rd_entry_d(j,f,a) ∧ Rd_entry_d(i,g,a) ∧
    (∀ v ∈ B, ∃ x ∈ X, ∃ y ∈ X, Rd_entry_d(v,x,f) ∧ Rd_entry_d(v,y,g) ∧ Rd_entry_d(x,y,R))⟫

theorem rp_wf_of_countable_inter_l (Z : M.Models ZFC) {ω D X R U c G p C T : M.Domain}
    (hw : M.IsOmega ω) (hR : Wf_rel_d X R)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))) D X U R c G p C T)
    (common : ∀ F, Fn0_d ω U F → ∃ v, M.mem v D ∧ ∀ i B, Rd_entry_d i B F → M.mem v B) :
    Wf_rel_d C T := by
  let z := ZFC.models_zf_l Z
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  apply wf_of_no_desc_l z (ZFC.dc_l I Z hw)
  intro e fe desc
  obtain_dep ⟨a, ha, reps⟩ := rp_representatives_l I Z h.map (fn0_function_l k fe)
  let ρ : Env M 3 := ⟨Fin.cases a (Fin.cases X (fun _ => R)), fun _ => R⟩
  let φ : BinarySchema 3 := ⟨closedₛ rp_descent_row_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  have sat i B : φ.denote ρ i B ↔ Rp_descent_row_d a X R i B := readₛ rp_descent_row_sat_l k ..
  obtain_dep ⟨F, fF, rows⟩ := ZFC.uniformize_formula_l I Z φ ρ (X := ω) (Y := U) (by
    intro i hi
    obtain_dep ⟨j, ij, hj⟩ := hw.1.2 i hi
    obtain_dep ⟨f, fg, jf⟩ := ha.2.2 j hj
    obtain_dep ⟨g, gg, ig⟩ := ha.2.2 i hi
    obtain_dep ⟨y', _, fy⟩ := h.map.projection.2.2 f fg
    obtain_dep ⟨x', _, gx⟩ := h.map.projection.2.2 g gg
    have jy' := reps j hj f y' jf fy
    have ix' := reps i hi g x' ig gx
    obtain_dep ⟨B, bu, edge⟩ := (h.relation f g y' x' fy gx).mp (desc i j x' y' ij ix' jy')
    exact ⟨B, bu, (sat i B).mpr ⟨j, f, g, ij, jf, ig, edge⟩⟩)
  obtain_dep ⟨v, vd, hits⟩ := common F (fn0_of_function_l k fF)
  let η : Env M 2 := ⟨Fin.cases a (fun _ => v), fun _ => v⟩
  let ψ : BinarySchema 2 := ⟨closedₛ .existsE (.conj
    (rd_entry0_m (.bound 2) .newest (.bound 3)) (rd_entry0_m (.bound 4) (.bound 1) .newest))⟩
  have val i x : ψ.denote η i x ↔ ∃ g, Rd_entry_d i g a ∧ Rd_entry_d v x g := by
    simp only [ψ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, rd_entry0_sat_l k.1]
    rfl
  obtain_dep ⟨t, ft, values⟩ := ZFC.uniformize_formula_l I Z ψ η (X := ω) (Y := X) (by
    intro i hi
    obtain_dep ⟨g, gg, ig⟩ := ha.2.2 i hi
    obtain_dep ⟨x, xx, vx⟩ := (h.map.functions g gg).2.1 v vd
    exact ⟨x, xx, (val i x).mpr ⟨g, ig, vx⟩⟩)
  apply wf_no_desc_l z hw hR (fn0_of_function_l k ft)
  intro i j x y ij ix jy
  obtain_dep ⟨B, _, ib⟩ := fF.2.2 i (ft.input_mem_of_pairMember ix)
  obtain_dep ⟨j', f, g, ij', jf, ig, hB⟩ := (sat i B).mp (rows i B ib)
  obtain_dep ⟨y', hy', x', hx', vy', vx', less⟩ := hB v (hits i B ib)
  have ej := ij'.eq k.1 ij
  subst j'
  obtain_dep ⟨g', ig', vx⟩ := (val i x).mp (values i x ix)
  obtain_dep ⟨f', jf', vy⟩ := (val j y).mp (values j y jy)
  have g'g := ha.1.2 i g' g ig' ig
  have f'f := ha.1.2 j f' f jf' jf
  subst g' f'
  have eg := (fn0_function_l k (h.map.functions g (ha.output_mem_of_pairMember ig))).1.2 v x' x vx' vx
  have ef := (fn0_function_l k (h.map.functions f (ha.output_mem_of_pairMember jf))).1.2 v y' y vy' vy
  exact ef ▸ eg ▸ less

end YesMetaZFC.SetTheory.Internal

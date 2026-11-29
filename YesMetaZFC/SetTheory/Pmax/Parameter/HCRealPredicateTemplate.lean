import YesMetaZFC.SetTheory.Pmax.Parameter.HCRealAtomSyntax
import YesMetaZFC.SetTheory.Pmax.Parameter.HCRealPredicateRows

/-! # 集合谓词 A 的实数模板 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Relative
universe u
variable {M : Structure.{u}}

private def kc_real_to_graph_m {n} (f g b r e z : Term n) : Formula 1 n :=
  let core := .conj (rd_entry0_m (.bound 1) .newest r.weaken.weaken.weaken)
    (kc_pair_row_m f.weaken.weaken.weaken g.weaken.weaken.weaken b.weaken.weaken.weaken
      e.weaken.weaken.weaken (.bound 1) .newest (.bound 2))
  kc_all_m f (.imp (kc_edge_m f.weaken g.weaken b.weaken .newest z.weaken)
    (kc_some_m f.weaken (kc_some_m f.weaken.weaken core)))

private def kc_real_from_graph_m {n} (f g b r e z : Term n) : Formula 1 n :=
  let core := .conj (kc_edge_m f.weaken.weaken.weaken g.weaken.weaken.weaken b.weaken.weaken.weaken
      .newest z.weaken.weaken.weaken)
    (kc_pair_row_m f.weaken.weaken.weaken g.weaken.weaken.weaken b.weaken.weaken.weaken
      e.weaken.weaken.weaken (.bound 2) (.bound 1) .newest)
  kc_all_m f (kc_all_m f.weaken (.imp (rd_entry0_m (.bound 1) .newest r.weaken.weaken)
    (kc_some_m f.weaken.weaken core)))

private def kc_real_rows_m {n} (f g b r e z : Term n) : Formula 1 n :=
  .conj (kc_real_to_graph_m f g b r e z) (kc_real_from_graph_m f g b r e z)

private theorem kc_real_rows_delta_l {n} (f g b r e z : Term n) : (kc_real_rows_m f g b r e z).IsDelta0 :=
  .conj (kc_all_delta_l (.imp (kc_edge_delta_l ..)
      (kc_some_delta_l (kc_some_delta_l (.conj (rd_entry0_delta_l ..) (kc_pair_row_delta_l ..))))))
    (kc_all_delta_l (kc_all_delta_l (.imp (rd_entry0_delta_l ..)
      (kc_some_delta_l (.conj (kc_edge_delta_l ..) (kc_pair_row_delta_l ..))))))

private theorem kc_real_rows_closed_l {n} (f g b r e z : Term n) (hf : f.freeSupport = [])
    (hg : g.freeSupport = []) (hb : b.freeSupport = []) (hr : r.freeSupport = [])
    (he : e.freeSupport = []) (hz : z.freeSupport = []) : (kc_real_rows_m f g b r e z).FreeClosed := by
  refine ⟨kc_all_closed_l _ _ hf ⟨kc_edge_closed_l _ _ _ _ _ (by simpa using hf)
    (by simpa using hg) (by simpa using hb) rfl (by simpa using hz),?_⟩,
    kc_all_closed_l _ _ hf (kc_all_closed_l _ _ (by simpa using hf) ⟨?_,?_⟩)⟩
  · refine kc_some_closed_l _ _ (by simpa using hf) (kc_some_closed_l _ _ (by simpa using hf)
      ⟨?_,kc_pair_row_closed_l _ _ _ _ _ _ _ (by simpa using hf) (by simpa using hg) (by simpa using hb)
        (by simpa using he) rfl rfl rfl⟩)
    simp -implicitDefEqProofs [rd_entry0_m,kpair0_m,pair0_m,Definitional.Formula.FreeClosed,hr]
  · simp -implicitDefEqProofs [rd_entry0_m,kpair0_m,pair0_m,Definitional.Formula.FreeClosed,hr]
  · exact kc_some_closed_l _ _ (by simpa using hf) ⟨kc_edge_closed_l _ _ _ _ _ (by simpa using hf)
      (by simpa using hg) (by simpa using hb) rfl (by simpa using hz),
      kc_pair_row_closed_l _ _ _ _ _ _ _ (by simpa using hf) (by simpa using hg) (by simpa using hb)
        (by simpa using he) rfl rfl rfl⟩

private theorem kc_real_rows_sat_l (E : Extensional M) {n} (ρ : Env M n) (f g b r e z : Term n)
    {ω : M.Domain} (ff : Fn0_d ω ω (f.eval ρ)) :
    Formula.satisfies ρ (kc_real_rows_m f g b r e z) ↔
      Kc_real_rows_d ω (z.eval ρ) (f.eval ρ) (g.eval ρ) (b.eval ρ) (r.eval ρ) (e.eval ρ) := by
  have f₁ (i : M.Domain) : Fn0_d ω ω (f.weaken.eval (ρ.push i)) := by
    simpa only [Definitional.Term.eval_weaken] using ff
  have f₂ (i j : M.Domain) : Fn0_d ω ω (f.weaken.weaken.eval ((ρ.push i).push j)) := by
    simpa only [Definitional.Term.eval_weaken] using ff
  have f₃ (i j k : M.Domain) : Fn0_d ω ω (f.weaken.weaken.weaken.eval (((ρ.push i).push j).push k)) := by
    simpa only [Definitional.Term.eval_weaken] using ff
  simp only [kc_real_rows_m,kc_real_to_graph_m,kc_real_from_graph_m,Formula.satisfies_conj_iff,
    kc_all_sat_l ρ _ _ ff,kc_all_sat_l _ _ _ (f₁ _),kc_some_sat_l _ _ _ (f₁ _),kc_some_sat_l _ _ _ (f₂ _ _),
    Formula.satisfies_imp_iff,rd_entry0_sat_l E,kc_edge_sat_l E,kc_pair_row_sat_l E _ _ _ _ _ _ _ _ (f₃ _ _ _),
    Definitional.Term.eval_newest,Definitional.Term.eval_weaken,Kc_real_rows_d]
  rfl

private def kc_real_point_m : Formula 1 5 :=
  kc_point_m (.bound 2) (kc_real_rows_m (.bound 3) (.bound 4) (.bound 5) (.bound 2) (.bound 1) .newest)

/-- 量化实际实数 r，检查 A(r)，再用第二个实数校准并比较根与 r 的实际图。 -/
def kc_pred_t : Rt_form_m 3 :=
  .existsR (.conj (.holds 0) (.existsR
    (.conj (.bounded (kc_nat_rows_m (.bound 2) (.bound 3) (.bound 4) .newest)
        (kc_nat_rows_closed_l _ _ _ _ rfl rfl rfl rfl) (kc_nat_rows_delta_l ..))
      (.bounded kc_real_point_m (kc_point_closed_l _ rfl (kc_real_rows_closed_l _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl))
        (kc_point_delta_l _ (kc_real_rows_delta_l ..))))))

private theorem kc_pred_sat_l (E : Extensional M) {ω z A B f g b : M.Domain} (ff : Fn0_d ω ω f)
    (hz : ∀ x, ¬ M.mem x z) (zw : M.mem z ω) :
    Rt_truth_d A B kc_pred_t (fun i => [f,g,b].get i) ↔
      ∃ r, M.mem r B ∧ M.mem r A ∧ ∃ e, M.mem e B ∧ Kc_nat_rows_d ω f g b e ∧ Kc_real_rows_d ω z f g b r e := by
  let v : Fin 3 → M.Domain := fun i => [f,g,b].get i
  let ρ (r e : M.Domain) : Env M 5 := ⟨Fin.cases e (Fin.cases r v),fun _ => A⟩
  have nat r e : Formula.satisfies (ρ r e) (kc_nat_rows_m (.bound 2) (.bound 3) (.bound 4) .newest) ↔
      Kc_nat_rows_d ω f g b e := kc_nat_rows_sat_l E (ρ r e) (.bound 2) (.bound 3) (.bound 4) .newest ff
  have graph r e : Formula.satisfies (ρ r e) kc_real_point_m ↔ Kc_real_rows_d ω z f g b r e :=
    (kc_point_sat_l E (ρ r e) (.bound 2) _ ff hz zw).trans
      (kc_real_rows_sat_l E ((ρ r e).push z) (.bound 3) (.bound 4) (.bound 5) (.bound 2) (.bound 1) .newest ff)
  change (∃ r, M.mem r B ∧ M.mem r A ∧ ∃ e, M.mem e B ∧
    Formula.satisfies (ρ r e) (kc_nat_rows_m (.bound 2) (.bound 3) (.bound 4) .newest) ∧
    Formula.satisfies (ρ r e) kc_real_point_m) ↔ _
  exact exists_congr fun r => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun e => and_congr_right fun _ => and_congr (nat r e) (graph r e)

/-- A 的实数模板与坍塌后的对象满足 A 完全等价。 -/
theorem kc_pred_truth_l (Z : M.Models ZF) {ω z A B f g b D T F x : M.Domain} (hw : M.IsOmega ω)
    (ff : Fn0_d ω ω f) (hz : ∀ t, ¬ M.mem t z) (zw : M.mem z ω)
    (Breal : ∀ r, M.mem r B ↔ Fn0_d ω ω r) (sub : M.MemberSubset A B)
    (cert : Kc_iso_d ω z f g b D T F x) :
    Rt_truth_d A B kc_pred_t (fun i => [f,g,b].get i) ↔ M.mem x A := by
  refine (kc_pred_sat_l Z.1 ff hz zw).trans ?_
  constructor
  · rintro ⟨r,rB,rA,e,eB,nat,graph⟩
    have eq := (kc_real_rows_l Z hw ((Breal e).mp eB) ((Breal r).mp rB) cert nat).mp graph
    exact eq.symm ▸ rA
  · intro xA
    have xB := sub x xA
    have xf := (Breal x).mp xB
    obtain ⟨e,ef,nat,_⟩ := kc_nat_rows_exists_l Z hw cert xf
    exact ⟨x,xB,xA,e,(Breal e).mpr ef,nat,(kc_real_rows_l Z hw ef xf cert nat).mpr rfl⟩

end YesMetaZFC.SetTheory.Pmax

import YesMetaZFC.SetTheory.Pmax.Condition.IterabilityAbsolute
import YesMetaZFC.SetTheory.Pmax.Parameter.HCSourceFormula
import YesMetaZFC.SetTheory.Pmax.Parameter.HCFormulaTruth
import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperBudgetStep
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordBounded

/-! # 可迭代性的有限 HC 公式 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

private noncomputable def co_short_cols_l {α : Type u} (a : Fin 7 → α) (b : Fin 16 → α) : Fin 17 → α :=
  fun i => [a 0,a 1,a 2,b 0,b 1,b 2,b 3,a 3,a 4,a 5,b 4,b 5,b 6,b 7,b 8,b 9,a 6].get i

private noncomputable def co_short_slot_l (i : Fin 16) : Term (8+16) := .bound ⟨i.val,by omega⟩

private noncomputable def co_short_extra_l (i : Fin 6) : Term (8+16) := co_short_slot_l (Fin.natAdd 10 i)

private noncomputable def co_short_base_l (i : Fin 7) : Term (8+16) := rt_lift_m 16 (.bound i.succ)

private noncomputable def co_short_hc_body_l : Formula 1 8 :=
  rt_bexists_m 16 .newest (co_short_check_m (co_short_cols_l co_short_base_l co_short_slot_l) co_short_extra_l)

private theorem co_short_hc_closed_l : co_short_hc_body_l.FreeClosed :=
  rt_bexists_closed_l _ _ rfl (co_short_check_m_freeClosed _ _ (by decide) (by decide))

/-- 参数依次为 ω、程序字母域、原语法码域、零、根理想高度、根理想、根成员图码。 -/
noncomputable def co_iterable_hc_m : Kh_form_m 7 :=
  .neg (.existsE (Kh_form_m.of_formula_l co_short_hc_body_l co_short_hc_closed_l))

private theorem co_short_hc_body_sat_l (k : M.Models KP) (a : Fin 7 → M.Domain) (B : M.Domain) :
    Formula.satisfies (⟨Fin.cases B a,fun _ => B⟩ : Env M 8) co_short_hc_body_l ↔
      ∃ u : Fin 16 → M.Domain, (∀ i, M.mem (u i) B) ∧
        Co_short_check_d k (co_short_cols_l a u) (fun j => u (Fin.natAdd 10 j)) := by
  let ρ : Env M 8 := ⟨Fin.cases B a,fun _ => B⟩
  refine (rt_bexists_sat_l ρ ..).trans (exists_congr fun u => and_congr_right fun _ => ?_)
  refine (co_short_check_sat_l k (rt_push_d ρ 16 u) ..).trans ?_
  have lhs (i : Fin 7) : (co_short_base_l i).eval (rt_push_d ρ 16 u) = a i :=
    rt_lift_eval_l ρ u (.bound i.succ)
  have rhs (i : Fin 16) : (co_short_slot_l i).eval (rt_push_d ρ 16 u) = u i :=
    rt_push_new_l ρ u i
  have cols : ∀ i, ((co_short_cols_l co_short_base_l co_short_slot_l) i).eval (rt_push_d ρ 16 u) =
      co_short_cols_l a u i := by
    intro i
    let l := [co_short_base_l 0,co_short_base_l 1,co_short_base_l 2,co_short_slot_l 0,co_short_slot_l 1,
      co_short_slot_l 2,co_short_slot_l 3,co_short_base_l 3,co_short_base_l 4,co_short_base_l 5,
      co_short_slot_l 4,co_short_slot_l 5,co_short_slot_l 6,co_short_slot_l 7,co_short_slot_l 8,
      co_short_slot_l 9,co_short_base_l 6]
    refine (List.getElem_map (fun t => t.eval (rt_push_d ρ 16 u)) (l := l) (h := i.isLt)).symm.trans ?_
    simp only [l,List.map_cons,List.map_nil,lhs,rhs,co_short_cols_l,List.get_eq_getElem]
  rw [funext cols,show (fun j => (co_short_extra_l j).eval (rt_push_d ρ 16 u)) =
    (fun j => u (Fin.natAdd 10 j)) from funext fun j => rhs _]

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 若根的实际语法和有界见证统一化可用，则否定一个 HC 句子恰排除全长坏历史。
    向前使用档案的下降图，向后使用首次坏行的可数缩窗。 -/
theorem co_iterable_hc_truth_l {ω Ω z c X R κ J P L C A : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω)
    (zero : ∀ a, ¬ M.mem a z) (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (count : M.CardinalLessOrEqual I X ω) (κX : M.mem κ X) (jX : M.mem J X)
    (kx : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (th : Sc_theory_d I ω X R) (un : Sc_uniform_d I ω X R κ)
    (pair : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P) (codes : Scode_d I ω C) :
    let v : Fin 7 → M.Domain := fun i => [ω,L,C,z,κ,J,c].get i
    (∀ i, Kh_counted_d ω (v i)) ∧
      (Kh_truth_d A (Kh_counted_d ω) co_iterable_hc_m v ↔ Co_iterable_d Z ω Ω z c κ J) := by
  classical
  obtain_dep ⟨g,id⟩ := ZF.exists_identityBijection Z I ω
  have wΩ := (hΩ.2 ω (hw.isOrdinal K)).mpr ⟨g,id.1⟩
  have reg := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,g,id.1⟩ hΩ
  let lim := reg.isLimitOrdinal
  obtain_dep ⟨H,hH⟩ := ZF.h_exists_l I Z reg.isCardinal
  have wH := ZF.h_ordinal_l I Z lim hH wΩ
  obtain_dep ⟨LH,CH⟩ := co_iter_syntax_hc_l CM hw reg wΩ hH pair ops codes
  have xH := (hH X).mpr (ZF.hmem_of_subset_l I Z lim tr (fun _ h => h) wΩ count)
  have rH := ZFC.h_relation_l CM hw reg wΩ hH xH xH (R := R) (fun t ht => by
    obtain_dep ⟨x,y,xy⟩ := src.1.2.2.1 t ht
    obtain_dep ⟨hx,hy,_⟩ := (src.2 x y).mp ⟨t,xy,ht⟩
    exact ⟨x,hx,y,hy,xy⟩)
  have cH := ZFC.h_kpair_l CM hw reg wΩ hH src.1.1 xH rH
  have zH := ZF.h_transitive_l I Z hH ω wH z (hw.1.1.elim fun a ⟨ha,aw⟩ =>
    (Z.1.eq_of_same_members _ _ fun x => iff_of_false (ha x) (zero x)) ▸ aw)
  let v : Fin 7 → M.Domain := fun i => [ω,L,C,z,κ,J,c].get i
  let S := Kh_counted_d ω
  have small x : S x ↔ M.mem x H := (kc_cover_hmem_l Z hΩ wΩ).trans (hH x).symm
  have down x (hx : S x) y (hy : M.mem y x) : S y :=
    (small y).mpr (ZF.h_transitive_l I Z hH x ((small x).mp hx) y hy)
  have own : ∀ i, M.mem (v i) H :=
    Fin.cases wH (Fin.cases LH (Fin.cases CH (Fin.cases zH
      (Fin.cases (ZF.h_transitive_l I Z hH X xH κ κX)
        (Fin.cases (ZF.h_transitive_l I Z hH X xH J jX) (Fin.cases cH fun i => i.elim0))))))
  have valid i := (small (v i)).mpr (own i)
  refine ⟨valid,?_⟩
  have read B (bH : S B) :
      Kh_truth_d A S (Kh_form_m.of_formula_l co_short_hc_body_l co_short_hc_closed_l) (Fin.cases B v) ↔
        ∃ u : Fin 16 → M.Domain, (∀ i, M.mem (u i) B) ∧
          Co_short_check_d K (co_short_cols_l v u) (fun j => u (Fin.natAdd 10 j)) :=
    (kh_delta0_truth_l Z.1 A down co_short_hc_body_l co_short_hc_closed_l
      (rt_bexists_delta_l _ (co_short_check_delta_l ..)) _ (Fin.cases bH valid) bH).trans
      (co_short_hc_body_sat_l K v B)
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have bad := (co_short_bad_iff_l CM wf hw zero hΩ).mpr no
    obtain_dep ⟨α,T,Q,G,H₀,i,b,B,R,f,a,_,arc,small₁,small₂⟩ :=
      co_short_archive_hc_l CM hw hΩ hH zero src.1 tr count κX jX kx th un pair ops codes LH CH bad
    let u : Fin (10+6) → M.Domain :=
      Fin.addCases (motive := fun _ => M.Domain) (fun j : Fin 10 => [α,T,Q,G,H₀,i,b,B,R,f].get j) a
    have uH : ∀ j, M.mem (u j) H := Fin.addCases (motive := fun j => M.mem (u j) H)
      (fun j => by simpa [u] using small₁ j) (fun j => by simpa [u] using small₂ j)
    obtain_dep ⟨U,fin,entries⟩ := ZF.finite_params_l I Z hw u
    have uMem := (small U).mpr (ZFC.h_small_closed_l I CM hw reg wΩ hH (fun x hx => by
      obtain ⟨j,rfl⟩ := (entries x).mp hx
      exact uH j) wΩ (ZF.finite_countable_l I Z hw fin))
    have extra : (fun j => u (Fin.natAdd 10 j)) = a := funext fun j => Fin.addCases_right ..
    exact h ⟨U,uMem,(read U uMem).mpr ⟨u,fun j => (entries _).mpr ⟨j,rfl⟩,extra.symm ▸ arc⟩⟩
  · rintro it ⟨U,uH,truth⟩
    obtain_dep ⟨u,inside,chk⟩ := (read U uH).mp truth
    obtain_dep ⟨hist,_,root,last,mdl,desc⟩ := chk
    have sm := (smdl0_iff_l K).mp mdl
    obtain_dep ⟨diag,line,steps,limits⟩ := Il_history0_d.read_l Z hw root src.1 kx pair ops codes hist
    have aΩ := Prep.h_ordinal_lt_of_mem_l CM reg.isCardinal hH diag.order.ordinal
      ((small _).mp (down U uH _ (inside 0)))
    have bound j (jα : M.mem j (u 0)) : j = Ω ∨ M.mem j Ω :=
      .inr (hΩ.1.transitive _ aΩ j jα)
    exact il_descent_not_wf_l Z hw sm desc (it _ _ _ _ _ bound diag line root steps limits _ _ _ _ last sm)

end YesMetaZFC.SetTheory.Pmax

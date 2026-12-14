import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderPresentation
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerPower
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSubsetHull

/-! # 可迭代层的临界点没有到有界幂集的层内单射
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ L U δ V j X Y H : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (e : Extensional M) in
private set_predicate Dj_bounded_range_d / dj_bounded_range_m (κ α f A) in M using e :=
  ⟪∀ x ∈ κ, ∃ y ∈ A, rd_entry0_sat_l(x,y,f) ∧ y ⊆ α⟫

/-- 临界点在单射像图中的新值若是 α 的子集，就已属于原层并被逐点固定。
其原像纤维最多有一个元素，不能在迭代后包含临界点。 -/
theoremₛ Dj_iterable_d.no_power_l {α f P}
    (it : Dj_iterable_d k κ X U) (ux : M.MemberSubset U X) (ak : M.mem α κ) (fx : M.mem f X)
    (pow : ∀ y, M.mem y P → M.MemberSubset y α) (inj : M.IsSetInjectionFromTo I f κ P) : False := by
  have ok := (it.stage_l Z).ordinal
  obtain_dep ⟨δ, Y, V, _, _, kd, _, p, _⟩ := dj_compare_l Z ok it it
  obtain_dep ⟨j, leg⟩ := p.leg_l Z
  obtain ⟨s, _, _, fix⟩ := leg.base_l Z ux
  have fn := (s.inject_l Z).1
  obtain_dep ⟨A, ax, ran⟩ := (s.closed_l Z).exists_l k .range fx fx fx
  obtain_dep ⟨B, by', ab⟩ := fn.2.2 A ax
  obtain_dep ⟨g, _, fg⟩ := fn.2.2 f fx
  let ρ (d h r : M.Domain) : Env M 4 := ⟨fun i => [d,α,h,r].get i, fun _ => α⟩
  let φ : Formula 1 4 := dj_bounded_range_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have read d h r : Formula.satisfies (ρ d h r) φ ↔ Dj_bounded_range_d d α h r := dj_bounded_range_sat_l Z.1 ..
  have src : Dj_bounded_range_d κ α f A := by
    intro x xk
    obtain_dep ⟨y, yp, xy⟩ := inj.1.2.2 x xk
    exact ⟨y, (ran y).mpr ⟨x, xy⟩, xy, pow y yp⟩
  have eq := s.delta_l Z (p := φ) (.forallMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.atom ..))))
    (dj_bounded_range_m_freeClosed _ _ _ _ rfl rfl rfl rfl) (ρ κ f A) (ρ δ g B)
    (Fin.cases s.move (Fin.cases (fix α ak) (Fin.cases fg (Fin.cases ab (fun i => i.elim0)))))
  obtain_dep ⟨y, yb, ky, ya⟩ := (read δ g B).mp (eq.mp ((read κ f A).mpr src)) κ kd
  have yx := (p.subsets_l Z (fun i hi => ok.transitive α ak i (ya i hi))).mpr (s.trans B by' y yb)
  obtain_dep ⟨z, _, yz⟩ := fn.2.2 y yx
  obtain_dep ⟨_, _, _, _, l, r, a⟩ := s.graph
  obtain_dep ⟨_, _, lx⟩ := s.level
  have same := a.low_subset_l Z l r (ja_value_trans_l K lx) s.trans
    (fun i ia => fix i (ok.transitive α ak i ia)) (fix α ak) yz (.inl ya)
  subst z
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let η (h : M.Domain) : Env M 2 := ⟨Fin.cases y (fun _ => h), fun _ => y⟩
  have sat h i : ψ.denote (η h) i ↔ Rd_entry_d i y h := readₛ rd_entry0_sat_l Z.1 ..
  obtain_dep ⟨R, S, rs, left, right⟩ := (s.frame_l Z).separate_l Z s.move ψ (η f) (η g) (Fin.cases yz (fun _ => fg))
  have ks := (right κ).mpr ⟨kd, (sat g κ).mpr ky⟩
  obtain_dep ⟨i, ir⟩ := (s.frame_l Z).witness_l Z (show Dj_at_seed_d j κ (fun i => M.mem i R) from ⟨R, S, rs, ks, fun _ h => h⟩)
  obtain ⟨ik, iy⟩ := (left i).mp ir
  have single t (tr : M.mem t R) : t = i :=
    inj.2 t i y ((sat f t).mp ((left t).mp tr).2) ((sat f i).mp iy)
  have ii := fix i ik
  let χ := Formula.forallMem (.bound 0 : Term 2) (Formula.extensionalEq .newest (.bound 2))
  let ξ (r : M.Domain) : Env M 2 := ⟨Fin.cases r (fun _ => i), fun _ => i⟩
  have read' r : Formula.satisfies (ξ r) χ ↔ ∀ t, M.mem t r → t = i := by
    simp only [χ, Formula.satisfies_forallMem_iff, Formula.satisfies_extensionalEq_iff_eq Z.1]; rfl
  have eq' := s.delta_l Z (p := χ) (.forallMem _ (.atom ..)) (by simp [χ]) (ξ R) (ξ S) (Fin.cases rs (fun _ => ii))
  have ki := (read' S).mp (eq'.mp ((read' R).mpr single)) κ ks
  exact KP.mem_irrefl_d k κ (ki ▸ ik)

end YesMetaZFC.SetTheory.InnerModel

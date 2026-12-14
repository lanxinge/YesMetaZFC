import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderFibers

/-! # 代表函数的低子集与逐点测度检验
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {Λ ω κ X U δ Y V j A G T F : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_base_d.flag_l {ξ P Q} (s : Dj_base_d k κ X U δ Y V j) (xd : M.mem ξ δ)
    (pq : Rd_entry_d P Q j) : Dj_at_seed_d j ξ (fun i => M.mem i P ↔ M.mem ξ Q) := by
  by_cases hit : M.mem ξ Q
  · exact ⟨P, Q, pq, hit, fun i ip => iff_of_true ip hit⟩
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ .neg (.mem .newest (.bound 1))
    delta0 := deltaₛ .neg (.mem ..) }
  let ρ (a : M.Domain) : Env M 1 := ⟨fun _ => a, fun _ => a⟩
  have read a i : φ.denote (ρ a) i ↔ ¬ M.mem i a := by
    simp only [φ, schema_read, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff]
    rfl
  obtain_dep ⟨R, S, rs, sep, out⟩ := (s.frame_l Z).separate_l Z s.move φ (ρ P) (ρ Q) (fun _ => pq)
  exact ⟨R, S, rs, (out ξ).mpr ⟨xd, (read Q ξ).mpr hit⟩,
    fun i ir => iff_of_false ((read P i).mp ((sep i).mp ir).2) hit⟩

theoremₛ Dj_base_d.subset_l {x y} (s)
    (xy : Rd_entry_d x y j) : M.MemberSubset x κ ↔ M.MemberSubset y δ := by
  obtain_dep ⟨_, _, _, _, src, dst, m⟩ := s.graph
  obtain_dep ⟨_, _, lx⟩ := s.level
  exact m.subset_l I k src dst (ja_value_trans_l K lx) s.trans xy s.move

namespace Dj_extension_d
variable (s : Dj_extension_d k ω κ X U δ Y V j A G T F)
  {Q : M.Domain} (pool : Dj_pool_d Λ κ A G) (sq : M.IsCartesianProduct I Q κ κ)
  (full : ∀ R, M.MemberSubset R Q → M.mem R Λ → M.mem R X)
include s pool sq full

theoremₛ subset_test_l {H u : M.Domain} {x : Dj_term_m G δ} (choice : Dj_choice_d κ X G)
    (crit : Dj_critical_d κ δ A) (ch : M.mem H Λ) (ah : M.MemberSubset A H) (xu : x.value F u) :
    Dj_at_seed_d j x.pt fun i =>
      ∀ a, Rd_entry_d i a x.fn → (M.MemberSubset a δ ↔ M.MemberSubset u δ) := by
  obtain_dep ⟨g, gg, con⟩ := (pool.stock_l Z).constant_l Z ch ah (pool.1.trans_l Z _ ch _ (ah _ crit.hit)) crit.hit
  let y : Dj_term_m G δ := ⟨g, x.pt, gg, x.index⟩
  obtain_dep ⟨v, _, gv⟩ := s.value_l Z y
  have eq := s.constant_subset_l Z pool sq full crit (d := δ) s.move (fun _ h => h)
    (fun _ h => h) (fun i ik => iff_of_true ik (crit.above i ik)) ⟨g, gg, con, x.pt, x.index, gv⟩
  subst v
  let ρ : Env M 2 := ⟨Fin.cases u (fun _ => δ), fun _ => u⟩
  have test := s.subset_l Z choice (.bound 0 : Term 2) (.bound 1) rfl rfl x.pt x.index
    (Fin.cases x.fn (fun _ => g)) (Fin.cases x.member (fun _ => gg)) ρ (Fin.cases xu (fun _ => gv))
  refine test.mono_l ?_
  intro i hi a ia
  have ik := ((s.functions _ x.member).bound_l ia).1
  have sat := hi (Fin.cases a (fun _ => δ)) (Fin.cases ia (fun _ => con i ik))
  rw [Formula.satisfies_subset_iff, Formula.satisfies_subset_iff] at sat
  exact sat

end Dj_extension_d

end YesMetaZFC.SetTheory.InnerModel

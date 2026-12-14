import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderSubsetTest

/-! # 扩张坍塌与初始迭代在测度上的一致性
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X U δ Y V j A G T F : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Dj_extension_d
variable (s : Dj_extension_d k ω κ X U δ Y V j A G T F)
  {Q : M.Domain} (pool : Dj_pool_d k ω κ A G) (sq : M.IsCartesianProduct I Q κ κ)
  (full : ∀ R, M.MemberSubset R Q → Dj_core_d k ω R → M.mem R X)
include s pool sq full

/-- 对每个项，在共同坐标上读出原表示的谓词值。只在 δ 子集上需要
比较两个测度，此时目标成员关系由 κ 截面的列矩阵完全决定。 -/
theoremₛ measure_l {L D W p u : M.Domain} {x : Dj_term_m G δ}
    (choice : Dj_choice_d κ X G)
    (origin : ∀ a, M.mem a U → M.MemberSubset a κ) (target : ∀ a, M.mem a V → M.MemberSubset a δ)
    (pres : Dj_present_d k ω κ L U δ D W p A) (xu : x.value F u) :
    Dj_at_seed_d j x.pt fun i => ∀ a, Rd_entry_d i a x.fn → (M.mem a W ↔ M.mem u V) := by
  have crit := pres.critical_l Z s.limit.1
  obtain ⟨m, _, cd, _, fix, ran⟩ := pres.base_l Z
  obtain_dep ⟨_, _, _, _, left, right, h⟩ := m.graph
  have sub : M.MemberSubset A D := fun a ha => ((ran a).mp ha).elim fun _ e => h.inject.1.output_mem_of_pairMember e
  have test := s.subset_test_l Z pool sq full choice crit cd sub xu
  obtain_dep ⟨H, hg, id, coords⟩ := s.identity_l Z pool sq full crit
  obtain_dep ⟨R, S, rs, below, above, read⟩ := s.bounded_matrix_l Z (s.member _ _ hg x.member)
  obtain_dep ⟨M₀, M₁, mm, row, col⟩ := s.fiber_l Z rs
  have fx := s.functions _ x.member
  have base {i a} (ia : Rd_entry_d i a x.fn) {z} (za : Rd_entry_d z a p) (zk : M.MemberSubset z κ) :
      Rd_fiber_d R i z := by
    intro l
    by_cases lk : M.mem l κ
    · obtain_dep ⟨b, _, lb⟩ := (s.functions _ hg).2.1 l lk
      have ll : Rd_entry_d l l H := (id l b lb).symm ▸ lb
      exact (m.mem_iff_l Z (fix l lk) za).trans (((read l lk i (fx.bound_l ia).1).trans
        (dj_apply_iff_l (s.functions _ hg) fx ll ia M.mem)).symm)
    · exact iff_of_false (fun lz => lk (zk l lz)) (fun li => lk (below l i li))
  have final' (ud : M.MemberSubset u δ) : Rd_fiber_d S x.pt u := by
    intro ξ
    by_cases xd : M.mem ξ δ
    · apply s.matrix_l Z (x := ⟨H, ξ, hg, xd⟩) (coords ξ xd) xu rs
      intro l i b a lb ia
      have fg := s.functions _ hg
      exact (read l (fg.bound_l lb).1 i (fx.bound_l ia).1).trans (dj_apply_iff_l fg fx lb ia M.mem)
    · exact iff_of_false (fun xu' => xd (ud ξ xu')) (fun xi => xd (above ξ x.pt xi))
  have uniq {R i y z : M.Domain} (f : Rd_fiber_d R i y) (g : Rd_fiber_d R i z) : y = z :=
    Z.1.eq_of_same_members y z fun l => (f l).trans (g l).symm
  refine (s.inter_l Z test (s.flag_l Z x.index mm)).mono_l ?_
  intro i hi a ia
  obtain_dep ⟨z, za⟩ := (ran a).mp (fx.bound_l ia).2
  have pred := h.pred_l k left right za
  have small := (m.subset_l Z za).trans (hi.1 a ia)
  constructor
  · intro aw
    have zu := pred.mpr aw
    have zk := origin z zu
    have hit := hi.2.mp ((row i).mpr ⟨(fx.bound_l ia).1, z, zu, base ia za zk⟩)
    obtain_dep ⟨_, y, yv, fy⟩ := (col x.pt).mp hit
    exact uniq fy (final' (small.mp zk)) ▸ yv
  · intro uv
    have ud := target u uv
    have hit := hi.2.mpr ((col x.pt).mpr ⟨x.index, u, uv, final' ud⟩)
    obtain_dep ⟨_, y, yu, fy⟩ := (row i).mp hit
    exact pred.mp (uniq fy (base ia za (small.mpr ud)) ▸ yu)

end Dj_extension_d

end YesMetaZFC.SetTheory.InnerModel

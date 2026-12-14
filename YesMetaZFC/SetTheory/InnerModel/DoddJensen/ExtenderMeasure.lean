import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderSubsetTest

/-! # 扩张坍塌与初始迭代在测度上的一致性
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {Λ ω κ X U δ Y V j A G T F : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Dj_extension_d
variable (s : Dj_extension_d k ω κ X U δ Y V j A G T F)
  {Q : M.Domain} (pool : Dj_pool_d Λ κ A G) (sq : M.IsCartesianProduct I Q κ κ)
  (full : ∀ R, M.MemberSubset R Q → M.mem R Λ → M.mem R X)
include s pool sq full

omit pool sq full in
private theoremₛ section_l {H R S u} {x : Dj_term_m G δ}
    (hg : M.mem H G) (coords : ∀ ξ, M.mem ξ δ → Dj_realize_d F H ξ ξ)
    (xu : x.value F u) (rs : Rd_entry_d R S j)
    (above : ∀ i t, Rd_entry_d i t S → M.mem i δ)
    (read : ∀ i, M.mem i κ → ∀ t, M.mem t κ → (Rd_entry_d i t R ↔ Dj_apply_d H x.fn M.mem i t))
    (ud : M.MemberSubset u δ) : Rd_fiber_d S x.pt u := by
  have fx := s.functions _ x.member
  intro ξ
  by_cases xd : M.mem ξ δ
  · apply s.matrix_l Z (x := ⟨H, ξ, hg, xd⟩) (coords ξ xd) xu rs
    intro l i b a lb ia
    have fg := s.functions _ hg
    exact (read l (fg.bound_l lb).1 i (fx.bound_l ia).1).trans (dj_apply_iff_l fg fx lb ia M.mem)
  · exact iff_of_false (fun xu' => xd (ud ξ xu')) (fun xi => xd (above ξ x.pt xi))

/-- 扩张只增加高处的元素。每个 δ 子集都是底层矩阵在目标坐标的一个截面。 -/
theoremₛ subset_landing_l {u} (crit : Dj_critical_d κ δ A) (cl : Rd_closed_d Y)
    (ut : M.mem u T) (ud : M.MemberSubset u δ) : M.mem u Y := by
  obtain_dep ⟨x,xu⟩ := s.onto_l Z ut
  obtain_dep ⟨H,hg,_,coords⟩ := s.identity_l Z pool sq full crit
  obtain_dep ⟨R,S,rs,_,above,read⟩ := s.base.bounded_matrix_l Z (s.member _ _ hg x.member)
  have fn := (s.inject).1
  have sy := fn.output_mem_of_pairMember rs
  have xy := s.base.trans δ (fn.output_mem_of_pairMember s.move) x.pt x.index
  exact cl .fiber S x.pt S sy xy sy u (s.section_l Z hg coords xu rs above read ud)

/-- 对每个项，在共同坐标上读出原表示的谓词值。只在 δ 子集上需要
比较两个测度，此时目标成员关系由 κ 截面的列矩阵完全决定。 -/
theoremₛ measure_l {L D W p u : M.Domain} {x : Dj_term_m G δ}
    (choice : Dj_choice_d κ X G)
    (origin : ∀ a, M.mem a U → M.MemberSubset a κ) (target : ∀ a, M.mem a V → M.MemberSubset a δ)
    (pres : Dj_present_d k Λ κ L U δ D W p A) (xu : x.value F u) :
    Dj_at_seed_d j x.pt fun i => ∀ a, Rd_entry_d i a x.fn → (M.mem a W ↔ M.mem u V) := by
  have crit := pres.critical_l Z s.limit.1
  obtain ⟨m, _, cd, _, fix, ran⟩ := pres.base_l Z
  obtain_dep ⟨_, _, _, _, left, right, h⟩ := m.graph
  have sub : M.MemberSubset A D := fun a ha => ((ran a).mp ha).elim fun _ e => h.inject.1.output_mem_of_pairMember e
  have test := s.subset_test_l Z pool sq full choice crit cd sub xu
  obtain_dep ⟨H, hg, id, coords⟩ := s.identity_l Z pool sq full crit
  obtain_dep ⟨R, S, rs, below, above, read⟩ := s.base.bounded_matrix_l Z (s.member _ _ hg x.member)
  obtain_dep ⟨M₀, M₁, mm, row, col⟩ := s.base.fiber_l Z rs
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
  have final' := s.section_l Z (x := x) hg coords xu rs above read
  have uniq {R i y z : M.Domain} (f : Rd_fiber_d R i y) (g : Rd_fiber_d R i z) : y = z :=
    Z.1.eq_of_same_members y z fun l => (f l).trans (g l).symm
  refine (s.inter_l Z test (s.base.flag_l Z x.index mm)).mono_l ?_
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

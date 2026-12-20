import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderBase
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteOperations

/-! # 沿迭代箭头读回测度运算图

测度不必作为集合出现在迭代箭头的定义域内。先在源站分离一条实际纤维，
再由有界初等性识别其像。谓词初等性只用于这条纤维。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {d X U θ T V e W R F G A B x y z w : M.Domain}

variable (ext : Extensional M) (ret : Bool) in
private set_predicate Dj_slice_d / dj_slice_m (d W F x y D) in M using ext,ret :=
  ⟪D ⊆ d ∧ ∀ i ∈ d, i ∈ D ↔ if ret then Ra_section_d(W,F,x,i,y) else Ra_pos_d(W,F,x,i)⟫

private theoremₛ dj_slice_delta_l {n} (ret : Bool) (d W F x y D : Term n) :
    (dj_slice_m ret d W F x y D).IsDelta0 := by
  cases ret
  · exact .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (ra_pos_delta_l ..)))
  · exact .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (ra_section_delta_l ..)))

variable (ext : Extensional M) (ret : Bool) in
private set_predicate Dj_fiber_test_d / dj_fiber_test_m (W F x y i) in M using ext,ret :=
  ⟪if ret then Ra_section_d(W,F,x,i,y) else Ra_pos_d(W,F,x,i)⟫

private theoremₛ dj_fiber_test_delta_l {n} (ret : Bool) (W F x y i : Term n) :
    (dj_fiber_test_m ret W F x y i).IsDelta0 := by
  cases ret
  · exact ra_pos_delta_l ..
  · exact ra_section_delta_l ..

namespace Dj_base_d
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (m : Dj_base_d k d X U θ T V e) (wr : Rd_entry_d W R e) (fg : Rd_entry_d F G e)
include m wr fg

private theoremₛ probe_l (ret : Bool) (xz : Rd_entry_d x z e) (yw : Rd_entry_d y w e) :
    (∃ D, M.mem D U ∧ ∀ i, M.mem i D ↔ M.mem i d ∧ Dj_fiber_test_d ret W F x y i) ↔
    (∃ E, M.mem E V ∧ ∀ i, M.mem i E ↔ M.mem i θ ∧ Dj_fiber_test_d ret R G z w i) := by
  obtain_dep ⟨_,oa,lev⟩ := m.level
  obtain_dep ⟨_,_,_,_,src,dst,s⟩ := m.graph
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ[by cases ret <;> simp -implicitDefEqProofs [dj_fiber_test_m]]
      dj_fiber_test_m ret (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    delta0 := deltaₛ dj_fiber_test_delta_l .. }
  let ρ : Env M 4 := ⟨Fin.cases W (Fin.cases F (Fin.cases x (fun _ => y))),fun _ => x⟩
  have sat i : φ.denote ρ i ↔ Dj_fiber_test_d ret W F x y i := readₛ dj_fiber_test_sat_l Z.1 ret ..
  have get {a b} (ab : Rd_entry_d a b e) := s.inject.1.input_mem_of_pairMember ab
  obtain_dep ⟨D,dx,cut⟩ := ja_separation_l Z oa lev (get m.move) φ ρ
    (Fin.cases (get wr) (Fin.cases (get fg) (Fin.cases (get xz) (fun _ => get yw))))
  have test i := (cut i).trans (and_congr Iff.rfl (sat i))
  have left : Dj_slice_d ret d W F x y D := ra_cut_bounded_l.mpr test
  obtain_dep ⟨E,_,de⟩ := s.inject.1.2.2 D dx
  have right : Dj_slice_d ret θ R G z w E := by
    transferₛ from left via (m.delta_l Z) using [m.move,wr,fg,xz,yw,de,dj_slice_delta_l]
  have test' : ∀ i, M.mem i E ↔ M.mem i θ ∧ Dj_fiber_test_d ret R G z w i := ra_cut_bounded_l.mp right
  have pred := s.pred_l k src dst de
  constructor
  · rintro ⟨A,au,h⟩
    exact ⟨E,pred.mp (Z.1.eq_of_same_members A D (fun i => (h i).trans (test i).symm) ▸ au),test'⟩
  · rintro ⟨B,bv,h⟩
    exact ⟨D,pred.mpr (Z.1.eq_of_same_members B E (fun i => (h i).trans (test' i).symm) ▸ bv),test⟩

omit fg in
/-- 对小站中的所有实参和候选值反射一张全函数答复图。 -/
private theoremₛ answer_l (ab : Rd_entry_d A B e) (fn : Fn0_d R R B)
    {p q : M.Domain → M.Domain → Prop}
    (agree : ∀ ⦃x z y w⦄, Rd_entry_d x z e → Rd_entry_d y w e → (p x y ↔ q z w))
    (read : ∀ z w, Rd_entry_d z w B → Ra_answer_d R w (q z)) :
    Fn0_d W W A ∧ ∀ x y, Rd_entry_d x y A → Ra_answer_d W y (p x) := by
  have f : Fn0_d W W A := by
    transferₛ from fn via (m.delta_l Z) using [wr,ab,fn0_delta_l] reading fn0_sat_l
  refine ⟨f,?_⟩
  intro x y xy t
  have get {a} (aw : M.mem a W) := (m.inject_l Z).1.2.2 a (by
    obtain_dep ⟨_,_,lev⟩ := m.level
    exact ja_value_trans_l K lev W ((m.inject_l Z).1.input_mem_of_pairMember wr) a aw)
  obtain_dep ⟨z,_,xz⟩ := get (f.bound_l xy).1
  obtain_dep ⟨w,_,yw⟩ := get (f.bound_l xy).2
  have zw : Rd_entry_d z w B := by
    transferₛ from xy via (m.delta_l Z) using [xz,yw,ab,rd_entry0_delta_l] reading rd_entry0_sat_l
  have tx : M.mem t y ∨ M.mem t W → M.mem t X := by
    obtain_dep ⟨_,_,lev⟩ := m.level
    have tr := ja_value_trans_l K lev
    exact fun h => h.elim (tr y ((m.inject_l Z).1.input_mem_of_pairMember yw) t)
      (tr W ((m.inject_l Z).1.input_mem_of_pairMember wr) t)
  by_cases hit : M.mem t y ∨ M.mem t W
  · obtain_dep ⟨u,_,tu⟩ := (m.inject_l Z).1.2.2 t (tx hit)
    obtain_dep ⟨_,_,_,_,src,dst,s⟩ := m.graph
    exact (s.mem_l k src dst tu yw).trans ((read z w zw u).trans
      (and_congr (s.mem_l k src dst tu wr).symm (agree xz tu).symm))
  · exact iff_of_false (fun a => hit (.inl a)) (fun a => hit (.inr a.1))

theoremₛ quant_graph_l (ab : Rd_entry_d A B e) (q : Ra_qgraph_d θ V R G B) :
    Ra_qgraph_d d U W F A := by
  apply m.answer_l Z wr ab q.1 (p := fun x y => y = x ∧ Ra_quant_d d U W F x)
    (q := fun x y => y = x ∧ Ra_quant_d θ V R G x) _ q.2
  intro x z y w xz yw
  exact and_congr ⟨fun eq => (m.inject_l Z).1.1.2 _ _ _ (eq ▸ yw) xz,
    fun eq => (m.inject_l Z).2 _ _ _ (eq ▸ yw) xz⟩ (m.probe_l Z wr fg false xz xz)

theoremₛ return_graph_l (ab : Rd_entry_d A B e) (q : Ra_rgraph_d θ V R G B) :
    Ra_rgraph_d d U W F A := by
  apply m.answer_l Z wr ab q.1 (p := Ra_return_d d U W F) (q := Ra_return_d θ V R G) _ q.2
  intro x z y w xz yw
  obtain_dep ⟨_,_,_,_,src,dst,s⟩ := m.graph
  exact and_congr (s.mem_l k src dst yw m.move) (m.probe_l Z wr fg true xz yw)

end Dj_base_d
end YesMetaZFC.SetTheory.InnerModel

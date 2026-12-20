import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseGap
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredTable

/-! # 活动缺口的首个测试等级

在已经固定的最早宏后继内，同时比较低序数子集和低二元关系。
最小化时允许底层中的任意低子域，故比较表不需要另选配对编号。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω η B d X U a W Y P n m F v D x : M.Domain}

section
variable (e : Extensional M)

set_predicate Dj_active_detect_d / dj_active_detect_m (η B W P n) in M using e :=
  ⟪∃ v ∈ η, ∃ D ∈ W, Ra_bounded_d(v,D) ∧ ∃ F x, rd_entry0_sat_l(n,F,P) ∧
    x ∉ B ∧ Ra_test_d(W,F,D,x)⟫

set_predicate Dj_active_degree_d / dj_active_degree_m (ω η B W P n) in M using e :=
  ⟪n ∈ ω ∧ Dj_active_detect_d(η,B,W,P,n) ∧ ∀ m ∈ n, ¬ Dj_active_detect_d(η,B,W,P,m)⟫

end

theoremₛ Dj_active_degree_d.low_l (deg : Dj_active_degree_d ω η B W P n) (mn : M.mem m n)
    (ve : M.mem v η) (dw : M.mem D W) (bd : Ra_bounded_d v D)
    (mf : Rd_entry_d m F P) (test : Ra_test_d W F D x) : M.mem x B :=
  Classical.byContradiction fun out => deg.2.2 m mn ⟨v,ve,D,dw,bd,F,x,mf,out,test⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (t : Ra_measured_m k ω d U W Y P)
include t

/-- 有限等级测试在任一给定底层定义域上的截面属于实际后继。 -/
theoremₛ Ra_measured_m.subset_l (nf : Rd_entry_d n F P) (dw : M.mem D W)
    (test : Ra_test_d W F D x) : M.mem x Y := by
  obtain_dep ⟨p,pw,read⟩ := test
  have sub := (ja_step_spec_l K t.step).2.1
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ ra_pos_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ ra_pos_delta_l .. }
  let ρ : Env M 3 := ⟨Fin.cases W (Fin.cases F (fun _ => p)),fun _ => W⟩
  have sat i : φ.denote ρ i ↔ Ra_pos_d W F p i := readₛ ra_pos_sat_l Z.1 ..
  obtain_dep ⟨A,ay,cut⟩ := ja_separation_l Z t.next t.outer (sub D dw) φ ρ
    (Fin.cases (t.inside_l Z) (Fin.cases (t.mem_l Z nf) (fun _ => sub p pw)))
  exact Z.1.eq_of_same_members A x (fun i =>
    (cut i).trans ((and_congr Iff.rfl (sat i)).trans (read i).symm)) ▸ ay

theoremₛ Dj_active_degree_d.witness_l (old : Dj_readable_d η W B)
    (deg : Dj_active_degree_d ω η B W P n) :
    ∃ v D F p x, M.mem v η ∧ M.mem D W ∧ Ra_bounded_d v D ∧ Rd_entry_d n F P ∧ M.mem p W ∧
      M.mem x Y ∧ ¬ M.mem x W ∧ ¬ M.mem x B ∧
      ∀ i, M.mem i x ↔ M.mem i D ∧ Ra_pos_d W F p i := by
  obtain_dep ⟨v,ve,D,dw,bd,F,x,nf,out,test⟩ := deg.2.1
  have small : Ra_bounded_d v x := bd.imp (fun sub i ix => sub i (test.sub_l i ix))
    (fun rel i ix => rel i (test.sub_l i ix))
  have xy := t.subset_l Z nf dw test
  obtain_dep ⟨p,pw,read⟩ := test
  exact ⟨v,D,F,p,x,ve,dw,bd,nf,pw,xy,fun xw => out (old v ve x xw small),out,read⟩

theoremₛ Dj_active_gap_d.degree_l (gap : Dj_active_gap_d η B d X U a W Y)
    (low : M.MemberSubset η d) (bd : ∀ A, M.mem A U → M.MemberSubset A d) :
    ∃ n, Dj_active_degree_d ω η B W P n := by
  obtain_dep ⟨v,ve,x,xy,small,out⟩ := gap.new
  obtain_dep ⟨n,F,nf,p,pw,read⟩ := t.eliminate_l Z bd xy
  have vw := gap.tall v (low v ve)
  have base := t.base_l Z
  obtain_dep ⟨Q,qw,sq⟩ := ja_prod_l k base.closed vw vw
  have hit (D : M.Domain) (dw : M.mem D W) (b : Ra_bounded_d v D) (sub : M.MemberSubset x D) :
      Dj_active_detect_d η B W P n := by
    refine ⟨v,ve,D,dw,b,F,x,nf,out,p,pw,?_⟩
    intro i
    exact ⟨fun ix => ⟨sub i ix,(read i (base.trans D dw i (sub i ix))).mpr ix⟩,
      fun h => (read i (base.trans D dw i h.1)).mp h.2⟩
  have yes := ((ra_bounded_iff_l sq).mp small).elim (hit v vw (.inl fun _ h => h))
    (hit Q qw (.inr fun z zq => (sq z).mp zq))
  obtainₛ A,cut := ⟪m ∈ ω | Dj_active_detect_d(η,B,W,P,m)⟫
  obtain_dep ⟨m,ma,least⟩ := KP.mem_minimal_exists_d k ⟨n,(cut n).mpr ⟨(t.ops.bound_l nf).1,yes⟩⟩
  obtain ⟨mw,detect⟩ := (cut m).mp ma
  exact ⟨m,mw,detect,fun i im h => least i
    ((cut i).mpr ⟨(t.omega.isOrdinal k).transitive m mw i im,h⟩) im⟩

omit t in
/-- 任何实际阶段上的最早缺口都有上述分级，包括仅含 d 以下序数的前驱。 -/
theoremₛ Dj_active_gap_d.measured_l (hw : M.IsOmega ω) (we : M.mem ω η) (low : M.MemberSubset η d)
    (st : Dj_stage_d d X U) (gap : Dj_active_gap_d η B d X U a W Y) :
    ∃ P n, Nonempty (Ra_measured_m k ω d U W Y P) ∧ Dj_active_degree_d ω η B W P n := by
  have meet A B (au : M.mem A U) (bu : M.mem B U) : ∃ i, M.mem i A ∧ M.mem i B := by
    obtain_dep ⟨C,cu,ca,cb⟩ := st.ultra.base.meet A B au bu
    obtain_dep ⟨i,ic⟩ := st.ultra.proper C cu
    exact ⟨i,ca i ic,cb i ic⟩
  obtain_dep ⟨P,⟨t⟩⟩ := ra_measured_l Z hw (gap.tall ω (low ω we)) st.ordinal gap.tall meet
    gap.ordinal gap.level gap.step
  obtain_dep ⟨n,deg⟩ := gap.degree_l Z t low st.ultra.base.bounds
  exact ⟨P,n,⟨t⟩,deg⟩

end YesMetaZFC.SetTheory.InnerModel

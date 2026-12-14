import YesMetaZFC.SetTheory.Ideal.ClubFilterIntersection
import YesMetaZFC.SetTheory.Filter.SourceUltrafilter

/-! # 在平稳集上限制闭无界滤子

用 A 与平稳集补集的并把限制滤子的短交还原到普通的闭无界滤子。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} {ω κ S U : M.Domain}

set_predicate Oc_slice_d / oc_slice_m (κ S U) in M :=
  ⟪∀ A, A ∈ U ↔ A ⊆ κ ∧ ∃ C, Oc_club_d(κ,C) ∧ ∀ i ∈ S, i ∈ C → i ∈ A⟫

theoremₛ oc_slice_exists_l (Z : M.Models ZF) (κ S : M.Domain) :
    ∃ U, Oc_slice_d κ S U := by
  obtainₛ U, read := ⟪A ∈ 𝒫(κ) | ∃ C, Oc_club_d(κ,C) ∧ ∀ i ∈ S, i ∈ C → i ∈ A⟫
  exact ⟨U,read⟩

namespace Oc_slice_d
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
  (stat : Oc_stationary_d κ S) (u : Oc_slice_d κ S U)
include hw wk reg stat u

/-- 为每个序列项添上 κ ∖ S，取一个共同的 club，再与 S 相交。 -/
theoremₛ meet_l {δ f} (dk : M.mem δ κ) (fn : Fn0_d δ U f) :
    ∃ x, M.mem x S ∧ ∀ i A, Rd_entry_d i A f → M.mem x A := by
  obtain_dep ⟨F,club⟩ := oc_club_filter_exists_l Z κ
  obtainₛ g, fg, graph := ⟪A ∈ U ↦ B ∈ F | ∀ x, x ∈ B ↔ x ∈ κ ∧ (x ∈ S → x ∈ A)⟫ using I
  case total =>
    intro A _
    obtainₛ B, eq := ⟪x ∈ κ | x ∈ S → x ∈ A⟫
    exact ⟨B,eq⟩
  case unique => exact fun _ _ _ _ a b => Z.1.eq_of_same_members _ _ (fun x => (a x).trans (b x).symm)
  case bound =>
    intro A B au spec
    obtain_dep ⟨_,D,cd,sub⟩ := (u A).mp au
    exact (club B).mpr ⟨fun x xb => ((spec x).mp xb).1,D,cd,
      fun x xd => (spec x).mpr ⟨cd.1.1 x xd,fun xs => sub x xs xd⟩⟩
  obtainₛ h, fh, comp := ⟪g ∘ f⟫ via (fn0_function_l k fn),fg
  obtain_dep ⟨D,cd,sub⟩ := oc_filter_small_inter_l C hw wk reg dk club (fn0_of_function_l k fh)
  obtain_dep ⟨x,xs,xd⟩ := stat.2 D cd
  refine ⟨x,xs,fun i A ia => ?_⟩
  obtain_dep ⟨B,_,ab⟩ := fg.2.2 A (fn.bound_l ia).2
  have xb := sub i B ((comp i B).mpr ⟨(fn.bound_l ia).1,A,ia,ab⟩) x xd
  exact ((((graph A B).mp ab).2 x).mp xb).2 xs

theoremₛ press_l {A f} (au : M.mem A U)
    (down : ∀ i, M.mem i A → ∃ y, M.mem y i ∧ Rd_entry_d i y f) :
    ∃ y T, M.mem y κ ∧ Oc_stationary_d κ T ∧ M.MemberSubset T S ∧
      ∀ i, M.mem i T → Rd_entry_d i y f := by
  obtain_dep ⟨ak,D,cd,large⟩ := (u A).mp au
  obtainₛ B, read := ⟪i ∈ S | i ∈ A⟫
  have sb : Oc_stationary_d κ B := by
    refine ⟨fun i ib => stat.1 i ((read i).mp ib).1,fun E ce => ?_⟩
    obtain_dep ⟨H,ch,both⟩ := oc_inter_club_l I Z hw wk reg cd ce
    obtain_dep ⟨i,is',ih⟩ := stat.2 H ch
    exact ⟨i,(read i).mpr ⟨is',large i is' ((both i).mp ih).1⟩,((both i).mp ih).2⟩
  let φ : BinarySchema 1 := ⟨closedₛ .conj (.mem .newest (.bound 1))
    (rd_entry0_m (.bound 1) .newest (.bound 2))⟩
  let ρ : Env M 1 := ⟨fun _ => f,fun _ => f⟩
  have test i y : φ.denote ρ i y ↔ M.mem y i ∧ Rd_entry_d i y f := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨g,fg,hit⟩ := ZFC.uniformize_formula_l I C φ ρ (X := B) (Y := κ) (by
    intro i ib
    obtain_dep ⟨y,yi,iy⟩ := down i ((read i).mp ib).2
    exact ⟨y,reg.isCardinal.1.transitive i (sb.1 i ib) y yi,(test i y).mpr ⟨yi,iy⟩⟩)
  obtain_dep ⟨J,ns⟩ := ns_ideal_exists_l Z κ
  obtain_dep ⟨y,T,yk,pos,row⟩ := ns_normal_l I C hw wk reg ns B g ((ns_pos_iff_stationary_l ns B).mpr sb)
    (fn0_of_function_l k fg) (fun i y _ iy => ((test i y).mp (hit i y iy)).1)
  exact ⟨y,T,yk,(ns_pos_iff_stationary_l ns T).mp pos,fun i it => ((read i).mp ((row i).mp it).1).1,
    fun i it => ((test i y).mp (hit i y ((row i).mp it).2)).2⟩

end Oc_slice_d

/-- 两侧都与 S 上的每一条闭无界集相交。 -/
set_predicate Oc_splits_d / oc_splits_m (κ S A) in M :=
  ⟪A ⊆ κ ∧ ∀ D, Oc_club_d(κ,D) →
    (∃ i ∈ S, i ∈ D ∧ i ∈ A) ∧ (∃ i ∈ S, i ∈ D ∧ i ∉ A)⟫

theoremₛ Oc_slice_d.decide_l {A} (u : Oc_slice_d κ S U)
    (ak : M.MemberSubset A κ) (no : ¬ Oc_splits_d κ S A) :
    M.mem A U ∨ ∃ D, Oc_club_d κ D ∧ ∀ i, M.mem i S → M.mem i D → ¬ M.mem i A := by
  apply Classical.or_iff_not_imp_left.mpr
  intro na
  apply Classical.byContradiction
  intro none
  refine no ⟨ak,fun D cd => ⟨?_,?_⟩⟩
  · exact Classical.byContradiction fun miss =>
      none ⟨D,cd,fun i is' id ia => miss ⟨i,is',id,ia⟩⟩
  · exact Classical.byContradiction fun miss =>
      na ((u A).mpr ⟨ak,D,cd,fun i is' id => Classical.byContradiction fun ia => miss ⟨i,is',id,ia⟩⟩)

namespace Oc_slice_d
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
  (stat : Oc_stationary_d κ S) (u : Oc_slice_d κ S U)
include hw wk reg stat u

theoremₛ source_l {B} (no : ∀ A, M.mem A B → ¬ Oc_splits_d κ S A) :
    Sf_ultra_d B κ U := by
  refine ⟨⟨fun A au => ((u A).mp au).1,
    (u κ).mpr ⟨fun _ h => h,κ,oc_self_club_l reg.isLimitOrdinal,fun _ _ h => h⟩,?_⟩,?_,?_,?_⟩
  · intro A B au bu
    obtain_dep ⟨ak,D,cd,da⟩ := (u A).mp au
    obtain_dep ⟨_,E,ce,eb⟩ := (u B).mp bu
    obtain_dep ⟨H,ch,both⟩ := oc_inter_club_l I Z hw wk reg cd ce
    obtainₛ X, read := ⟪i ∈ A | i ∈ B⟫
    exact ⟨X,(u X).mpr ⟨fun i ix => ak i ((read i).mp ix).1,H,ch,
      fun i hi ih => (read i).mpr ⟨da i hi ((both i).mp ih).1,eb i hi ((both i).mp ih).2⟩⟩,
      fun i hi => ((read i).mp hi).1,fun i hi => ((read i).mp hi).2⟩
  · intro A au
    obtain_dep ⟨_,D,cd,da⟩ := (u A).mp au
    obtain_dep ⟨i,hi,id⟩ := stat.2 D cd
    exact ⟨i,da i hi id⟩
  · intro A B au _ bk ab
    obtain_dep ⟨_,D,cd,da⟩ := (u A).mp au
    exact (u B).mpr ⟨bk,D,cd,fun i hi id => ab i (da i hi id)⟩
  · intro A B h ak _ diff
    refine (u.decide_l ak (no A h)).imp_right ?_
    rintro ⟨D,cd,nd⟩
    exact (u B).mpr ⟨fun i ib => ((diff i).mp ib).1,D,cd,
      fun i hi id => (diff i).mpr ⟨stat.1 i hi,nd i hi id⟩⟩

end Oc_slice_d

end YesMetaZFC.SetTheory.Ideal

import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemTable
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalSubstitution
import YesMetaZFC.Model.SetTheory.Internal.SigmaOneRootsBounded
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Finite
import YesMetaZFC.SetTheory.Card.FiniteImage

/-! # 规范 Skolem 单次调用的有界判定

在一个非空的传递 rudimentary 闭包内即可核验有限程序、语法根标记和实参列。
原生程序可以是模型内部的任意有限长度。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A C L E x : M.Domain}

variable (k : M.Models KP) in
private set_predicate Ra_hprogram_d / ra_hprogram_m (ω C a) in M using k, k.1 :=
  ⟪∃ m ∈ ω, ∃ F ∈ C, ∃ r ∈ m, ∃ b ∈ ω, ∃ T ∈ C, ∃ U ∈ C, kpair0_sat_l(a,F,r) ∧
    Fb_program_d(ω,b,m,C,F) ∧ Ss1_roots0_d(C,F,m,T,U) ∧ r ∈ U⟫

private theorem ra_hprogram_delta_l {n} (ω C a : Term n) : (ra_hprogram_m ω C a).IsDelta0 := by
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (kpair0_delta_l ..) (.conj (fb_program_delta_l ..) (.conj (ss1_roots0_delta_l ..) (.mem ..)))

variable (k : M.Models KP) in
set_predicate Ra_hquery_d / ra_hquery_m (ω A C L E x) in M using k, k.1 :=
  ⟪x ∈ C ∧ ∃ u ∈ E, ∃ a ∈ C, ∃ i ∈ ω, ∃ n ∈ ω, ∃ s ∈ C,
    Ra_hprogram_d(ω,C,a) ∧ Fn0_d(n,E,s) ∧ Ra_sw_val0_d(A,C,L,u,a,i,s,x)⟫

theorem ra_hquery_delta_l {n} (ω A C L E x : Term n) : (ra_hquery_m ω A C L E x).IsDelta0 := by
  refine .conj (.mem ..) ?_
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (ra_hprogram_delta_l ..) (.conj (fn0_delta_l ..) (ra_sw_val0_delta_l ..))

variable (Z : M.Models ZF) (hw : M.IsOmega ω)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tr : M.TransitiveSet C) (cl : Rd_closed_d C) (nt : M.MemberSubset ω C)
include hw tr cl nt

private theorem ra_hprogram_l {a : M.Domain} :
    (M.mem a C ∧ Ra_hprogram_d k ω C a) ↔ ∃ m F r, Ss1_formula_d I ω a m F r := by
  constructor
  · rintro ⟨_, m, _, F, fc, r, rm, _, _, T, _, U, _, pair, prog, lab, ru⟩
    exact ⟨m, F, r, ⟨pair, (prog.read_l Z hw).1, rm⟩, T, U, (ss1_roots0_read_l tr fc).mp lab, ru⟩
  · rintro ⟨m, F, r, form, T, U, lab, ru⟩
    have mw := form.2.1.1
    have ac := rd_sformula_mem_l Z hw cl nt form
    have fc := (form.1.mem_l M tr ac).1
    obtain_dep ⟨b, bw, bound⟩ := sbound_exists_l I Z hw form.2.1
    have fn : M.IsSetFunctionFromTo I F m C := ⟨form.2.1.2.1.2.1, form.2.1.2.1.2.2,
      fun i hi => ((form.2.1.2.1.2.2 i).mp hi).imp fun v iv =>
        ⟨(rd_entry_transitive_l tr fc iv).2, iv⟩⟩
    have finite {D} (dm : M.MemberSubset D m) : M.mem D C := by
      have fm : Finite_d I ω m := ⟨m, mw, ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
      exact rd_finite_mem_l Z hw cl ac (ZF.finite_subset_l I Z fm dm)
        (fun x hx => nt x (hw.transitive k m mw x (dm x hx)))
    exact ⟨ac, m, mw, F, fc, r, form.2.2, b, bw, T, finite lab.1.1, U, finite lab.2.1,
      form.1, fb_program_of_l k form.2.1 bw bound (fn0_of_function_l k fn), (ss1_roots0_read_l tr fc).mpr lab, ru⟩

theorem ra_hquery_l (ec : M.MemberSubset E C) :
    Ra_hquery_d k ω A C L E x ↔ Ra_sw_value_d k ω A C L E x := by
  constructor
  · rintro ⟨xc, u, ue, a, ac, i, iw, n, nw, s, _, pg, fn, val⟩
    obtain_dep ⟨m, F, r, sf⟩ := (ra_hprogram_l Z hw tr cl nt).mp ⟨ac, pg⟩
    exact ⟨u, ue, a, m, F, r, sf, i, iw, n, nw, s, fn0_function_l k fn, xc, (ra_sw_val0_iff_l k).mp val⟩
  · rintro ⟨u, ue, a, m, F, r, sf, i, iw, n, nw, s, fn, xc, val⟩
    obtain ⟨ac, pg⟩ := (ra_hprogram_l Z hw tr cl nt (a := a)).mpr ⟨m, F, r, sf⟩
    have sc := rd_finite_seq_mem_l Z hw cl ac nw (fn.mono_target_l I ec)
    exact ⟨xc, u, ue, a, ac, i, iw, n, nw, s, sc, pg, fn0_of_function_l k fn, (ra_sw_val0_iff_l k).mpr val⟩

end YesMetaZFC.SetTheory.InnerModel

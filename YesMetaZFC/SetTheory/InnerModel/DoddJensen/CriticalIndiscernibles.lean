import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CriticalSwap
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CriticalInternal
import YesMetaZFC.Model.SetTheory.EM.ElementaryShifts

/-! # 不可达秩层的闭无界不可分辨元

在统一的终端阶段选取同一闭无界集。任意两点的自复制图都固定较低的秩层，
并限制为全部内部公式的初等映射。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω U V b Y : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l


open Ideal
namespace Dj_break_d
variable {Q a X : M.Domain} {d : D.Domain} (wk : M.mem ω d.val) (card : D.IsCardinal J d)
  (sq : M.IsCartesianProduct I Q d.val d.val) (bound : ∀ z, M.mem z U → M.MemberSubset z d.val)
  (cut : Dj_cutoff_d k ω d.val U V b Y) (br : Dj_break_d k ω d.val Q U a X V)
  (cc : Dj_cc_d ω d.val V)
include hw wk card sq bound cut br cc

variable {μ c S : M.Domain} {v R r A : D.Domain} (wm : M.mem ω μ) (size : M.CardinalLessOrEqual I Y μ)
  (reg : M.IsRegularCardinal I v.val) (vr : V_d J v R)
  (mr : μ = r.val ∨ M.mem μ r.val) (rv : M.mem r.val v.val) (lr : M.IsLimitOrdinal r.val)
  (ar : V_d J r A) (model : Smem_d I c R.val S)
include wm size reg vr mr rv lr ar model

theoremₛ shifts_l :
    ∃ H, Oc_club_d v.val H ∧ (∀ i, M.mem i H → M.mem r.val i) ∧
      Mc_shift_d I ω c R.val A.val A.val H := by
  have im := dj_core_inner_l Z ω
  have ov := reg.isCardinal.1
  have mv := mr.elim (fun e => e.symm ▸ rv) (ov.transitive r.val rv μ)
  have wr := mr.elim (fun e => e ▸ wm) (fun mr => lr.1.transitive μ mr ω wm)
  have wv := ov.transitive μ mv ω wm
  obtain_dep ⟨T, P, E, atv, ce, swap⟩ := br.swap_l C hw wk card sq bound cut cc wm size mv reg vr
  obtain_dep ⟨E', ce', tail⟩ := oc_tail_club_l k reg.isLimitOrdinal rv
  obtain_dep ⟨H, club, both⟩ := oc_inter_club_l I Z hw wv reg ce ce'
  have high x xh := ((tail x).mp ((both x).mp xh).2).2
  obtain_dep ⟨L, O, N, F, G, prod, ops, codes, oa, na, cf, cg, fr, gr, chart⟩ :=
    dj_core_truth_l Z hw lr wr rv reg.isLimitOrdinal ar vr model
  obtain_dep ⟨R', rank⟩ := ZF.v_exists_l I Z ov
  have sub : M.MemberSubset R.val R' := fun x xr =>
    (rk_image_mem_l W Z Subtype.val im.inj im.full vr rank ⟨x, R.property.transitive_l Z xr⟩).mp xr
  have ft := br.read_l C hw wk card sq bound cut cc atv rank cf (fun x xf => sub x (fr x xf))
  have gt := br.read_l C hw wk card sq bound cut cc atv rank cg (fun x xg => sub x (gr x xg))
  have tr : M.TransitiveSet A.val := fun x xa y yx =>
    v_transitive_l J ar ⟨x, A.property.transitive_l Z xa⟩ xa
      ⟨y, (A.property.transitive_l Z xa).transitive_l Z yx⟩ yx
  have wa : M.mem ω A.val := ZF.v_ordinal_mem_l J W ar
    (show D.mem ⟨ω, dj_core_ordinal_l Z ω (hw.isOrdinal k)⟩ r from wr)
  have ar' : D.mem A R := ZF.v_mem_l J W ar vr rv
  have small x (xh : M.mem x H) : M.mem x R.val := ZF.v_ordinal_mem_l J W vr
    (show D.mem ⟨x, v.property.transitive_l Z (club.1.1 x xh)⟩ v from club.1.1 x xh)
  refine ⟨H, club, high, ?_⟩
  intro x y xh yh xy
  have xv := club.1.1 x xh
  have yv := club.1.1 y yh
  have rx := high x xh
  have mx := mr.elim (fun eq => eq.symm ▸ rx) ((ov.mem xv).transitive r.val rx _)
  let i : D.Domain := ⟨x, v.property.transitive_l Z xv⟩
  let j : D.Domain := ⟨y, v.property.transitive_l Z yv⟩
  obtain_dep ⟨B, bi⟩ := ZF.v_exists_l J W ((v_ordinal_l J vr).mem (show D.mem i v from xv))
  obtain_dep ⟨g, base, rr, move, fix, above⟩ := swap i j B mx xy yv
    (.inl ((both x).mp xh).1) (.inl ((both y).mp yh).1) bi
  have ab := ZF.v_mem_l J W ar bi rx
  have below z (za : M.mem z A.val) := fix ⟨z, A.property.transitive_l Z za⟩ (v_transitive_l J bi A ab _ za)
  obtain_dep ⟨f, res, elem⟩ := base.internal_l Z rr hw tr wa below model prod ops codes oa na ft gt chart
  refine ⟨f, elem, (res.2 x y).mpr ⟨small x xh, move⟩, (res.2 A.val A.val).mpr ⟨ar', fix A ab⟩,
    fun z za => (res.2 z z).mpr ⟨v_transitive_l J vr A ar' ⟨z, A.property.transitive_l Z za⟩ za, below z za⟩, ?_⟩
  intro z zh loc
  apply (res.2 z z).mpr
  refine ⟨small z zh, ?_⟩
  rcases loc with zx | yz
  · exact fix ⟨z, i.property.transitive_l Z zx⟩
      (ZF.v_ordinal_mem_l J W bi (show D.mem ⟨z, i.property.transitive_l Z zx⟩ i from zx))
  · exact above z yz (club.1.1 z zh) (.inl ((both z).mp zh).1)

theoremₛ club_l :
    ∃ H, Oc_club_d v.val H ∧ (∀ i, M.mem i H → M.mem r.val i) ∧
      Mc_indiscernible_d I ω c R.val A.val A.val H := by
  obtain_dep ⟨H, club, above, shifts⟩ :=
    br.shifts_l C hw wk card sq bound cut cc wm size reg vr mr rv lr ar model
  have sub : M.MemberSubset H R.val := fun i ih =>
    ZF.v_ordinal_mem_l J W vr (show D.mem ⟨i, v.property.transitive_l Z (club.1.1 i ih)⟩ v from club.1.1 i ih)
  exact ⟨H, club, above, shifts.indiscernible_l Z hw model sub
    (fun i ih => reg.isCardinal.1.mem (club.1.1 i ih))⟩

end Dj_break_d

end YesMetaZFC.SetTheory.InnerModel

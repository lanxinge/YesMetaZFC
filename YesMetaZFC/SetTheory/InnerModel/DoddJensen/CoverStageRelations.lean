import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageInner

/-! # 规范迭代和原壳在 κ 上的有界关系

不从幂集等式推无界二元关系。过渡箭头固定 κ² 的各个元素；
在目标层将整张像与旧 κ² 相交。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A X U Y R Q b x : M.Domain} {Φ : List Lr_formula}
section
variable (Z : M.Models ZF)
local_alias "K" => ZF.models_kpi_l Z
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_iterate_d.relation_forward_l {i V}
    (p : Dj_iterate_d k κ X U i δ Y V) (kd : M.mem κ δ)
    (sq : M.IsCartesianProduct I Q κ κ) (sub : M.MemberSubset R Q) (rx : M.mem R X) :
    M.mem R Y := by
  obtain_dep ⟨α, L, A', G, H, S, c, T, step, rec, si⟩ := p
  have h := (dj_history0_iff_l k).mp rec
  obtainₛ z, zero := ⟪∅[M]⟫
  have hi := step.predecessor_mem
  have oa := h.diagram.order.ordinal
  have hz := oa.empty_mem_of_nonempty k ⟨i, hi⟩ zero
  obtain_dep ⟨d, N, root⟩ := h.root_at_l ⟨i, hi⟩ zero
  obtain_dep ⟨f, leg⟩ := h.map_l hz hi ((oa.compare_eq_l Z.1 hz hi).imp_right fun p => p.resolve_right (zero i))
  have lim := (h.stages _ _ _ _ _ _ root).1.limit_l
  obtain_dep ⟨F, rank⟩ := ZF.v_exists_l I Z lim.1
  have end' := (h.stages _ _ _ _ _ _ si).1
  obtain_dep ⟨a, oa', lev⟩ := end'.level
  have tr := ja_value_trans_l K lev
  have ky := tr δ end'.index κ kd
  obtain_dep ⟨P,py,prod⟩ := ja_prod_l k (ja_value_closed_l K oa' lev).1 ky ky
  have same : P = Q := Z.1.eq_of_same_members P Q (fun w => (prod w).trans (sq w).symm)
  subst P
  obtain_dep ⟨R',ry,rr⟩ := (h.arrow_function_l leg root si).2.2 R rx
  let ψ : Delta0UnarySchema 1 := {
    code := closedₛ .mem .newest (.bound 1)
    delta0 := deltaₛ .mem .. }
  let ρ : Env M 1 := ⟨fun _ => R',fun _ => R'⟩
  obtain_dep ⟨C,cy,cut⟩ := ja_separation_l Z oa' lev py ψ ρ (fun _ => ry)
  have read w (wq : M.mem w Q) : M.mem w R ↔ M.mem w R' := by
    obtain_dep ⟨l, lk, r, rk, pair⟩ := (sq w).mp wq
    have wf := ZF.v_kpair_mem_l Z lim rank (ZF.v_ordinal_mem_l I Z rank lk)
      (ZF.v_ordinal_mem_l I Z rank rk) pair
    have keep := h.low_rank_l Z leg root si (.inr rfl) rank w wf
    exact h.mem_iff_l leg (keep.2 (keep.1.mpr (tr Q py w wq))) rr
  have eq : R = C := by
    apply Z.1.eq_of_same_members
    intro w
    have sat : ψ.denote ρ w ↔ M.mem w R' := readₛ Formula.satisfies_mem_iff ..
    exact ⟨fun wr => (cut w).mpr ⟨sub w wr,sat.mpr ((read w (sub w wr)).mp wr)⟩,
      fun wc => (read w ((cut w).mp wc).1).mpr (sat.mp ((cut w).mp wc).2)⟩
  exact eq.symm ▸ cy

end

end YesMetaZFC.SetTheory.InnerModel

import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemTable
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMasterCode

/-! # 规范 Σ₁ Skolem 壳

对真实 Skolem 图作内部 ω 步闭包。闭包条件量化原生内部 Σ₁ 公式和全部
内部有限赋值，最小壳从同一张运算图的递归并读出。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 在给定层的规范良序上，从实际种子集合取最小的 Skolem 闭壳。 -/
theorem ra_sw_hull_order_l (Z : M.Models ZF) {ω A β C L T : M.Domain} (hw : M.IsOmega ω)
    (ob : M.IsOrdinal β) (hL : Ra_order_value_d A β C L) (sub : M.MemberSubset T C) :
    ∃ H, Ra_sw_hull_d (ZF.modelsKP Z) ω A C L T H := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨D, G, fn, read⟩ := ra_sw_table_l Z hw ob hL
  obtain_dep ⟨_, _, H, _, _, _, _, _, hull⟩ := ZF.fc_hull_chain_l I Z hw (T := ω) fn sub
  refine ⟨H, hull.1, (ra_sw_table_closed_l Z hw read hull.2.1).mp hull.2.2.1, ?_⟩
  exact fun E inc cl => hull.2.2.2 E inc ((ra_sw_table_closed_l Z hw read cl.1).mpr cl)

theorem ra_sw_hull_exists_l (Z : M.Models ZF) {ω A α C T : M.Domain} (oa : M.IsOrdinal α)
    (hw : M.IsOmega ω) (hC : Ja_value_d A α C) (sub : M.MemberSubset T C) :
    ∃ β L H, M.IsOrdinal β ∧ Ra_order_value_d A β C L ∧ Ra_sw_hull_d (ZF.modelsKP Z) ω A C L T H := by
  obtain_dep ⟨β, L, ob, hL⟩ := ja_order_rep_l Z oa hC
  obtain_dep ⟨H, hH⟩ := ra_sw_hull_order_l Z hw ob hL sub
  exact ⟨β, L, H, ob, hL, hH⟩

theorem Ra_sw_hull_d.unique_l (k : M.Models KP) {ω A C L T H J : M.Domain}
    (h : Ra_sw_hull_d k ω A C L T H) (j : Ra_sw_hull_d k ω A C L T J) : H = J :=
  k.1.eq_of_same_members H J fun x => ⟨h.2.2 J j.1 j.2.1 x, j.2.2 H h.1 h.2.1 x⟩

/-- 用第一投影与第一标准参数作为同一规范壳的全部种子。 -/
theorem ra_sw_projectum_hull_l (Z : M.Models ZF) {ω A α C ρ p : M.Domain} (oa : M.IsOrdinal α)
    (hw : M.IsOmega ω) (hC : Ja_value_d A α C) (sub : M.MemberSubset ρ C) (pC : M.mem p C) :
    ∃ T β L H, (∀ x, M.mem x T ↔ M.mem x ρ ∨ x = p) ∧
      M.IsOrdinal β ∧ Ra_order_value_d A β C L ∧ Ra_sw_hull_d (ZF.modelsKP Z) ω A C L T H := by
  obtain_dep ⟨T, hT⟩ := KP.exists_insert (ZF.modelsKP Z) ρ p
  obtain_dep ⟨β, L, H, ob, hL, hull⟩ := ra_sw_hull_exists_l Z oa hw hC (fun x hx =>
    ((hT x).mp hx).elim (sub x) (fun eq => eq.symm ▸ pC))
  exact ⟨T, β, L, H, hT, ob, hL, hull⟩

/-- 原层中为真的内部 Σ₁ 见证问题，在任何同图闭壳中已有返回值。 -/
theorem Ra_sw_closed_d.witness_l (Z : M.Models ZF) {ω A B α β c C R L H u a i s b n F r : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (ob : M.IsOrdinal β)
    (hL : Ra_order_value_d A β C L) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B R)
    (same : ∀ y, M.mem y C → (M.mem y A ↔ M.mem y B)) (h : Ra_sw_closed_d (ZF.modelsKP Z) ω A C L H)
    (hu : M.mem u H) (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r) (hi : M.mem i ω)
    (hb : M.mem b ω) (hf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s b H)
    (ex : ∃ x, M.mem x C ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c C u a i s x) :
    ∃ x, M.mem x H ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c C u a i s x := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have uC := h.1 u hu
  have aC := ja_sformula_mem_l Z hw oa hC uC ha.1
  obtain_dep ⟨w, hw', nat⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  have iC := ja_natural_mem_l Z hC uC ((nat i).mp ((hw'.eq_l Z.1 hw).symm ▸ hi))
  have sC := rd_finite_seq_mem_l Z hw (ja_value_closed_l (ZF.models_kpi_l Z) oa hC).1 uC hb (hf.mono_target_l I h.1)
  let z : {y // M.mem y C} := ⟨u, uC⟩
  let ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 4 :=
    ⟨fun j => [z, ⟨a, aC⟩, ⟨i, iC⟩, ⟨s, sC⟩].get j, fun _ => z⟩
  have graph := ja_skw_l Z hw oa hC hs same ρ ha hi
  obtain_dep ⟨x, hx, _⟩ := graph.2 (ex.elim fun y h => ⟨⟨y, h.1⟩, h.2⟩)
  have val : Ra_sw_val_d k A C L u a i s x.val := (pr_skw_read_l Z oa hC ob hL hs same (ρ.push x)).mp hx
  exact ⟨x.val, h.2 u hu a n F r ha i hi b hb s hf x.val x.property val, graph.1 x hx⟩

end YesMetaZFC.SetTheory.InnerModel

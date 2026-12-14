import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreOperations
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerPowerCore

/-! # 鼠模型任意迭代的载体、谓词及带谓词初段仍在 K
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω D X U i a Y V : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "N" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "e" => (Subtype.val : N.Domain → M.Domain)
include hw

/-- K 可用给定谓词重作任意序数层，层号无基数限制。 -/
theoremₛ Dj_core_d.jensen_l {b} (cu : Dj_core_d k ω U) (ob : M.IsOrdinal b)
    (lev : Ja_value_d U b X) : Dj_core_d k ω X := by
  have im := dj_core_inner_l Z ω
  let u : N.Domain := ⟨U, cu⟩
  let c : N.Domain := ⟨b, dj_core_ordinal_l Z b ob⟩
  obtain_dep ⟨T, lt⟩ := ja_value_exists_l (ZF.models_kpi_l W) u c
  have out := lt.image_l e im.inj im.full
  have eq : T.val = X := ja_value_unique_l K out lev
  exact eq ▸ T.property

theoremₛ Dj_core_d.cut_l (cu) (cx : Dj_core_d k ω X) (cut : Ra_cut_d U X V) :
    Dj_core_d k ω V := by
  let φ : Delta0UnarySchema 1 := { code := closedₛ .mem .newest (.bound 1), delta0 := deltaₛ .mem .. }
  obtain_dep ⟨T, ct, sep⟩ := cx.sep_l Z hw φ ⟨fun _ => U, fun _ => U⟩ (fun _ => cu)
  have tr : Ra_cut_d U X T := ra_cut_iff_l.mpr (fun v =>
    (sep v).trans (and_congr_right fun _ => readₛ Formula.satisfies_mem_iff ..))
  exact ra_cut_unique_l Z.1 tr cut ▸ ct

theoremₛ Dj_mouse1_d.iterate_core_l (mouse : Dj_mouse1_d k ω D X U) (oi : M.IsOrdinal i)
    (move : Dj_iterate_d k D X U i a Y V) : Dj_core_d k ω Y ∧ Dj_core_d k ω V := by
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨s, triple⟩ := pc_triple_exists_l k D X U
  have ms : Dj_mouse_code_d k ω s := ⟨D, X, U, triple, mouse⟩
  let t : N.Domain := ⟨s, dj_core_of_single_l Z (.inr ⟨s, ms, dj_mouse_construct_self_l Z s⟩)⟩
  let r : N.Domain := ⟨i, dj_core_ordinal_l Z i oi⟩
  obtainₛ w, wo := ⟪ωₛ[N]⟫ via W
  have eq := KP.kp_omega_image_eq_l l k e im.inj im.full wo hw
  have inner := (im.dj_mouse_l W Z (s := t) wo (eq.symm ▸ hw)).mpr (eq.symm ▸ ms)
  obtain_dep ⟨B, P, target⟩ := inner.target_l W ((KP.kp_ord_image_l l k e im.inj im.full (a := r)).mpr oi)
  have out := target.image_l l k e im.inj im.full
  have same : B.val = Y ∧ P.val = V := out.unique_l Z ⟨D, X, U, a, triple, move⟩
  exact ⟨same.1 ▸ B.property, same.2 ▸ P.property⟩

omit hw in
/-- 同一鼠模型的两个实际迭代终点及相应过渡箭头可在一条历史中同时读取。 -/
theoremₛ Dj_iterate_d.arrow_l {j b T W} (ij : M.mem i j)
    (left : Dj_iterate_d k D X U i a Y V) (right : Dj_iterate_d k D X U j b T W) :
    ∃ α L Q G R H c P d S f, Dj_history_d k D X U α L Q G R H ∧
      Dj_at_d Q R H i a Y V c P ∧ Dj_at_d Q R H j b T W d S ∧ It_map_d G i j f := by
  obtain_dep ⟨α, _, _, _, _, _, c, P, si, short, first⟩ := left
  obtain_dep ⟨β, L, Q, G, R, H, d, S, sj, long, last⟩ := right
  have h := (dj_history0_iff_l k).mp long
  have ob := h.diagram.order.ordinal
  have ib := ob.transitive j sj.predecessor_mem i ij
  have le : M.MemberSubset α β := fun t ht =>
    ((si t).mp ht).elim (ob.transitive i ib t) (fun eq => Z.1.eq_of_same_members t i eq ▸ ib)
  have old := ((h.compare_prefix_l Z ((dj_history0_iff_l k).mp short) le).at_iff_l si.predecessor_mem).mp first
  obtain_dep ⟨f, leg⟩ := h.map_l ib sj.predecessor_mem (.inr ij)
  exact ⟨β, L, Q, G, R, H, c, P, d, S, f, h, old, last, leg⟩

omit hw in
/-- 较早阶段临界点的子集在后续阶段不增不减。 -/
theoremₛ Dj_iterate_d.later_subsets_l {j b T W x} (ij left right)
    (sub : M.MemberSubset x a) : M.mem x Y ↔ M.mem x T := by
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, h, old, last, _⟩ := left.arrow_l Z ij right
  exact h.subsets_l Z (.inr ij) old last sub

omit hw in
/-- 从任意后续阶段读回低秩对象的集合，整个集合的秩可达到临界点。 -/
theoremₛ Dj_iterate_d.later_rank_l {j b T W H x} (ij left right)
    (rank : V_d (kp_pair_l k) a H) (sub : M.MemberSubset x H) (xt : M.mem x T) : M.mem x Y := by
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, h, old, last, leg⟩ := left.arrow_l Z ij right
  obtain_dep ⟨_, _, lev⟩ := right.stage_l.level
  apply h.of_fixed_members_l Z leg old last xt
  intro z zx
  have keep := h.low_rank_l Z leg old last (.inr rfl) rank z (sub z zx)
  exact keep.2 (keep.1.mpr (ja_value_trans_l K lev x xt z zx))

end YesMetaZFC.SetTheory.InnerModel

import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseSpan
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerMouse
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerPower
import YesMetaZFC.SetTheory.CumulativeOmega

/-! # 较高比较模型包含较早模型的有界二元关系

在左边迭代时用严格的秩界。在右边读回时允许关系在临界点上无界，
这里只需每个有序对都被固定。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω s t D X U E Y V Q R : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_iterate_d.relation_back_l {i b B W} (p : Dj_iterate_d k D X U i b B W)
    (sq : M.IsCartesianProduct I Q D D) (sub : M.MemberSubset R Q) (rb : M.mem R B) :
    M.mem R X := by
  obtain_dep ⟨α, L, A, G, H, S, c, T, step, rec, si⟩ := p
  have h := (dj_history0_iff_l k).mp rec
  obtainₛ z, zero := ⟪∅[M]⟫
  have hi := step.predecessor_mem
  have oa := h.diagram.order.ordinal
  have hz := oa.empty_mem_of_nonempty k ⟨i, hi⟩ zero
  obtain_dep ⟨d, N, root⟩ := h.root_at_l ⟨i, hi⟩ zero
  obtain_dep ⟨f, leg⟩ := h.map_l hz hi ((oa.compare_eq_l Z.1 hz hi).imp_right fun p => p.resolve_right (zero i))
  have lim := (h.stages _ _ _ _ _ _ root).1.limit_l
  obtain_dep ⟨F, rank⟩ := ZF.v_exists_l I Z lim.1
  obtain_dep ⟨_, _, lev⟩ := (h.stages _ _ _ _ _ _ si).1.level
  apply h.of_fixed_members_l Z leg root si rb
  intro p pr
  obtain_dep ⟨x, xd, y, yd, pair⟩ := (sq p).mp (sub p pr)
  have pf := ZF.v_kpair_mem_l Z lim rank (ZF.v_ordinal_mem_l I Z rank xd) (ZF.v_ordinal_mem_l I Z rank yd) pair
  have keep := h.low_rank_l Z leg root si (.inr rfl) rank p pf
  exact keep.2 (keep.1.mpr (ja_value_trans_l K lev R rb p pr))

theoremₛ Dj_height_le_d.relation_l (le : Dj_height_le_d k ω s t) (sc : Rd_triple_d s E Y V)
    (tc : Rd_triple_d t D X U) (de : M.mem D E)
    (sq sub) (ry : M.mem R Y) :
    M.mem R X := by
  obtain_dep ⟨θ, F, _, _, _, _, _, _, _, _, ⟨_, _, _, c, m, _, _, _, _, sx, h⟩,
    ⟨_, _, _, c', _, _, _, _, _, ty, g⟩, u, v, ab⟩ := le
  obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l sc c
  obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l tc c'
  obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l sx u
  obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l ty v
  obtain_dep ⟨_, _, _, _, a, l, q, j, n, w, _, _, B, P, i, G, _, step, it, _, _, at', _, _, lb⟩ := h
  obtain_dep ⟨_, _, _, _, b, r, z, f, t', H, _, _, A, W, d, S, _, step', it', _, _, at'', _, _, la⟩ := g
  have p : Dj_iterate_d k E Y V θ θ B P := ⟨a, l, q, j, n, w, i, G, step, it, at'⟩
  have p' : Dj_iterate_d k D X U θ θ A W := ⟨b, r, z, f, t', H, d, S, step', it', at''⟩
  have lim := (m.2.1.stage_l Z).limit_l
  obtain_dep ⟨T, rank⟩ := ZF.v_exists_l I Z lim.1
  have dt := ZF.v_ordinal_mem_l I Z rank de
  have rt := v_subset_mem_l I rank (ZF.v_product_mem_l I Z rank lim dt dt sq) sub
  exact p'.relation_back_l Z sq sub
    (ja_value_mono_l K ab lb la R ((p.low_rank_l Z (.inr rfl) rank R rt).mp ry))

theoremₛ Dj_iterable_d.relation_gen_l {γ} (hw : M.IsOmega ω)
    (it : Dj_iterable_d k D X U) (gd : M.mem γ D)
    (sq : M.IsCartesianProduct I Q γ γ) (sub) (rx : M.mem R X) :
    ∃ E Y V, Dj_mouse1_d k ω E Y V ∧ M.mem γ E ∧ M.mem R Y ∧
      ∃ ρ p, M.SuccessorOf ρ γ ∧ Dj_gen1_d k ω E Y V ρ p := by
  obtain_dep ⟨e, B, A, j, _, _, _, _, _, m, ge, ⟨ρ, p, step, gen⟩, sx, sy, h, ⟨r, rr⟩, fix⟩ :=
    it.name_core_l Z hw gd rx
  obtain_dep ⟨_, _, lx⟩ := (it.stage_l Z).level
  obtain_dep ⟨_, oa, lb⟩ := (m.2.1.stage_l Z).level
  have g := h.s0_l I
  have eq := g.low_relation_l Z sy.2 sx.2 (ja_value_trans_l K lb) (ja_value_trans_l K lx)
    (fun a ha => fix a (.inl ha)) (ja_value_closed_l K oa lb).1 sq rr sub
  exact ⟨e, B, A, m, ge, eq ▸ h.inject.1.input_mem_of_pairMember rr, ρ, p, step, gen⟩

theoremₛ Dj_iterable_d.relation_mouse_l {γ θ} (hw it gd) (lim : M.IsLimitOrdinal θ) (gt : M.mem γ θ)
    (sq : M.IsCartesianProduct I Q γ γ) (sub rx) :
    ∃ s E Y V, Dj_short_d k ω θ s ∧ Rd_triple_d s E Y V ∧ M.mem γ E ∧ M.mem R Y := by
  obtain_dep ⟨e, B, A, m, ge, ry, ρ, p, step, gen⟩ := it.relation_gen_l Z hw gd sq sub rx
  obtain_dep ⟨s, tag⟩ := pc_triple_exists_l k e B A
  exact ⟨s, e, B, A, ⟨e, B, A, γ, ρ, p, tag, m, oc_succ_in_lim_l k lim gt step, step, gen⟩,
    tag, ge, ry⟩

end YesMetaZFC.SetTheory.InnerModel

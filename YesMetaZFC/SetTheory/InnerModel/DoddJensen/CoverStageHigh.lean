import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageRank
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerClubSlice
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerPowerCore

/-! # 用临界点高于 τ 的一层核对 E

在 K 内取一个真正的可迭代层，精确读取 K 的低部到 τ；
再取它在同一次逆坍塌下的原像。前一个临界点严格高于 τ，
后一个临界点严格高于 η。故迭代后仍能读取 E 的全部旧成员，
不必假定整个 Hτ 都在低部。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ τ κ η B j A Q U S P E F X V T R : M.Domain}
  {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
include hw

theoremₛ Dj_local_stage_d.upper_l {t} (s : Dj_local_stage_d k ω δ X V)
    (ct : D.IsCardinal J t) :
    ∃ d Y H : D.Domain, M.mem t.val d.val ∧ Dj_iterable_d k d.val Y.val H.val ∧
      M.MemberSubset H.val Y.val ∧
      ∀ y : D.Domain, Dj_hered_d k ω t.val y.val → (M.mem y.val Y.val ↔ Dj_lower_d l y) := by
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨v,L,U,it⟩ := dj_core_iterable_l C hw s.2.2.1
  obtainₛ w,wo := ⟪ωₛ[D]⟫ via W
  obtain_dep ⟨G,rk⟩ := ZF.v_exists_l J W ct.1
  obtain_dep ⟨d,_,_,Y,H,td,_,_,_,_,_,cut,high,read⟩ :=
    dj_lower_club_stage_l (dj_core_zfc_l C hw) wo rk it
  refine ⟨d,Y,H,td,(dj_core_iterable_iff_l Z hw).mp high,
    KP.kp_sub_image_l Subtype.val im.full (fun x hx => (cut.1 x hx).1),fun y hy => ?_⟩
  obtain_dep ⟨G',rk'⟩ := ZF.v_exists_l I Z ((KP.kp_ord_image_l l k Subtype.val im.inj im.full).mp ct.1)
  exact read y ((rk_image_mem_l W Z Subtype.val im.inj im.full rk rk' y).mpr
    (hy.rank_l Z hw ct rk'))

variable (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
  (bad : Dj_failure_d k ω μ τ T)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
include inf hd bad g

/-- 取壳前只须加 d、Y、H 三个参数。 -/
theoremₛ Dj_reduction_d.upper_iterate_l {d Y H : D.Domain} {e}
    (read : (⟨3,dj_stage_m .newest (.bound 1) (.bound 2),by simp -implicitDefEqProofs⟩ :
      Lr_formula) ∈ Φ) (rank : dj_rank_test ∈ Φ)
    (club : Oc_club_filter_d δ R)
    (td : M.mem τ d.val) (it : Dj_iterable_d k d.val Y.val H.val)
    (hy : M.MemberSubset H.val Y.val)
    (lower : ∀ y : D.Domain, Dj_hered_d k ω τ y.val → (M.mem y.val Y.val ↔ Dj_lower_d l y))
    (ed : Rd_entry_d e d.val j) (xy : Rd_entry_d X Y.val j) (vh : Rd_entry_d V H.val j) :
    ∃ b N L, M.IsOrdinal b ∧ M.mem δ b ∧ M.mem η e ∧ Dj_iterable_d k e X V ∧
      Dj_iterate_d k e X V δ δ N L ∧ Dj_iterable_d k δ N L ∧ Ja_value_d R b N ∧
      Ra_cut_d R N L ∧
      (∀ ⦃u x⦄, M.mem u η → M.mem x N → Ra_bounded_d u x → M.mem x E) ∧
      ∀ x (y : D.Domain), M.mem x E → Rd_entry_d x y.val j → (M.mem x N ↔ Dj_lower_d l y) := by
  have m := g.toLr_map_d
  have ee := (m.mem_l Z hw g.image ed).mpr td
  obtain ⟨_,_,_,src⟩ := g.toDj_hull_map_d.upper_pull_l Z hw ed read Y.property H.property it hy xy vh
  obtainₛ _,inc := ⟪X ↪ B⟫ using I via (m.trans X (m.src_l xy))
  obtain_dep ⟨_,size⟩ := g.size
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  have md := (hd.2 μ inf.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  obtain_dep ⟨N,L,long,iter,cut,b,ob,lev⟩ := src.regular_iterate_l C hw
    (ZFC.hartogs_regular_l I C hw inf hd) wd md (ZF.exists_compositionInjection Z I inc size) club
  refine ⟨b,N,L,ob,dj_stage_index_l C hw inf hd ob lev (iter.stage_l Z).index,
    ee,src,long,iter,lev,cut,?_,?_⟩
  · intro u x ue xn bound
    obtainₛ Q',sq := ⟪u ×ₖ u⟫
    obtain_dep ⟨G,rk⟩ := ZF.v_exists_l I Z g.height
    have lim := (m.limit_l Z hw g.image).mpr (bad.limit_l Z hw inf)
    have uv := ZF.v_ordinal_mem_l I Z rk ue
    have loc := (ra_bounded_iff_l sq).mp bound
    have xv := loc.elim (v_subset_mem_l I rk uv)
      (v_subset_mem_l I rk (ZF.v_product_mem_l I Z rk lim uv uv sq))
    have xx := (long.low_rank_l Z (.inl ee) rk x xv).mpr xn
    obtain_dep ⟨y,xj⟩ := m.value_l (m.trans X (m.src_l xy) x xx)
    exact g.low_hered_l C hw inf hd bad ue sq loc xj
      (Y.property.transitive_l Z ((m.mem_l Z hw xj xy).mp xx))
  · intro x y xe xj
    obtain_dep ⟨G,rk⟩ := ZF.v_exists_l I Z g.height
    have low := long.low_rank_l Z (.inl ee) rk x (g.part_rank_l C hw inf hd bad rank rk x xe)
    exact low.symm.trans ((m.mem_l Z hw xj xy).trans
      (lower y ((g.targetPart y.val).mp ((m.mem_l Z hw xj g.part).mp xe))))

end YesMetaZFC.SetTheory.InnerModel

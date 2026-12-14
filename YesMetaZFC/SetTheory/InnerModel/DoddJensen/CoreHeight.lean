import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreFamily
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCountable
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureStageDirected

/-! # 共尾生成元的共同比较高度

同一正则基数上，比较像的高度决定生成类的包含。若一个鼠模型不能构造
另一个鼠模型，后者的高度必严格更大。将这些高度取并，得到临界点固定的
可迭代极限层。每个成员都可由某个鼠模型构造，却没有单个鼠模型容纳所有成员。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Dj_mheight_d / dj_mheight_m (ω κ F s a) in M using k, k.1 :=
  ⟪∃ v ρ p, Dj_mouse_key_d(ω,κ,F,s,v) ∧ Rd_triple_d(v,a,ρ,p)⟫

namespace Dj_mheight_d
variable (Z : M.Models ZF) {ω κ F s t a b : M.Domain}
local_alias "k" => ZF.modelsKP Z
local_alias "K₀" => ZF.models_kpi_l Z

theoremₛ unique_l (x : Dj_mheight_d k ω κ F s a) (y : Dj_mheight_d k ω κ F s b) : a = b := by
  obtain_dep ⟨u, _, _, hx, ax⟩ := x
  obtain_dep ⟨v, _, _, hy, by'⟩ := y
  obtain rfl := hx.unique_l Z hy
  exact (rd_triple_injective_l ax by').1

/-- 比较像及其测度迹都在源鼠模型生成的相对类中。 -/
theoremₛ level_l (h : Dj_mheight_d k ω κ F s a) :
    M.IsOrdinal a ∧ ∃ X U, Ja_value_d F a X ∧ Ra_cut_d F X U ∧ Dj_iterable_d k κ X U ∧
      Dj_mouse_construct_d s X ∧ Dj_mouse_construct_d s U ∧ Dj_target_d k κ s X U := by
  obtain_dep ⟨_, _, _, ⟨D, B, W, code, m, _, b, _, _, tuple, key⟩, ax⟩ := h
  obtain ⟨rfl, _, _⟩ := rd_triple_injective_l ax tuple
  obtain_dep ⟨oa, _, _, _, α, L, Q, G, K, H, _, _, X, U, c, R, _, suc, rec, _, _, at', _, cut, lx⟩ := key
  have move : Dj_iterate_d k D B W κ κ X U := ⟨α, L, Q, G, K, H, c, R, suc, rec, at'⟩
  obtain_dep ⟨T, tc⟩ := ZF.tc_exists_l (kp_pair_l k) Z s
  obtain ⟨dt, bt, wt⟩ := rd_triple_mem_l code tc.1 tc.2.1
  have known {x} (hx : M.mem x T) :=
    Relative.la_transitive_l T K₀ tc.1 (Relative.la_seed_l T K₀) hx
  obtain ⟨_, xt, ut⟩ := Relative.la_measure_iterate_l Z tc.1 (known dt) (known bt) (known wt)
    (dj_stage0_iff_l.mp m.1) m.2.1 move
  exact ⟨oa, X, U, lx, cut, move.iterable_l Z m.2.1, ⟨T, tc, xt⟩, ⟨T, tc, ut⟩, D, B, W, κ, code, move⟩

theoremₛ recover_l {Y W} (hw : M.IsOmega ω) (h)
    (ob : M.IsOrdinal b) (ly : Ja_value_d F b Y) (cut : Ra_cut_d F Y W) (le : M.MemberSubset a b)
    (yt : Dj_mouse_construct_d t Y) (wt : Dj_mouse_construct_d t W) : Dj_mouse_construct_d t s := by
  obtain_dep ⟨_, _, _, ⟨_, _, _, code, m, _, _, _, _, tuple, key⟩, ax⟩ := h
  obtain ⟨rfl, _, _⟩ := rd_triple_injective_l ax tuple
  obtain_dep ⟨T, tc, yT⟩ := yt
  obtain_dep ⟨U, uc, wU⟩ := wt
  exact ⟨T, tc, key.recover_l Z hw m.2.2.1 code ob ly cut le tc.1 yT (tc_unique_l Z.1 uc tc ▸ wU)⟩

theoremₛ strict_l (hw) (hs : Dj_mheight_d k ω κ F s a)
    (ht : Dj_mheight_d k ω κ F t b) (miss : ¬ Dj_mouse_construct_d s t) : M.mem a b := by
  obtain_dep ⟨oa, X, U, lx, cut, _, xs, us, _⟩ := hs.level_l Z
  have no (le : M.MemberSubset b a) := miss (ht.recover_l Z hw oa lx cut le xs us)
  rcases KP.ordinal_trichotomy_l k oa (ht.level_l Z).1 with rfl | ab | ba
  · exact (no fun _ h => h).elim
  · exact ab
  · exact (no (oa.transitive b ba)).elim

end Dj_mheight_d

section
variable (C : M.Models ZFC) {ω A : M.Domain}
local_alias "z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP z
local_alias "K₀" => ZF.models_kpi_l z

/-- 在已给出所有比较像的同一阶段取并。 -/
theoremₛ dj_family_at_l {κ F} (hw : M.IsOmega ω) (stage : Dj_compare_stage_d k ω κ F)
    (keys : ∀ s, M.mem s A → ∃ v, Dj_mouse_key_d k ω κ F s v) (ne : ∃ s, M.mem s A) :
    ∃ b Y W, M.IsOrdinal b ∧
      Ja_value_d F b Y ∧ Ra_cut_d F Y W ∧ Dj_iterable_d k κ Y W ∧
      (∀ s, M.mem s A → ∃ a, Dj_mheight_d k ω κ F s a ∧ M.MemberSubset a b) ∧
      (∀ i, M.mem i b → ∃ s a, M.mem s A ∧ Dj_mheight_d k ω κ F s a ∧ M.mem i a) ∧
      ∀ x, M.mem x Y → ∃ s a X U, M.mem s A ∧ Dj_mheight_d k ω κ F s a ∧
        Ja_value_d F a X ∧ Ra_cut_d F X U ∧ M.mem x X := by
  have total s (sa : M.mem s A) : ∃ a, Dj_mheight_d k ω κ F s a := by
    obtain_dep ⟨v, key⟩ := keys s sa
    obtain_dep ⟨a, ρ, p, tuple, _⟩ := key.tuple_l
    exact ⟨a, v, ρ, p, key, tuple⟩
  obtainₛ J, image := ⟪s ∈ A ↦ a | Dj_mheight_d(ω, κ, F, s, a)⟫
  case unique => exact fun s _ a b ha hb => ha.unique_l z hb
  have read a : M.mem a J ↔ ∃ s, M.mem s A ∧ Dj_mheight_d k ω κ F s a :=
    image a
  obtainₛ b, un := ⟪⋃J⟫
  have ob := Structure.IsOrdinal.of_union k un (fun a ha =>
    ((read a).mp ha).elim fun _ q => (q.2.level_l z).1)
  obtain_dep ⟨s, sa⟩ := ne
  obtain_dep ⟨a, ha⟩ := total s sa
  have ja := (read a).mpr ⟨s, sa, ha⟩
  obtain_dep ⟨Y, ly⟩ := ja_value_exists_l K₀ F b
  obtain_dep ⟨W, cut, st, pre, _⟩ := dj_stage_sup_l z (D := κ) ⟨a, ja⟩ un ly (by
    intro c jc
    obtain_dep ⟨_, _, hc⟩ := (read c).mp jc
    obtain_dep ⟨oc, X, U, lx, cu, ix, _⟩ := hc.level_l z
    exact ⟨oc, X, U, lx, cu, ix⟩)
  have it := dj_club_iterable_l C hw stage.1 stage.2.1 stage.2.2 cut st
  refine ⟨b, Y, W, ob, ly, cut, it, ?_, ?_, ?_⟩
  · intro t ta
    obtain_dep ⟨c, hc⟩ := total t ta
    exact ⟨c, hc, fun i hi => (un i).mpr ⟨c, (read c).mpr ⟨t, ta, hc⟩, hi⟩⟩
  · intro i hi
    obtain_dep ⟨c, jc, ic⟩ := (un i).mp hi
    obtain_dep ⟨t, ta, ht⟩ := (read c).mp jc
    exact ⟨t, c, ta, ht, ic⟩
  · intro x xy
    obtain_dep ⟨c, X, U, jc, lx, cu, _, xx⟩ := pre x xy
    obtain_dep ⟨t, ta, ht⟩ := (read c).mp jc
    exact ⟨t, c, X, U, ta, ht, lx, cu, xx⟩

/-- 任一非空鼠模型集在足够高的共同临界点有实际的比较并层。 -/
theoremₛ dj_family_stage_l {δ} (hw) (od : M.IsOrdinal δ)
    (fam : ∀ s, M.mem s A → Dj_mouse_code_d k ω s) (ne) :
    ∃ κ F b Y W, M.mem δ κ ∧ Dj_compare_stage_d k ω κ F ∧ M.IsOrdinal b ∧
      Ja_value_d F b Y ∧ Ra_cut_d F Y W ∧ Dj_iterable_d k κ Y W ∧
      (∀ s, M.mem s A → ∃ a, Dj_mheight_d k ω κ F s a ∧ M.MemberSubset a b) ∧
      (∀ i, M.mem i b → ∃ s a, M.mem s A ∧ Dj_mheight_d k ω κ F s a ∧ M.mem i a) ∧
      ∀ x, M.mem x Y → ∃ s a X U, M.mem s A ∧ Dj_mheight_d k ω κ F s a ∧
        Ja_value_d F a X ∧ Ra_cut_d F X U ∧ M.mem x X := by
  obtain_dep ⟨κ, F, dk, stage, keys⟩ := dj_family_comparison_l C hw od fam
  obtain_dep ⟨b, Y, W, data⟩ := dj_family_at_l C hw stage keys ne
  exact ⟨κ, F, b, Y, W, dk, stage, data⟩

end

namespace Dj_cofinal_d
variable (C : M.Models ZFC) {ω V A R : M.Domain}
local_alias "z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP z
local_alias "K₀" => ZF.models_kpi_l z

theoremₛ stage_l {δ} (hw : M.IsOmega ω) (h : Dj_cofinal_d k ω V A R)
    (od : M.IsOrdinal δ) :
    ∃ κ F b Y W, M.mem δ κ ∧ Dj_compare_stage_d k ω κ F ∧ M.IsLimitOrdinal b ∧
      Ja_value_d F b Y ∧ Ra_cut_d F Y W ∧ Dj_iterable_d k κ Y W ∧
      (∀ x, M.mem x Y → Dj_constructible_d k ω x) ∧
      ∀ t, Dj_mouse_code_d k ω t → ¬ ∀ x, M.mem x Y → Dj_mouse_construct_d t x := by
  have fam s (hs : M.mem s A) : Dj_mouse_code_d k ω s :=
    (h.generators s hs).elim fun _ hx => hx.2.1
  obtain_dep ⟨s, sa, _⟩ := (h.union ω).mp (dj_constructible_ordinal_l z (hw.isOrdinal k))
  obtain_dep ⟨κ, F, b, Y, W, dk, stage, ob, ly, cut, it, total, un, pre⟩ :=
    dj_family_stage_l C hw od fam ⟨s, sa⟩
  have below t a (ta : M.mem t A) (ha : Dj_mheight_d k ω κ F t a) : M.mem a b := by
    obtain_dep ⟨u, ua, _, miss⟩ := h.cofinal t (fam t ta)
    obtain_dep ⟨c, hc, sub⟩ := total u ua
    exact sub a (ha.strict_l z hw hc miss)
  obtain_dep ⟨a, ha, _⟩ := total s sa
  have lim : M.IsLimitOrdinal b := by
    refine ⟨ob, ⟨a, below s a sa ha⟩, fun i hi => ?_⟩
    obtain_dep ⟨t, c, ta, ht, ic⟩ := un i hi
    exact ⟨c, below t c ta ht, ic⟩
  refine ⟨κ, F, b, Y, W, dk, stage, lim, ly, cut, it, ?_, ?_⟩
  · intro x xy
    obtain_dep ⟨t, c, X, _, ta, ht, lx, _, xx⟩ := pre x xy
    obtain_dep ⟨_, X', _, lx', _, _, xt, _⟩ := ht.level_l z
    obtain rfl := ja_value_unique_l K₀ lx lx'
    exact (h.union x).mpr ⟨t, ta, xt.transitive_l z xx⟩
  · intro t mt all
    obtain_dep ⟨u, ua, _, miss⟩ := h.cofinal t mt
    obtain_dep ⟨c, hc, _⟩ := total u ua
    obtain_dep ⟨oc, X, U, lx, cu, _⟩ := hc.level_l z
    have xy := ja_value_mem_l K₀ (below u c ua hc) lx ly
    have uy := (ja_value_closed_l K₀ ob ly).2 X xy U cu
    exact miss (hc.recover_l z hw oc lx cu (fun _ h => h) (all X xy) (all U uy))

end Dj_cofinal_d

/-- 并类若不满足 ZFC，则任意高处都有一个可迭代的极限层，
其成员逐个属于并类，却连一个包含它的并类集合都不存在。 -/
theoremₛ dj_core_uncovered_l (C : M.Models ZFC) {ω δ} (hw : M.IsOmega ω)
    (od : M.IsOrdinal δ) :
    let z := ZFC.models_zf_l C
    let k := ZF.modelsKP z
    (dj_model_l z ω).Models ZFC ∨ ∃ κ F b Y W, M.mem δ κ ∧ Dj_compare_stage_d k ω κ F ∧
      M.IsLimitOrdinal b ∧ Ja_value_d F b Y ∧ Ra_cut_d F Y W ∧ Dj_iterable_d k κ Y W ∧
      (∀ x, M.mem x Y → Dj_constructible_d k ω x) ∧
      ¬ ∃ D, Dj_constructible_d k ω D ∧ M.MemberSubset Y D := by
  intro z k
  rcases dj_model_zfc_or_cofinal_l C hw with base | ⟨_, _, _, _, _, h⟩
  · exact .inl base
  obtain_dep ⟨κ, F, b, Y, W, dk, stage, lim, ly, cut, it, all, miss⟩ := h.stage_l C hw od
  refine .inr ⟨κ, F, b, Y, W, dk, stage, lim, ly, cut, it, all, ?_⟩
  rintro ⟨D, hd, sub⟩
  obtain_dep ⟨t, ta, dt⟩ := (h.union D).mp hd
  obtain_dep ⟨_, _, mt, _⟩ := h.generators t ta
  exact miss t mt (fun x hx => dt.transitive_l z (sub x hx))

end YesMetaZFC.SetTheory.InnerModel

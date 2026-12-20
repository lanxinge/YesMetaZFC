import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSuccessor

/-! # 最小覆盖反例在两个相邻基数上的坍塌

令 δ 为背景中 μ 的后继，χ 为 K 中 δ 的后继。两者至多为反例高度 τ。
δ 的原像没有可数共尾列。χ 的原像只有在 χ = τ 时才可能有可数共尾列。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ τ X : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ) (wm : M.mem ω μ)
  (hd : M.IsHartogsNumber I δ μ) (h : Dj_failure_d k ω μ τ X)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
local_alias "d" => (⟨δ, dj_core_ordinal_l Z δ hd.1⟩ : D.Domain)
include hw inf hd h

private theoremₛ Dj_failure_d.next_high_l {c w}
    (wo : D.IsOmega w) (id' : D.IsInfiniteCardinal J w d) (next : D.IsHartogsNumber J c d) :
    c.val = τ ∨ M.mem c.val τ ∧ Fc_high_d I μ c.val := by
  let t : D.Domain := ⟨τ, dj_core_ordinal_l Z τ h.ordinal⟩
  have card := h.cardinal_l Z hw inf.1.1
  have dt : D.mem d t := h.successor_below_l (M := M) C hw inf hd
  rcases KP.ordinal_trichotomy_l l next.1 card.1 with eq | lt | gt
  · exact .inl (congrArg e eq)
  · have reg := ZFC.hartogs_regular_l J (dj_core_zfc_l C hw) wo id' next
    have dc : D.mem d c := (next.2 d id'.1.1).mpr (ZF.exists_inclusionInjection W J (fun _ p => p))
    have im := dj_core_inner_l Z ω
    have lim := (KP.kp_limit_image_l l k e im.inj im.full).mp reg.isLimitOrdinal
    have big : ¬ M.CardinalLessOrEqual I c.val μ := by
      rintro ⟨_, f⟩
      obtainₛ _, g := ⟪δ ↪ c.val⟫ using I via (lim.1.transitive δ dc)
      exact hd.not_cardinalLessOrEqual k (ZF.exists_compositionInjection Z I g f)
    exact .inr ⟨lt, Fc_high_d.of_bound_l I lim (fun _ => h.bounded_l C hw lt reg big)⟩
  · exact (ZF.cardinal_not_le_member_l J W card dt ((next.2 t card.1).mp gt)).elim

include wm in
theoremₛ Dj_failure_d.window_l {R} (no : ¬ Im_measurable_d Z)
    (extra : M.CardinalLessOrEqual I R μ) (Φ : List Lr_formula) :
    ∃ (c : D.Domain) (κ η σ B j A Q U : M.Domain),
      D.IsHartogsNumber J c d ∧ Dj_lift_d k ω μ δ κ τ η B j A Φ ∧
      (M.IsRegularCardinal I μ → Dj_prepared_d k ω μ B j) ∧
      M.IsCartesianProduct I Q κ κ ∧ Ed_filter_d I j κ κ U ∧
      (∀ y, M.mem y X → ∃ x, Rd_entry_d x y j) ∧
      (∀ y, M.mem y R → ∃ x, Rd_entry_d x y j) ∧ Rd_entry_d σ c.val j ∧ Lr_wide_d ω κ ∧
      ((∃ v : D.Domain, M.mem v.val κ ∧ D.IsCardinal J v ∧ D.IsHartogsNumber J d v) ∨
        (∀ v, D.IsCardinal J v → ¬ D.IsHartogsNumber J d v)) ∧
      ((c.val = τ ∧ σ = η) ∨ (M.mem c.val τ ∧ M.mem σ η ∧ Lr_wide_d ω σ ∧ Fc_high_d I μ c.val)) ∧
      (Dj_agree_d k ω κ Q A → ∃ t r : D.Domain, t.val = σ ∧ r.val = κ ∧ D.IsHartogsNumber J t r) := by
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨c, next⟩ := ZF.exists_hartogsNumber W J d
  obtainₛ w, wo := ⟪ωₛ[D]⟫ via W
  have eq : w.val = ω := KP.kp_omega_image_eq_l l k e im.inj im.full wo hw
  have md := (hd.2 μ inf.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ p => p))
  have wd : D.mem w d := Eq.mpr (congrArg (fun z => M.mem z δ) eq) (hd.1.transitive μ md ω wm)
  have cd := KP.kp_cardinal_reflect_l l k e im.inj im.full (a := d) (hd.isCardinal Z I)
  have id' : D.IsInfiniteCardinal J w d := ⟨cd, ZF.exists_inclusionInjection W J (cd.1.transitive w wd)⟩
  obtain_dep ⟨P, hp, pow⟩ := dj_core_power_l Z hw d.property
  -- 若 δ 在 K 中有前驱基数，把它一同放进壳；同时保留全部指定参数。
  obtain_dep ⟨u, ud, mark⟩ : ∃ u, M.mem u δ ∧
      ((∃ v : D.Domain, v.val = u ∧ D.IsCardinal J v ∧ D.IsHartogsNumber J d v) ∨
        (∀ v, D.IsCardinal J v → ¬ D.IsHartogsNumber J d v)) := by
    by_cases has : ∃ v, D.IsCardinal J v ∧ D.IsHartogsNumber J d v
    · obtain_dep ⟨v, cv, next⟩ := has
      exact ⟨v.val, (next.2 v cv.1).mpr (ZF.exists_inclusionInjection W J (fun _ h => h)),
        .inl ⟨v, rfl, cv, next⟩⟩
    exact ⟨μ, md, .inr fun v cv n => has ⟨v, cv, n⟩⟩
  obtainₛ G, ins := ⟪R ∪ {u}⟫
  obtainₛ E, add := ⟪G ∪ {P}⟫
  obtainₛ F, add' := ⟪E ∪ {c.val}⟫
  have small := ZF.infinite_insert_l I Z hw inf
    (ZF.infinite_insert_l I Z hw inf
      (ZF.infinite_insert_l I Z hw inf extra ins) add) add'
  obtain_dep ⟨κ, η, B, j, A, g, prepared, cover, hit⟩ := h.hull_l C hw inf hd small Φ
  obtain_dep ⟨S, sp⟩ := hit P ((add' P).mpr (.inl ((add P).mpr (.inr rfl))))
  obtain_dep ⟨σ, sc⟩ := hit c.val ((add' c.val).mpr (.inr rfl))
  obtain_dep ⟨z, zu⟩ := hit u ((add' u).mpr (.inl ((add u).mpr (.inl ((ins u).mpr (.inr rfl))))))
  have zk := (g.toLr_map_d.mem_l Z hw zu g.move).mpr ud
  have uk : M.mem u κ := g.toLr_map_d.unique_l (g.fixed z zk) zu ▸ zk
  obtainₛ Q, sq := ⟪κ ×ₖ κ⟫
  obtain_dep ⟨U, u, _⟩ := g.toDj_hull_map_d.measure_l Z hw
  have reg := ZFC.hartogs_regular_l I C hw inf hd
  have high := Fc_high_d.of_bound_l I reg.isLimitOrdinal (fun _ sub => ZF.small_subset_bounded_l I Z reg sub md)
  have wide := g.trace wm κ δ g.move high
  have keep y yr := hit y ((add' y).mpr (.inl ((add y).mpr (.inl ((ins y).mpr (.inl yr))))))
  refine ⟨c, κ, η, σ, B, j, A, Q, U, next, g, prepared wm, sq, u, cover, keep, sc, wide, ?_, ?_, ?_⟩
  · exact mark.imp_left fun ⟨v, eq, hv⟩ => ⟨v, eq.symm ▸ uk, hv⟩
  · rcases h.next_high_l C hw inf hd wo id' next with same | ⟨lt, big⟩
    · exact .inl ⟨same, g.toLr_map_d.inj_l (same ▸ sc) g.image⟩
    · exact .inr ⟨lt, (g.toLr_map_d.mem_l Z hw sc g.image).mpr lt, g.trace wm σ c.val sc big, big⟩
  · intro agree
    obtain_dep ⟨t, ts, succ⟩ := g.successor_l C hw (d := d) (P := ⟨P, hp⟩) agree no wo id' next pow sc sp
    exact ⟨t, _, ts, rfl, succ⟩

end YesMetaZFC.SetTheory.InnerModel

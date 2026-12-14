import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverElementary
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSeedTransfer
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverReserve
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CriticalBlueprint
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CutoffInaccessible
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindow

/-! # 最小覆盖反例的后继重合

原像遗漏关系时，或者找到第一次压缩 η 的相对后继步，或者找到以
v+1 生成的遗漏鼠模型，其中 v 为发生遗漏的基数。
若逆坍塌已经包含临界点处的全部 K 关系，反例高度必为 K 中 δ 的后继。
此时原像也恰是 K 中 κ 的后继。测度迹有可数交时，较高的背景基数在 K
中不可达，秩层对 K 初等。在背景正则点，内外两侧还读出同一张蓝图。
若可数交失败，两个后继都有可数共尾列，而且存在没有 K 内 δ 小覆盖的平稳分离族。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ X : M.Domain}

section
variable (Z : M.Models ZF) (hw : M.IsOmega ω) (od : M.IsOrdinal δ) (ot : M.IsOrdinal τ)
local_alias "k" => ZF.modelsKP Z
local_alias "D" => dj_core_model_l Z ω
local_alias "I" => kp_pair_l k
local_alias "J" => kp_pair_l (ZF.modelsKP (dj_core_zf_l Z hw))

/-- 最早遗漏点在 δ 的 K 前驱上、在 κ 上，或者 κ 上关系全部一致。 -/
def Dj_cases_d (μ κ η j A Q U S : M.Domain) : Prop :=
  (∃ v : D.Domain, M.mem v.val κ ∧ D.IsCardinal J v ∧
     D.IsHartogsNumber J ⟨δ, dj_core_ordinal_l Z δ od⟩ v ∧ (μ = v.val ∨ M.mem μ v.val) ∧
     Dj_prior_d k ω v.val A ∧ Dj_fixed_d k ω v.val j A ∧ Dj_miss_order_d k ω v.val η A ∧
     Dj_local_gap_d k ω v.val δ κ τ η j S δ ∧
     ∃ x, Dj_core_d k ω x ∧ M.MemberSubset x v.val ∧ ¬ M.mem x A) ∨
  (D.IsStrongLimitCardinal J ⟨δ, dj_core_ordinal_l Z δ od⟩ ∧
   (∃ d : D.Domain, d.val = κ ∧ D.IsStrongLimitCardinal J d) ∧ Dj_prior_d k ω κ A ∧ Dj_fixed_d k ω κ j A ∧
   ((Dj_missing_d k ω κ Q A ∧
     ∃ v d c : D.Domain, v.val = κ ∧ D.IsHartogsNumber J d v ∧
       D.IsHartogsNumber J c ⟨δ, dj_core_ordinal_l Z δ od⟩ ∧
       Dj_local_gap_d k ω κ δ κ τ η j S d.val ∧ Dj_obstruction_d k ω μ δ κ τ η j S A d.val c.val) ∨
   Dj_agree_d k ω κ Q A ∧ Dj_amen_d k ω κ U ∧
   ∃ d t : D.Domain, d.val = κ ∧ D.IsRegularCardinal J d ∧ D.IsHartogsNumber J t d ∧
     (t.val = η ∧ D.IsHartogsNumber J ⟨τ, dj_core_ordinal_l Z τ ot⟩
       ⟨δ, dj_core_ordinal_l Z δ od⟩ ∧
       ∃ E F : D.Domain, H_d J t E ∧ H_d J ⟨τ, dj_core_ordinal_l Z τ ot⟩ F ∧
         Rd_entry_d E.val F.val j ∧ M.MemberSubset E.val A) ∧
     ((¬ Lr_wide_d ω η ∧ ¬ Lr_wide_d ω τ ∧ ¬ Dj_count_bound_d k ω μ ∧
       Dj_separation_d k ω μ δ ∧
       ∃ a H V F, Dj_break_d k ω κ Q U a H V ∧ Dj_escape_d k ω κ V F ∧
         ((∀ x, M.MemberSubset x κ → Dj_core_d k ω x → Dj_lower_d k x) ∨
          (Dj_last_d k ω κ U a H V ∧
           (∃ i T L N, Dj_fixed_seed_d k ω δ κ j i T ∧
             Dj_region_d k ω η L ∧ Dj_region_d k ω τ N ∧ Rd_entry_d L N j ∧
             Relative.Ja_value_d T η L ∧ Relative.Ja_value_d T τ N) ∧ M.MemberSubset H A ∧
           ∃ d Y W f, Dj_succ_d κ H V d Y W f ∧ Dj_stage_d d Y W ∧ M.mem κ d ∧
             ¬ Dj_iterable_d k d Y W))) ∨
     ((∀ x, Dj_lower_d k x ↔ Dj_core_d k ω x) ∧
       ∃ (a H V : M.Domain) (Y : D.Domain),
       Dj_break_d k ω κ Q U a H V ∧ Dj_cc_d ω κ V ∧ ¬ Dj_core_d k ω V ∧
       H_d J t Y ∧ Dj_cutoff_d k ω κ U V t.val Y.val ∧ M.MemberSubset t.val a ∧
       (∀ p, M.mem p H → (M.MemberSubset p κ ∨ M.MemberSubset p Q) → M.mem p Y.val) ∧
       M.CardinalLessOrEqual I Y.val μ ∧
       ∀ q : D.Domain, M.mem μ q.val → M.IsCardinal I q.val →
         D.IsRegularCardinal J q ∧ D.IsStrongLimitCardinal J q ∧
         (∀ z : D.Domain, D.IsHartogsNumber J z q → ¬ Fc_high_d I μ z.val) ∧
         ∀ L : D.Domain, V_d J q L →
           (∀ {n} (φ : Formula 1 n), φ.FreeClosed → Lr_reflect_d φ L) ∧
           (M.IsRegularCardinal I q.val → ∀ o r A : D.Domain, D.IsOmega o →
             (μ = r.val ∨ M.mem μ r.val) → M.mem r.val q.val → M.IsLimitOrdinal r.val →
             V_d J r A → Dj_shared_bp_d Z hw q L o r A)))))

/-- 同一个反例壳的比较数据。E 是 H(τ) 的原像，暂不要求它充满 H(η)。 -/
structure Dj_reduction_d (μ κ η B j A Q U S P E F : M.Domain) (Φ : List Lr_formula) : Prop
    extends Dj_lift_d k ω μ δ κ τ η B j A Φ where
  basis : Dj_basis_d k ω τ P
  pool : Rd_entry_d S P j
  span : Dj_span_d k ω η S j
  square : M.IsCartesianProduct (kp_pair_l k) Q κ κ
  filter : Ed_filter_d (kp_pair_l k) j κ κ U
  wide : Lr_wide_d ω κ
  targetPart : Dj_region_d k ω τ F
  part : Rd_entry_d E F j
  smallPart : Dj_core_d k ω E
  largePart : Dj_core_d k ω F
  sourceTrans : M.TransitiveSet E
  targetTrans : M.TransitiveSet F
  critical : M.mem κ E
  subPart : M.MemberSubset E A
  partBound : ∀ x, M.mem x E → Dj_hered_d k ω η x
  elementary : Dj_elementary_d k ω E F j
  cases : Dj_cases_d Z hw od ot μ κ η j A Q U S

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
include hw

theoremₛ Dj_failure_d.reduce_l {R} (inf : M.IsInfiniteCardinal I ω μ) (wm : M.mem ω μ)
    (hd : M.IsHartogsNumber I δ μ) (h : Dj_failure_d k ω μ τ X) (no : ¬ Im_measurable_d Z)
    (extra : M.CardinalLessOrEqual I R μ) (Φ : List Lr_formula) :
    ∃ κ η B j A Q U S P E F, Dj_reduction_d Z hw hd.1 h.ordinal μ κ η B j A Q U S P E F Φ ∧
      (∀ y, M.mem y X → ∃ x, Rd_entry_d x y j) ∧
      (∀ y, M.mem y R → ∃ x, Rd_entry_d x y j) := by
  let p : Lr_formula := ⟨3, dj_basis_layers_m .newest (.bound 1) (.bound 2), by simp -implicitDefEqProofs⟩
  let q : Lr_formula := ⟨3, dj_ranked_m .newest (.bound 1) (.bound 2), by simp -implicitDefEqProofs⟩
  let r : Lr_formula := ⟨2, dj_core_m .newest (.bound 1), by simp -implicitDefEqProofs⟩
  let e : Lr_formula := ⟨2, dj_compress_m .newest (.bound 1), by simp -implicitDefEqProofs⟩
  let m : Lr_formula := ⟨3, Relative.ja_value_m .newest (.bound 1) (.bound 2), by simp -implicitDefEqProofs⟩
  obtain_dep ⟨P, basis⟩ := dj_basis_exists_l C hw h.ordinal
  have card := h.cardinal_l Z hw inf.1.1
  let y : D.Domain := ⟨τ, dj_core_ordinal_l Z τ h.ordinal⟩
  obtain_dep ⟨F, hf⟩ := ZF.h_exists_l J W card
  have im := dj_core_inner_l Z ω
  have lim := (KP.kp_limit_image_l l k Subtype.val im.inj im.full (a := y)).mpr (h.limit_l Z hw inf)
  have dt := h.successor_below_l C hw inf hd
  have df : M.mem δ F.val := ZF.h_ordinal_l J W lim hf (α := ⟨δ, dj_core_ordinal_l Z δ hd.1⟩) dt
  obtain_dep ⟨R₂, low₂, add₂, chart⟩ := dj_chart_reserve_l C hw inf hd ⟨δ, df⟩ extra
  obtain_dep ⟨R₁, low₁, incl, reserve⟩ := h.reserve_l C hw inf hd no low₂
  obtain_dep ⟨R₀, low, sub, alt⟩ := dj_seed_reserve_l C hw hd inf low₁
  obtainₛ M₀, add := ⟪R₀ ∪ {P}⟫
  obtain_dep ⟨c, κ, η, σ, B, j, A, Q, U, cd, g, sq, u, cover, hit, sc, wide, kind, cases', next⟩ :=
    h.window_l C hw inf wm hd no (ZF.infinite_insert_l I Z hw inf low add) (p :: q :: r :: e :: m :: Φ)
  obtain_dep ⟨S, sp⟩ := hit P ((add P).mpr (.inr rfl))
  have span := dj_span_l C hw g.toLr_map_d (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    basis (h.limit_l Z hw inf) sp g.image
  have hits y yr := hit y ((add y).mpr (.inl yr))
  have pre y yr := hits y (sub y yr)
  have reach y yr := pre y (incl y yr)
  have keep y yr := reach y (add₂ y yr)
  have choice : (∃ i T, Dj_fixed_seed_d k ω δ κ j i T) ∨ ∃ Y V, Dj_local_stage_d k ω δ Y V := by
    rcases alt with ⟨i, T, id', seed, ir, tr⟩ | stage
    · obtain ⟨ik, tt, fix⟩ := g.toDj_hull_map_d.fixed_seed_l C hw hd id' (hits i ir) seed (hits T tr)
      exact .inl ⟨i, T, ik, seed, tt, fix⟩
    · exact .inr stage
  have read : e ∈ p :: q :: r :: e :: m :: Φ := by simp
  have level : m ∈ p :: q :: r :: e :: m :: Φ := by simp
  have small := g.restrict_l (Ψ := Φ) (fun _ ha => List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)))))
  obtain_dep ⟨E₀, ef₀, ce, sub₀, part⟩ := g.pull_region_l Z hw rfl card hf
  have ke := (g.toLr_map_d.mem_l Z hw g.move ef₀).mpr df
  have tf : M.TransitiveSet F.val := by
    intro x xf y yx
    obtain_dep ⟨T, i, it, tr, xt, size⟩ := (dj_region_l Z hw hf x).mp xf
    exact (dj_region_l Z hw hf y).mpr ⟨T, i, it, tr, tr x xt y yx, size⟩
  have te : M.TransitiveSet E₀ := by
    intro x xe y yx
    have m := g.toLr_map_d
    have xb := g.subLevel x (sub₀ x xe)
    obtain_dep ⟨u, xu⟩ := m.value_l xb
    obtain_dep ⟨v, yv⟩ := m.value_l (g.trans x xb y yx)
    exact (m.mem_l Z hw yv ef₀).mpr (tf u ((m.mem_l Z hw xu ef₀).mp xe)
      v ((m.mem_l Z hw yv xu).mp yx))
  have elem := chart.elementary_l C hw g.toDj_hull_map_d reach ef₀ ⟨κ, ke⟩
  refine ⟨κ, η, B, j, A, Q, U, S, P, E₀, F.val,
    ⟨small, basis, sp, span, sq, u, wide, dj_region_l Z hw hf, ef₀, ce, F.property, te, tf, ke, sub₀, part, elem, ?_⟩, cover, keep⟩
  have wk := g.limit.1.transitive μ g.lower ω wm
  unfold Dj_cases_d
  rcases kind with ⟨v, vk, cv, nv⟩ | gap
  · obtain ⟨mv, prior, miss⟩ := g.predecessor_l C hw hd no wm inf.1 vk cv nv
    have fix := g.fixed_low_l Z hw hd rfl card (g.limit.1.transitive _ vk) prior cv
    have ve := g.height.transitive κ g.above _ vk
    have wv : M.mem ω v.val := mv.elim (fun eq => eq ▸ wm)
      (fun lt => (g.limit.1.mem vk).transitive μ lt ω wm)
    obtainₛ W, prod := ⟪v.val ×ₖ v.val⟫
    obtain_dep ⟨x, cx, xv, out⟩ := miss
    have local' := g.local_gap_l C hw level hd rfl card wv cv nv ve g.upper fix choice basis sp span read prod
      ⟨x, cx, .inl xv, out⟩
    exact .inl ⟨v, vk, cv, nv, mv, prior, fix, g.miss_order_l Z hw hd rfl card vk nv, local', x, cx, xv, out⟩
  obtain ⟨ld, lk, prior⟩ := g.limit_case_l C hw hd no wk gap
  have fix := g.fixed_low_l Z hw hd rfl card (fun _ h => h) prior lk.1
  refine .inr ⟨ld, ⟨_, rfl, lk⟩, prior, fix, ?_⟩
  by_cases missing : Dj_missing_d k ω κ Q A
  · let v : D.Domain := ⟨κ, dj_core_ordinal_l Z κ g.limit.1⟩
    obtain_dep ⟨d, nv⟩ := ZF.exists_hartogsNumber W J v
    have kd := (nv.2 v lk.1.1).mpr (ZF.exists_inclusionInjection W J (fun _ p => p))
    have local' := g.local_gap_l C hw level hd rfl card wk lk.1 nv g.above kd fix choice basis sp span read sq missing
    exact .inl ⟨missing, v, d, c, rfl, nv, cd, local',
      g.missing_l C hw h inf wm hd cd read lk.1 nv fix basis sp span sq missing⟩
  have agree : Dj_agree_d k ω κ Q A := fun p cp loc =>
    Classical.byContradiction fun miss => missing ⟨p, cp, loc, miss⟩
  have amen := g.amen_l Z hw u sq agree
  have reg := g.regular_l Z hw sq agree
  obtain_dep ⟨t, r, ts, rk, nr⟩ := next agree
  let d : D.Domain := ⟨κ, dj_core_ordinal_l Z κ g.limit.1⟩
  have eq : r = d := Subtype.ext rk
  have n : D.IsHartogsNumber J t d := eq ▸ nr
  refine .inr ⟨agree, amen, d, t, rfl, reg, n, ?_⟩
  obtain_dep ⟨E, he⟩ := ZF.h_exists_l J W (n.isCardinal W J)
  have at_top (ct : c.val = τ) (se : σ = η) :
      t.val = η ∧ D.IsHartogsNumber J y ⟨δ, dj_core_ordinal_l Z δ hd.1⟩ ∧
        ∃ E F : D.Domain, H_d J t E ∧ H_d J y F ∧ Rd_entry_d E.val F.val j ∧ M.MemberSubset E.val A :=
    ⟨ts.trans se, (show c = y from Subtype.ext ct) ▸ cd, E, F, he, hf,
      g.successor_region_l Z hw rfl card (ts.trans se) rfl n sq agree hf he⟩
  obtain_dep ⟨a, H, V, br⟩ := g.break_l C hw inf u sq agree no
  have vu : M.MemberSubset V U := fun x hx => (br.cut.1 x hx).2
  have known x hx := br.old x (br.cut.1 x hx).1 (.inl (br.stage.ultra.base.bounds x hx))
  have cc_of_wide (ws : Lr_wide_d ω σ) :=
    g.trace_cc_l C hw u sq agree no wk wide n (ts.symm ▸ ws) vu known
  by_cases cc : Dj_cc_d ω κ V
  · obtain_dep ⟨b, Y, ba, cut, all⟩ := br.cutoff_l C hw wk sq (fun x hx => ((u x).mp hx).1) amen cc
    have ht := cut.height_l C hw wk reg.isCardinal n
    have eqY := cut.hereditary_l C hw wk reg.isCardinal n he
    have miss : ¬ Dj_core_d k ω V := fun cv =>
      br.outside_l C hw wk (fun x hx => ((u x).mp hx).1) cv
        (fun x hx => (br.cut.1 x hx).2) (fun _ hx => hx)
    subst b Y
    have km := (hd.2 κ g.limit.1).mp g.upper
    have m := g.toLr_map_d
    have tb : M.mem t.val B := ts.symm ▸ m.src_l sc
    obtainₛ _, inc := ⟪t.val ↪ B⟫ using I via (m.trans t.val tb)
    obtain_dep ⟨_, size⟩ := g.size
    have bm := ZF.exists_compositionInjection Z I inc size
    have st := cut.iterable.stage_l Z
    have ym := ja_cardinal_bound_l C hw inf st.ordinal km st.ultra.base.bounds cut.limit.1 (cut.level_l C) bm
    have pred := fun x hx => ((u x).mp hx).1
    have all_card (q : D.Domain) (mq : M.mem μ q.val) (cq : M.IsCardinal I q.val) :=
      br.cardinal_l C hw wk reg.isCardinal sq pred cut cc inf.1.1 ym mq (cq.1.transitive μ mq ω wm) cq
    have md := (hd.2 μ inf.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ p => p))
    have low := (all_card ⟨δ, dj_core_ordinal_l Z δ hd.1⟩ md (hd.isCardinal Z I)).2.2.1 c cd
    obtain ⟨ct, se⟩ := cases'.resolve_right (fun r => low r.2.2.2)
    refine ⟨at_top ct se, .inr ⟨br.universe_l C hw wk reg.isCardinal sq pred cut cc,
      a, H, V, E, br, cc, miss, he, cut, ba, all, ym, ?_⟩⟩
    intro q mq cq
    obtain_dep ⟨rq, strong, cof, _, _, it⟩ := all_card q mq cq
    refine ⟨rq, strong, cof, fun L vl => ⟨fun φ cl =>
      br.reflect_l C hw wk reg.isCardinal sq pred cut cc it vl φ cl, ?_⟩⟩
    intro regular o r A ho mr rv lr ar
    exact br.blueprint_l C hw wk reg.isCardinal sq pred cut cc wm ym regular ho vl mr rv lr ar
  · have thin : ¬ Lr_wide_d ω σ := fun ws => cc (cc_of_wide ws)
    obtain ⟨ct, se⟩ := cases'.resolve_right (fun r => thin r.2.2.1)
    have top := at_top ct se
    have narrow : ¬ Lr_wide_d ω η := se ▸ thin
    have nt : ¬ Lr_wide_d ω τ := fun big => narrow (g.wide_l Z hw (h.cofinal_l Z hw inf) cover big)
    have sep := (reserve ld top.2.1).resolve_right (fun r => cc
      (r.cc_l Z hw g pre wide u vu
        (fun x hx => agree x (known x hx) (.inl (br.stage.ultra.base.bounds x hx)))))
    have unclosed := sep.unclosed_l C hd (ZFC.hartogs_regular_l I C hw inf hd) inf.1.1
    obtain_dep ⟨f, esc⟩ := g.escape_l Z hw u sq agree wide vu cc
    refine ⟨top, .inl ⟨narrow, nt, unclosed, sep, a, H, V, f, br, esc, ?_⟩⟩
    rcases br.last_or_lower_l C hw inf g u sq agree wide wk with last | all
    · obtain_dep ⟨x, _, xv, out, _⟩ := last.2.2.1
      obtain_dep ⟨i, T, fixed⟩ := (g.lower_or_seed_l C hw hd wk sq choice).resolve_left (fun low =>
        out (low x (br.stage.ultra.base.bounds x xv) (known x xv)))
      have ef := (g.successor_region_l Z hw rfl card top.1 rfl n sq agree hf he).1
      have layers := g.seed_transfer_l C hw hd wk (n.isCardinal W J) top.1 he ef level fixed
      have left : Dj_region_d k ω η E.val := top.1 ▸ dj_region_l Z hw he
      exact .inr ⟨last, ⟨i, T, E.val, F.val, fixed, left, dj_region_l Z hw hf, ef, layers⟩,
        last.successor_l Z hw rfl card g u sq agree br⟩
    · exact .inl all

end YesMetaZFC.SetTheory.InnerModel

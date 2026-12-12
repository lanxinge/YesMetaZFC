import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreGenerators
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerRank
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalNameRange
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedFinite
import YesMetaZFC.SetTheory.Collapse.EmbeddingFixed

/-! # 低部与生成鼠模型的凝聚

把层内对象的有限序数名字加入规范壳。坍塌后得到实际可迭代的生成鼠模型，
而低序数与由它们枚举的传递集合在坍塌中逐点固定。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 凝聚图的像包含指定对象，同时逐点固定给定低序数及以下的序数。 -/
theorem Dj_iterable_d.name_core_l (Z : M.Models ZF) {ω D X U γ x : M.Domain}
    (hw : M.IsOmega ω) (it : Dj_iterable_d (ZF.modelsKP Z) D X U)
    (hγ : M.mem γ D) (hx : M.mem x X) :
    let k := ZF.modelsKP Z
    let I := kp_pair_l k
    ∃ d Y V j c A R e S, Dj_mouse1_d k ω d Y V ∧ M.mem γ d ∧
      (∃ ρ p, M.SuccessorOf ρ γ ∧ Dj_gen1_d k ω d Y V ρ p) ∧
      ∃ sx : Dj_stage_model_d I X U c A R, ∃ sy : Dj_stage_model_d I Y V e V S,
        Spred_s1map_d I e S c R j sy.2.1 sx.2.1 ∧ (∃ y, Rd_entry_d y x j) ∧
        ∀ a, M.mem a γ ∨ a = γ → Rd_entry_d a a j := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  have st := it.stage_l Z
  obtain_dep ⟨a, oa, lev⟩ := st.level
  obtain_dep ⟨c, A, R, sx⟩ := dj_stage_model_exists_l Z st
  have hX := ja_value_trace_l K oa lev sx.1
  obtain_dep ⟨p, pX, fin, ord, T, tX, W, wX, name⟩ := ra_si_name_cover_l Z hw oa hX hx
  obtain_dep ⟨d, Y, V, j, ρ, u, e, S, suc, m, gen, sy, f, dd, up, fixed⟩ :=
    it.mouse_core_l Z hw st sx hγ pX fin ord
  obtain_dep ⟨b, ob, levY⟩ := (dj_stage0_iff_l.mp m.1).level
  have hY := ja_value_trace_l K ob levY sy.1
  have src := f.s0_l I
  have tx := ja_value_trans_l K hY
  have ty := ja_value_trans_l K hX
  obtain_dep ⟨ω', hw', nat⟩ := KPi.exists_omega_l K
  have nt : M.MemberSubset ω Y := fun n hn =>
    ja_natural_mem_l Z hY (src.inject.1.input_mem_of_pairMember up) ((nat n).mp (hw.eq_l Z.1 hw' ▸ hn))
  obtain ⟨_, mem⟩ := src.finite_image_l Z hw sy.2 sx.2 tx ty (ja_value_closed_l K ob hY).1 nt up gen.2.1
  have pre := ra_si_name_range_l I Z hw ob oa hY hX ⟨e, S, c, R, sy.2, sx.2, f⟩ tX wX name fin
    (fun a ha => ((mem a).mp ha).imp fun _ h => h.2)
  have fix a (h : M.mem a γ ∨ a = γ) :=
    fixed a ((suc a).mpr (h.elim Or.inl (fun eq => .inr (eq ▸ fun _ => Iff.rfl))))
  have gd := (src.mem_l k sy.2 sx.2 (fix γ (.inr rfl)) dd).mpr hγ
  exact ⟨d, Y, V, j, c, A, R, e, S, m, gd, ⟨ρ, u, suc, gen⟩, sx, sy, f, pre, fix⟩

theorem Dj_iterable_d.ordinal_subset_mouse_l (Z : M.Models ZF) {ω D X U γ x : M.Domain}
    (hw : M.IsOmega ω) (it : Dj_iterable_d (ZF.modelsKP Z) D X U)
    (hγ : M.mem γ D) (hx : M.mem x X) (sub : M.MemberSubset x γ) :
    ∃ d Y V, Dj_mouse1_d (ZF.modelsKP Z) ω d Y V ∧ M.mem γ d ∧ M.mem x Y ∧
      ∃ ρ p, M.SuccessorOf ρ γ ∧ Dj_gen1_d (ZF.modelsKP Z) ω d Y V ρ p := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨d, Y, V, j, c, A, R, e, S, m, gd, gen, sx, sy, f, ⟨y, yx⟩, fix⟩ := it.name_core_l Z hw hγ hx
  obtain_dep ⟨_, _, hX⟩ := (it.stage_l Z).level
  obtain_dep ⟨_, _, hY⟩ := (dj_stage0_iff_l.mp m.1).level
  have g := f.s0_l I
  have sy' := (g.subset_l I k sy.2 sx.2 (ja_value_trans_l K hY) (ja_value_trans_l K hX) yx (fix γ (.inr rfl))).mpr sub
  have eq := Z.1.eq_of_same_members y x fun a =>
    ⟨fun ha => (g.mem_l k sy.2 sx.2 (fix a (.inl (sy' a ha))) yx).mp ha,
      fun ha => (g.mem_l k sy.2 sx.2 (fix a (.inl (sub a ha))) yx).mpr ha⟩
  exact ⟨d, Y, V, m, gd, eq ▸ f.inject.1.input_mem_of_pairMember yx, gen⟩

/-- 在任意给定序数界以下，生成鼠模型的低部已经覆盖全部可迭代前鼠模型的低部。 -/
theorem dj_lower_ordinal_subset_iff_l (Z : M.Models ZF) {ω γ x : M.Domain}
    (hw : M.IsOmega ω) (oγ : M.IsOrdinal γ) (sub : M.MemberSubset x γ) :
    Dj_lower_d (ZF.modelsKP Z) x ↔ L_d x ∨ ∃ d Y V,
      Dj_mouse1_d (ZF.modelsKP Z) ω d Y V ∧ M.mem γ d ∧ M.mem x Y := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  constructor
  · rintro (hL | ⟨D, X, U, H, it, rank, xX, xH⟩)
    · exact .inl hL
    · obtain_dep ⟨δ, Y, V, _, _, gt, _, t, _, _⟩ := dj_compare_l Z oγ it it
      have xY := (t.low_rank_l Z (.inr rfl) rank x xH).mp xX
      obtain_dep ⟨d, B, W, m, l, h, _⟩ := (t.iterable_l Z it).ordinal_subset_mouse_l Z hw gt xY sub
      exact .inr ⟨d, B, W, m, l, h⟩
  · rintro (hL | ⟨d, Y, V, m, lt, xY⟩)
    · exact .inl hL
    · have st := (dj_stage0_iff_l.mp m.1)
      obtain_dep ⟨H, hH⟩ := ZF.v_exists_l I Z st.ordinal
      obtain_dep ⟨S, hS⟩ := ZF.v_exists_l I Z oγ
      exact .inr ⟨d, Y, V, H, m.2.1, hH, xY,
        (ZF.v_unfold_l I Z hH x).mpr ⟨γ, S, lt, hS, fun z hz => ZF.v_ordinal_mem_l I Z hS (sub z hz)⟩⟩

theorem dj_lower_ordinal_subset_construct_l (Z : M.Models ZF) {ω γ x : M.Domain}
    (hw : M.IsOmega ω) (oγ : M.IsOrdinal γ) (sub : M.MemberSubset x γ)
    (hx : Dj_lower_d (ZF.modelsKP Z) x) : Dj_constructible_d (ZF.modelsKP Z) ω x := by
  let k := ZF.modelsKP Z
  rcases (dj_lower_ordinal_subset_iff_l Z hw oγ sub).mp hx with hL | ⟨d, B, W, m, _, xB⟩
  · exact .inl hL
  · obtain_dep ⟨s, code⟩ := pc_triple_exists_l k d B W
    exact .inr ⟨s, ⟨d, B, W, code, m⟩,
      (Dj_mouse_construct_d.coordinates_l Z code).2.1.transitive_l Z xB⟩

/-- 原层中已有的短序数枚举，使其传递值域整个进入同一个生成鼠模型。 -/
theorem Dj_iterable_d.enumerated_mouse_l (Z : M.Models ZF) {ω D X U γ T h : M.Domain}
    (hw : M.IsOmega ω) (it : Dj_iterable_d (ZF.modelsKP Z) D X U)
    (hγ : M.mem γ D) (hX : M.mem h X) (tr : M.TransitiveSet T) (fn : Fn0_d γ T h)
    (ran : Rd_fun_d .range h h h T) :
    ∃ d Y V, Dj_mouse1_d (ZF.modelsKP Z) ω d Y V ∧ M.mem γ d ∧ M.MemberSubset T Y := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨d, Y, V, j, c, A, R, e, S, m, gd, _, sx, sy, f, ⟨g, gh⟩, fix⟩ := it.name_core_l Z hw hγ hX
  obtain_dep ⟨_, _, levX⟩ := (it.stage_l Z).level
  obtain_dep ⟨b, ob, levY⟩ := (dj_stage0_iff_l.mp m.1).level
  have tx := ja_value_trans_l K levX
  have ty := ja_value_trans_l K levY
  have s := f.s0_l I
  have gY := s.inject.1.input_mem_of_pairMember gh
  obtain_dep ⟨B, bY, gB⟩ := (ja_value_closed_l K ob levY).1.exists_l k .range gY gY gY
  obtain_dep ⟨C, _, bc⟩ := s.inject.1.2.2 B bY
  have hC := (s.rud_l I k sy.2 sx.2 ty tx .range gh gh gh bc).mp gB
  have eq : C = T := Z.1.eq_of_same_members C T fun x => (hC x).trans (ran x).symm
  subst C
  let ρ (a b e : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => e)), fun _ => a⟩
  let φ := fn0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
  have sat a b e : Formula.satisfies (ρ a b e) φ ↔ Fn0_d a b e := fn0_sat_l k.1 ..
  have graph := s.base_l I k sy.2 sx.2 ty tx (p := φ) (fn0_delta_l ..)
    (fn0_m_freeClosed _ _ _ rfl rfl rfl) (ρ γ B g) (ρ γ T h)
    (Fin.cases (fix γ (.inr rfl)) (Fin.cases bc (fun _ => gh)))
  have fn' := (sat γ B g).mp (graph.mpr ((sat γ T h).mpr fn))
  have cover x (hx : M.mem x T) : ∃ y, Rd_entry_d y x j := by
    obtain_dep ⟨i, ix⟩ := (ran x).mp hx
    have hi := (fn.bound_l ix).1
    obtain_dep ⟨y, hy, iy⟩ := fn'.2.1 i hi
    obtain_dep ⟨z, _, yz⟩ := s.inject.1.2.2 y (ty B bY y hy)
    have iz := (s.entry_l k sy.2 sx.2 ty tx (fix i (.inl hi)) yz gh).mp iy
    have ex := fn.2.2 i hi z (fn.bound_l iz).2 x hx iz ix
    exact ⟨y, ex ▸ yz⟩
  have fixed := mem_embedding_fixed_l Z ty s.inject (fun _ _ _ _ xy uv => s.mem_l k sy.2 sx.2 xy uv) tr cover
  exact ⟨d, Y, V, m, gd, fixed.1⟩

end YesMetaZFC.SetTheory.InnerModel

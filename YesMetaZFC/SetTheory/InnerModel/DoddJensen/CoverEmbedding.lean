import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreRegion
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPrior
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.GapHull

/-! # 从最小覆盖反例取得逆坍塌图

取一个包含 τ 的 K 秩切片，整个原像也是 K 的一个传递集合。若 η 被送到 τ，
图在每个 β<η 上的值域有小覆盖，恰在 η 上首次失去这一性质。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A T X : M.Domain}
  {Φ : List Lr_formula} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (l : M.Models KP) in
set_predicate Dj_hit_d / dj_hit_m (ω μ j a) in M using l, l.1, (kp_pair_l l) :=
  ⟪∃ Y, Dj_core_d(ω,Y) ∧ Formula.satisfies_cardinalLessOrEqual_iff(Y,μ) ∧
    ∀ x ∈ a, ∀ y, rd_entry0_sat_l(x,y,j) → y ∈ Y⟫

structure Dj_lift_d (k : M.Models KP) (ω μ δ κ τ η B j A : M.Domain) (Φ : List Lr_formula) :
    Prop extends Dj_hull_map_d k ω μ δ κ B j Φ where
  level : Dj_core_d k ω A
  transLevel : M.TransitiveSet A
  subLevel : M.MemberSubset A B
  target : ∀ x y, M.mem x A → Rd_entry_d x y j → Dj_core_d k ω y
  height : M.IsOrdinal η
  index : M.mem η A
  above : M.mem κ η
  image : Rd_entry_d η τ j
  small : ∀ a, M.mem a η → Dj_hit_d k ω μ j a
  large : ¬ Dj_hit_d k ω μ j η
  region : ∃ S H, Rd_entry_d S H j ∧ Dj_core_d k ω H ∧ Dj_region_d k ω τ H
  slice : ∃ T V, Rd_entry_d A T j ∧ V_d (kp_pair_l k) τ V ∧ M.IsLimitOrdinal τ ∧ M.mem δ τ ∧
    ∀ x, M.mem x V → (M.mem x T ↔ Dj_core_d k ω x)

theoremₛ Dj_failure_d.range_l (hw : M.IsOmega ω) (h : Dj_failure_d k ω μ τ X)
    (g : Dj_hull_map_d k ω μ δ κ B j Φ) (et : Rd_entry_d η τ j)
    (om : M.IsOrdinal μ) (cover : ∀ y, M.mem y X → ∃ x, Rd_entry_d x y j) :
    (∀ a, M.mem a η → Dj_hit_d k ω μ j a) ∧ ¬ Dj_hit_d k ω μ j η := by
  have m := g.toLr_map_d
  have eb := m.src_l et
  constructor
  · intro a ae
    have ab := m.trans η eb a ae
    obtain_dep ⟨b, mv⟩ := m.value_l ab
    have bt := (m.mem_l Z hw mv et).mp ae
    obtain_dep ⟨_, _, _, _, _, _, _, _, map, _⟩ := m.graph
    obtainₛ f, part := ⟪j ↾ a⟫ using I
    have fn := part.isSetFunctionFromTo map.1.1 (m.trans a ab)
    obtainₛ R, ran := ⟪ranₛ(f)⟫
    have read y : M.mem y R ↔ ∃ x, M.mem x a ∧ Rd_entry_d x y j :=
      (ran y).trans (exists_congr fun x => part.2 x y)
    have rb : M.MemberSubset R b := by
      intro y hy
      balance [Iff.mp, m.mem_l] via [(read y).mp hy]
    have funR : M.IsSetFunctionFromTo I f a R :=
      ⟨fn.1, fn.2.1, fun x hx => ((fn.2.1 x).mp hx).imp fun y h => ⟨(ran y).mpr ⟨x, h⟩, h⟩⟩
    obtainₛ _, inc := ⟪a ↪ B⟫ using I via (m.trans a ab)
    obtain_dep ⟨_, inj⟩ := g.size
    have size := ZF.ordinal_image_bound_l I Z om (ZF.exists_compositionInjection Z I inc inj) funR
      (fun y hy => ((ran y).mp hy).imp fun x r => ⟨fn.input_mem_of_pairMember r, r⟩)
    obtain_dep ⟨Y, hy, ry, low⟩ := h.prior b bt R rb size
    exact ⟨Y, hy, low, fun x hx y xy => ry y ((read y).mpr ⟨x, hx, xy⟩)⟩
  · rintro ⟨Y, hy, size, inc⟩
    apply h.bad
    refine ⟨Y, hy, ?_, size⟩
    intro y yx
    obtain_dep ⟨x, xy⟩ := cover y yx
    exact inc x ((m.mem_l Z hw xy et).mpr (h.sub y yx)) y xy

theoremₛ Dj_failure_d.hull_l (C : M.Models ZFC) {E} (hw)
    (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω μ)
    (hd : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ μ)
    (h : Dj_failure_d (ZF.modelsKP (ZFC.models_zf_l C)) ω μ τ X)
    (extra : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) E μ) (Φ : List Lr_formula) :
    let k := ZF.modelsKP (ZFC.models_zf_l C)
    ∃ κ η B j A, Dj_lift_d k ω μ δ κ τ η B j A Φ ∧
      (M.mem ω μ → M.IsRegularCardinal (kp_pair_l k) μ → Dj_prepared_d k ω μ B j) ∧
      (∀ y, M.mem y X → ∃ x, Rd_entry_d x y j) ∧ ∀ y, M.mem y E → ∃ x, Rd_entry_d x y j := by
  let z := ZFC.models_zf_l C
  let l := ZF.modelsKP z
  let J := kp_pair_l l
  obtain_dep ⟨r, or', sr⟩ := KP.ordinal_successor_l l h.ordinal
  obtain_dep ⟨P, rank'⟩ := ZF.v_exists_l J z h.ordinal
  obtain_dep ⟨V, rank⟩ := ZF.v_exists_l J z or'
  have tv := ZF.v_ordinal_mem_l J z rank sr.predecessor_mem
  have big := ZF.v_mono_l J z rank' rank (or'.transitive _ sr.predecessor_mem)
  obtain_dep ⟨T, ht, read⟩ := dj_core_rank_l z hw rank
  have slice x xp := (read x).trans (and_iff_right (big x xp))
  have tt := (read τ).mpr ⟨tv, dj_core_ordinal_l z τ h.ordinal⟩
  have tr : M.TransitiveSet T := by
    intro a ha b hb
    obtain ⟨av, ac⟩ := (read a).mp ha
    exact (read b).mpr ⟨by balance [v_transitive_l] , ac.transitive_l z hb⟩
  obtainₛ F, merge := ⟪X ∪ E⟫
  have fm := ZF.infinite_union_two_l J z hw inf h.size extra merge
  obtain_dep ⟨H, ch, hh⟩ := dj_region_exists_l z hw (h.cardinal_l z hw inf.1.1)
  obtainₛ M₀, add₀ := ⟪F ∪ {H}⟫
  have sm := ZF.infinite_insert_l J z hw inf fm add₀
  obtainₛ Y, add := ⟪M₀ ∪ {T}⟫
  obtainₛ W, add' := ⟪Y ∪ {τ}⟫
  have size := ZF.infinite_insert_l J z hw inf (ZF.infinite_insert_l J z hw inf sm add) add'
  obtain_dep ⟨B,j,κ,g,prepared,hit⟩ := dj_cover_hull_l C hw inf hd size Φ
  have m := g.toLr_map_d
  obtain_dep ⟨η, et⟩ := hit τ ((add' τ).mpr (.inr rfl))
  obtain_dep ⟨A, at'⟩ := hit T ((add' T).mpr (.inl ((add T).mpr (.inr rfl))))
  have part y (ym : M.mem y M₀) := hit y ((add' y).mpr (.inl ((add y).mpr (.inl ym))))
  obtain_dep ⟨S, sh⟩ := part H ((add₀ H).mpr (.inr rfl))
  have both y (yf : M.mem y F) := part y ((add₀ y).mpr (.inl yf))
  have cover y (yx : M.mem y X) := both y ((merge y).mpr (.inl yx))
  have incl := m.trans A (m.src_l at')
  have ta : M.TransitiveSet A := by
    intro a aa b ba
    obtain_dep ⟨x, ax⟩ := m.value_l (incl a aa)
    obtain_dep ⟨y, by'⟩ := m.value_l (m.trans a (incl a aa) b ba)
    balance [Iff.mpr, m.mem_l, (tr x ((m.mem_l z hw ax at').mp aa) y ((m.mem_l z hw by' ax).mp ba))]
  have oe := (m.limit_l z hw et).mpr (h.limit_l z hw inf)
  have low := h.range_l z hw g et inf.1.1 cover
  refine ⟨κ, η, B, j, A, ⟨g, g.pull A T at' ht, ta, incl, ?_, oe.1, (m.mem_l z hw et at').mpr tt,
    by balance [Iff.mpr, m.mem_l, g.move, h.successor_below_l] , et, low.1, low.2, ⟨S, H, sh, ch, hh⟩, T, P, at', rank', h.limit_l z hw inf,
    h.successor_below_l C hw inf hd, slice⟩, prepared, cover,
    fun y ye => both y ((merge y).mpr (.inr ye))⟩
  exact fun x y xa xy => ht.transitive_l z ((m.mem_l z hw xy at').mp xa)

end YesMetaZFC.SetTheory.InnerModel

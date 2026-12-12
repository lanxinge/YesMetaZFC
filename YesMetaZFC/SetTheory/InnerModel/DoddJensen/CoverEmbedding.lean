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

theorem Dj_failure_d.range_l (hw : M.IsOmega ω) (h : Dj_failure_d k ω μ τ X)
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
    obtain_dep ⟨f, part⟩ := ZF.exists_restriction Z I j a
    have fn := part.isSetFunctionFromTo map.1.1 (m.trans a ab)
    obtain_dep ⟨R, ran⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
    have read y : M.mem y R ↔ ∃ x, M.mem x a ∧ Rd_entry_d x y j :=
      (ran y).trans (exists_congr fun x => part.2 x y)
    have rb : M.MemberSubset R b := by
      intro y hy
      obtain_dep ⟨x, xa, xy⟩ := (read y).mp hy
      exact (m.mem_l Z hw xy mv).mp xa
    have funR : M.IsSetFunctionFromTo I f a R :=
      ⟨fn.1, fn.2.1, fun x hx => ((fn.2.1 x).mp hx).imp fun y h => ⟨(ran y).mpr ⟨x, h⟩, h⟩⟩
    obtain_dep ⟨_, inc⟩ := ZF.exists_inclusionInjection Z I (m.trans a ab)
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

theorem Dj_failure_d.hull_l (C : M.Models ZFC) {E : M.Domain} (hw : M.IsOmega ω)
    (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω μ)
    (hd : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ μ)
    (h : Dj_failure_d (ZF.modelsKP (ZFC.models_zf_l C)) ω μ τ X)
    (extra : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) E μ) (Φ : List Lr_formula) :
    let k := ZF.modelsKP (ZFC.models_zf_l C)
    ∃ κ η B j A, Dj_lift_d k ω μ δ κ τ η B j A Φ ∧
      (∀ y, M.mem y X → ∃ x, Rd_entry_d x y j) ∧ ∀ y, M.mem y E → ∃ x, Rd_entry_d x y j := by
  let z := ZFC.models_zf_l C
  let l := ZF.modelsKP z
  let J := kp_pair_l l
  obtain_dep ⟨r, V, rank, tv⟩ := ZF.v_cover_l J z τ
  obtain_dep ⟨T, ht, read⟩ := dj_core_rank_l z hw rank
  have tt := (read τ).mpr ⟨tv, dj_core_ordinal_l z τ h.ordinal⟩
  have tr : M.TransitiveSet T := by
    intro a ha b hb
    obtain ⟨av, ac⟩ := (read a).mp ha
    exact (read b).mpr ⟨v_transitive_l J rank a av b hb, ac.transitive_l z hb⟩
  obtain_dep ⟨F, merge⟩ := KP.exists_unionOfTwo l X E
  have fm := ZF.infinite_union_two_l J z hw inf h.size extra merge
  obtain_dep ⟨Y, add⟩ := KP.exists_insert l F T
  obtain_dep ⟨W, add'⟩ := KP.exists_insert l Y τ
  have size := ZF.infinite_insert_l J z hw inf (ZF.infinite_insert_l J z hw inf fm add) add'
  obtain_dep ⟨B, j, κ, g, hit⟩ := dj_cover_hull_l C hw inf hd size Φ
  have m := g.toLr_map_d
  obtain_dep ⟨η, et⟩ := hit τ ((add' τ).mpr (.inr rfl))
  obtain_dep ⟨A, at'⟩ := hit T ((add' T).mpr (.inl ((add T).mpr (.inr rfl))))
  have both y (yf : M.mem y F) := hit y ((add' y).mpr (.inl ((add y).mpr (.inl yf))))
  have cover y (yx : M.mem y X) := both y ((merge y).mpr (.inl yx))
  have incl := m.trans A (m.src_l at')
  have ta : M.TransitiveSet A := by
    intro a aa b ba
    obtain_dep ⟨x, ax⟩ := m.value_l (incl a aa)
    obtain_dep ⟨y, by'⟩ := m.value_l (m.trans a (incl a aa) b ba)
    exact (m.mem_l z hw by' at').mpr (tr x ((m.mem_l z hw ax at').mp aa) y ((m.mem_l z hw by' ax).mp ba))
  have oe := (m.limit_l z hw et).mpr (h.limit_l z hw inf)
  have low := h.range_l z hw g et inf.1.1 cover
  refine ⟨κ, η, B, j, A, ⟨g, g.pull A T at' ht, ta, incl, ?_, oe.1, (m.mem_l z hw et at').mpr tt,
    (m.mem_l z hw g.move et).mpr (h.successor_below_l C hw inf hd), et, low.1, low.2⟩, cover,
    fun y ye => both y ((merge y).mpr (.inr ye))⟩
  exact fun x y xa xy => ht.transitive_l z ((m.mem_l z hw xy at').mp xa)

end YesMetaZFC.SetTheory.InnerModel

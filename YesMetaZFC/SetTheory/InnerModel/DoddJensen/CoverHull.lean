import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CorePullback
import YesMetaZFC.Model.SetTheory.LevyReflection.Critical

/-! # 覆盖问题中的小壳和临界点

对任意大小不超过 μ 的待覆盖集合，同时固定 μ 以下的序数，把指定的
核心模型幂集放入初等壳，并保留所有 K 集合原像的正确性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ B j X S : M.Domain}

variable (k : M.Models KP) in
set_predicate Dj_power_d / dj_power_m (ω δ P) in M using k :=
  ⟪∀ x, x ∈ P ↔ x ⊆ δ ∧ Dj_core_d(ω,x)⟫

theoremₛ dj_core_power_l (Z : M.Models ZF) {a} (hw : M.IsOmega ω) (ha : Dj_core_d (ZF.modelsKP Z) ω a) :
    ∃ P, Dj_core_d (ZF.modelsKP Z) ω P ∧ Dj_power_d (ZF.modelsKP Z) ω a P := by
  let D := dj_core_model_l Z ω
  let d : D.Domain := ⟨a, ha⟩
  obtainₛ P, pow := ⟪𝒫(d)⟫ via (dj_core_zf_l Z hw)
  refine ⟨P.val, P.property, fun x => ⟨?_, ?_⟩⟩
  · intro xp
    obtain_dep ⟨u, up, rfl⟩ := (dj_core_full_l Z P x).mp xp
    exact ⟨fun y hy => ((pow u).mp up) ⟨y, u.property.transitive_l Z hy⟩ hy, u.property⟩
  · rintro ⟨sub, hx⟩
    exact (pow ⟨x, hx⟩).mpr (fun y hy => sub y.val hy)

structure Dj_hull_map_d (k : M.Models KP) (ω μ δ κ B j : M.Domain) (Φ : List Lr_formula)
    : Prop extends Lr_map_d k ω B j Φ where
  pull : Dj_pull_d k ω j
  pullSize : Dj_pull_size_d k ω j
  trace : Lr_trace_d k ω μ j
  size : M.CardinalLessOrEqual (kp_pair_l k) B μ
  limit : M.IsLimitOrdinal κ
  lower : M.mem μ κ
  upper : M.mem κ δ
  move : Rd_entry_d κ δ j
  fixed : ∀ i, M.mem i κ → Rd_entry_d i i j
  number : ∀ {x y a b}, Rd_entry_d x y j → Rd_entry_d a b j →
    M.CardinalLessOrEqual (kp_pair_l k) y b → ∃ f, M.mem f B ∧ M.IsSetInjectionFromTo (kp_pair_l k) f x a
  capture : ∀ {x y}, Rd_entry_d x y j → M.CardinalLessOrEqual (kp_pair_l k) y μ →
    ∀ z, M.mem z y → ∃ u, M.mem u x ∧ Rd_entry_d u z j
  below : ∀ {a b x y}, Rd_entry_d a b j → Rd_entry_d x y j → (∃ i, M.mem i b ∧ Dj_small_d k ω i y) →
    ∃ i, M.mem i a ∧ Dj_small_d k ω i x

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (p : M.Models KP) in
private set_predicate Dj_below_d / dj_below_m (ω δ P) in M using p, p.1, (kp_pair_l p) :=
  ⟪∃ i ∈ δ, dj_core_small_sat_l(ω,i,P)⟫

private theoremₛ dj_below_l {Φ} (hw)
    (h : Lr_map_d k ω B j Φ) (pull : Dj_pull_size_d k ω j) (mv : Rd_entry_d κ δ j)
    (mem : (⟨3, dj_below_m .newest (.bound 1) (.bound 2), by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
    (test : (⟨3, dj_core_small_m .newest (.bound 1) (.bound 2), by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
    {x y} (xy : Rd_entry_d x y j) (low : Dj_below_d k ω δ y) : Dj_below_d k ω κ x := by
  let N := rt_model_l B h.ne_l
  let l := (KPi.models_iff_l.mp h.native).1
  let w : N.Domain := ⟨ω, h.omega⟩
  let r : N.Domain := ⟨κ, h.src_l mv⟩
  let a : N.Domain := ⟨x, h.src_l xy⟩
  let ρ (d : N.Domain) : Env N 3 := ⟨Fin.cases w (Fin.cases d (fun _ => a)), fun _ => w⟩
  let η (d : M.Domain) : Env M 3 := ⟨Fin.cases ω (Fin.cases d (fun _ => y)), fun _ => ω⟩
  have eq := h.sat_l Z hw mem (ρ r) (η δ) (Fin.cases (h.omega_l Z hw) (Fin.cases mv (fun _ => xy)))
  have witness : Dj_below_d l w r a := (dj_below_sat_l l (ρ r) .newest (.bound 1) (.bound 2)).mp
    (eq.mpr ((dj_below_sat_l k (η δ) .newest (.bound 1) (.bound 2)).mpr low))
  obtain_dep ⟨i, ir, sm⟩ := witness
  obtain_dep ⟨v, iv⟩ := h.value_l i.property
  have rel := h.sat_l Z hw test (ρ i) (η v) (Fin.cases (h.omega_l Z hw) (Fin.cases iv (fun _ => xy)))
  exact ⟨i.val, ir, pull i.val v x y iv xy ((dj_core_small_sat_l k (η v) .newest (.bound 1) (.bound 2)).mp
    (rel.mp ((dj_core_small_sat_l l (ρ i) .newest (.bound 1) (.bound 2)).mpr sm)))⟩

theoremₛ dj_cover_hull_l (hw) (inf : M.IsInfiniteCardinal I ω μ)
    (hd : M.IsHartogsNumber I δ μ) (size : M.CardinalLessOrEqual I X μ) (Φ : List Lr_formula) :
    ∃ B j κ, Dj_hull_map_d k ω μ δ κ B j Φ ∧
      (M.mem ω μ → M.IsRegularCardinal I μ → Dj_prepared_d k ω μ B j) ∧
      ∀ y, M.mem y X → ∃ x, Rd_entry_d x y j := by
  let p : Lr_formula := ⟨2, Formula.cardinalLessOrEqual kpair_convention_l .newest (.bound 1),
    by simp -implicitDefEqProofs⟩
  let q : Lr_formula := ⟨3, dj_below_m .newest (.bound 1) (.bound 2), by simp -implicitDefEqProofs⟩
  let r : Lr_formula := ⟨3, dj_core_small_m .newest (.bound 1) (.bound 2), by simp -implicitDefEqProofs⟩
  obtain_dep ⟨ν, ov, next⟩ := KP.ordinal_successor_l k inf.1.1
  have add x : M.mem x ν ↔ M.mem x μ ∨ x = μ :=
    (next x).trans (or_congr Iff.rfl ⟨Z.1.eq_of_same_members x μ, fun eq => eq ▸ fun _ => Iff.rfl⟩)
  have self : M.CardinalLessOrEqual I μ μ := ZF.exists_inclusionInjection Z I (fun _ h => h)
  have small := ZF.infinite_insert_l I Z hw inf self add
  obtainₛ T, ts := ⟪ν ∪ X⟫
  obtainₛ A, as' := ⟪T ∪ {δ}⟫
  have low := ZF.infinite_insert_l I Z hw inf (ZF.infinite_union_two_l I Z hw inf small size ts) as'
  have va : M.MemberSubset ν A := fun x hx => (as' x).mpr (.inl ((ts x).mpr (.inl hx)))
  have wv := (add ω).mpr (((ZF.omega_cardinal_l I Z hw).eq_or_mem_of_cardinalLessOrEqual Z I inf.1 inf.2).elim Or.inr Or.inl)
  obtain_dep ⟨B, j, h, pull, shrink, trace, prepared, bμ, cover⟩ := dj_pull_hull_l C hw inf (p :: q :: r :: Φ) low
    (fun i hi => va i (ov.transitive ω wv i hi)) (va ω wv)
  obtain_dep ⟨_, fixed⟩ := h.fixed_l Z hw ov.transitive (fun x hx => (cover x (va x hx)).imp fun _ h => h.2)
  obtain_dep ⟨κ, _, mv⟩ := cover δ ((as' δ).mpr (.inr rfl))
  obtain_dep ⟨lim, mk, kd, pt⟩ := h.critical_l Z hw inf.1.1 hd (ZFC.hartogs_regular_l I C hw inf hd).isLimitOrdinal
    bμ (fixed μ next.predecessor_mem) (fun i hi => fixed i ((add i).mpr (.inl hi))) (List.mem_cons_self ..) mv
  have h' := h.small_l (Ψ := q :: r :: Φ) (fun _ hp => List.mem_cons_of_mem _ hp)
  have take {x y} (xy : Rd_entry_d x y j) (ym : M.CardinalLessOrEqual I y μ) :=
    h.small_range_l Z hw (pt μ mk) (fun i hi => pt i (lim.1.transitive μ mk i hi)) inf.1.1
      (List.mem_cons_self ..) xy ym
  exact ⟨B, j, κ, ⟨h'.small_l (fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)),
    pull, shrink, trace, bμ, lim, mk, kd, mv, pt, (fun xy ab => h.index_l Z hw (List.mem_cons_self ..) xy ab),
    fun xy ym z => (take xy ym z).mp,
    fun move => dj_below_l C hw h' shrink move (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩,
    prepared,fun y hy => (cover y ((as' y).mpr (.inl ((ts y).mpr (.inr hy))))).imp fun _ h => h.2⟩

/-- 反射层中包含的 K 幂集，其原像在 K 中且每个成员都是临界点的子集。 -/
theoremₛ Dj_hull_map_d.power_l {P} {Φ}
    (hw) (h : Dj_hull_map_d k ω μ δ κ B j Φ)
    (hp : Dj_core_d k ω P) (pow : Dj_power_d k ω δ P) (sp : Rd_entry_d S P j) :
    Dj_core_d k ω S ∧ ∀ s, M.mem s S → M.MemberSubset s κ ∧ Dj_core_d k ω s := by
  have hs := h.pull S P sp hp
  refine ⟨hs, ?_⟩
  intro s ss
  refine ⟨?_, hs.transitive_l Z ss⟩
  have g := h.toLr_map_d
  obtain_dep ⟨t, st⟩ := g.value_l (g.trans S (g.src_l sp) s ss)
  have td := ((pow t).mp ((g.mem_l Z hw st sp).mp ss)).1
  intro x xs
  obtain_dep ⟨y, xy⟩ := g.value_l (g.trans s (g.src_l st) x xs)
  exact (g.mem_l Z hw xy h.move).mpr (td y ((g.mem_l Z hw xy st).mp xs))

end YesMetaZFC.SetTheory.InnerModel

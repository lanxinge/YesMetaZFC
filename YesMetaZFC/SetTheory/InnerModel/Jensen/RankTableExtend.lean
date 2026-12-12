import YesMetaZFC.SetTheory.InnerModel.Jensen.RankTable
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.HereditaryDepth

/-! # 在 Jensen 层内扩张秩表

以旧秩表给全部成员标号，从旧序数界中分离恰当的初段。用同一个有界关系
在定义域与新序数界的积中取图，得到下一层的实际秩表。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (e : Extensional M) in
private set_predicate Rk_cut_d / rk_cut_m (D f x a) in M using e :=
  ⟪∃ y ∈ x, ∃ s ∈ D, rd_entry0_sat_l(y,s,f) ∧ (a ∈ s ∨ Formula.satisfies_extensionalEq_iff_eq(a,s))⟫

private theorem rk_label_exists_l (Z : M.Models ZF) {T D f x E : M.Domain}
    (h : Rk_table_d T D f) (suc : M.SuccessorOf E D) :
    ∃ r, M.mem r E ∧ Rk_label_d D f x r := by
  let k := ZF.modelsKP Z
  let ρ : Env M 3 := ⟨fun i => [D,f,x].get i, fun _ => x⟩
  let φ : UnarySchema 3 := ⟨closedₛ rk_cut_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  have sat a : φ.denote ρ a ↔ Rk_cut_d D f x a := by
    simp only [φ, schema_eval, rk_cut_sat_l Z.1]; rfl
  obtain_dep ⟨r, hr⟩ := ZF.separation_exists_d Z φ ρ D
  have read a : M.mem a r ↔ M.mem a D ∧ Rk_cut_d D f x a := (hr a).trans (and_congr_right fun _ => sat a)
  have rd : M.MemberSubset r D := fun a ha => ((read a).mp ha).1
  have or : M.IsOrdinal r := h.2.1.of_transitive_subset rd (by
    intro a ar b ba
    obtain_dep ⟨ad, y, hy, s, sd, ys, l⟩ := (read a).mp ar
    have bs : M.mem b s := l.elim ((h.2.1.mem sd).transitive a · b ba) (fun eq => eq ▸ ba)
    exact (read b).mpr ⟨h.2.1.transitive s sd b bs, y, hy, s, sd, ys, .inl bs⟩)
  have re : M.mem r E := by
    rcases KP.ordinal_trichotomy_l k or h.2.1 with rfl | lt | gt
    · exact suc.predecessor_mem
    · exact (suc r).mpr (.inl lt)
    · exact (KP.mem_irrefl_d k D (rd D gt)).elim
  exact ⟨r, re, fun y hy s sd ys => (read s).mpr ⟨sd, y, hy, s, sd, ys, .inr rfl⟩,
    fun a ar => ((read a).mp ar).2⟩

variable (e : Extensional M) in
private set_predicate Rk_pair_d / rk_pair_m (Y E D f p) in M using e :=
  ⟪∃ x ∈ Y, ∃ r ∈ E, kpair0_sat_l(p,x,r) ∧ Rk_label_d(D,f,x,r)⟫

/-- 每个新增集合的成员都已标号时，向同一 Jensen 层内扩张整个秩表。 -/
theorem Rk_table_d.extend_l (Z : M.Models ZF) {P a C T D f Y : M.Domain}
    (oa : M.IsOrdinal a) (lev : Ja_value_d P a C) (h : Rk_table_d T D f)
    (hD : M.mem D C) (hf : M.mem f C) (hY : M.mem Y C)
    (ty : M.MemberSubset T Y) (down : ∀ x, M.mem x Y → M.MemberSubset x T) :
    ∃ E g, M.mem E C ∧ M.mem g C ∧ Rk_table_d Y E g := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa lev).1
  obtain_dep ⟨E, oe, suc⟩ := KP.ordinal_successor_l k h.2.1
  have eC := rd_succ_closed_l k cl hD suc
  obtain_dep ⟨B, bC, prod⟩ := cl.exists_l k .prod hY eC hY
  let ρ : Env M 4 := ⟨Fin.cases Y (Fin.cases E (Fin.cases D (fun _ => f))), fun _ => Y⟩
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ rk_pair_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (rk_label_delta_l ..))) }
  have sat p : φ.toUnarySchema.denote ρ p ↔ Rk_pair_d Y E D f p := by
    simp only [φ, schema_eval, rk_pair_sat_l Z.1]; rfl
  have few : ∀ i, M.mem (ρ.bound i) C := Fin.cases hY (Fin.cases eC (Fin.cases hD (fun _ => hf)))
  obtain_dep ⟨g, gC, read⟩ := ja_separation_l Z oa lev bC φ ρ few
  have entry x r : Rd_entry_d x r g ↔ M.mem x Y ∧ M.mem r E ∧ Rk_label_d D f x r := by
    constructor
    · rintro ⟨p, pair, pg⟩
      obtain_dep ⟨x', hx, r', hr, pair', lab⟩ := (sat p).mp ((read p).mp pg).2
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair' pair
      exact ⟨hx, hr, lab⟩
    · rintro ⟨hx, hr, lab⟩
      obtain_dep ⟨p, pair⟩ := I.total x r
      exact ⟨p, pair, (read p).mpr ⟨(prod p).mpr ⟨x, r, hx, hr, pair⟩,
        (sat p).mpr ⟨x, hx, r, hr, pair, lab⟩⟩⟩
  have fn : Fn0_d Y E g := by
    refine ⟨fun p pg => ?_, fun x hx => ?_, fun x _ r hr s hs xr xs => ?_⟩
    · obtain_dep ⟨x, hx, r, hr, pair, _⟩ := (sat p).mp ((read p).mp pg).2
      exact ⟨x, hx, r, hr, pair⟩
    · obtain_dep ⟨r, hr, lr⟩ := rk_label_exists_l (x := x) Z h suc
      exact ⟨r, hr, (entry x r).mpr ⟨hx, hr, lr⟩⟩
    · exact (((entry x r).mp xr).2.2).unique_l k (oe.mem hr) (oe.mem hs) ((entry x s).mp xs).2.2
  have keep {x r : M.Domain} (xr : Rd_entry_d x r f) : Rd_entry_d x r g := by
    obtain ⟨hx, hr⟩ := h.2.2.1.bound_l xr
    exact (entry x r).mpr ⟨ty x hx, (suc r).mpr (.inl hr), h.2.2.2 x hx r hr xr⟩
  refine ⟨E, g, eC, gC, fun x hx y hy => ty y (down x hx y hy), oe, fn, fun x hx r _ xr => ?_⟩
  have lab := ((entry x r).mp xr).2.2
  refine ⟨?_, ?_⟩
  · intro y hy s se ys
    obtain_dep ⟨u, ud, yu⟩ := h.2.2.1.2.1 y (down x hx y hy)
    have e := fn.2.2 y (ty y (down x hx y hy)) s se u ((suc u).mpr (.inl ud)) ys (keep yu)
    exact e.symm ▸ lab.1 y hy u ud yu
  · intro b br
    obtain_dep ⟨y, hy, s, sd, ys, l⟩ := lab.2 b br
    exact ⟨y, hy, s, (suc s).mpr (.inl sd), keep ys, l⟩

/-- 通过相继的幂集迹覆盖有限成员深度，并在每一步延长秩表。 -/
theorem Rk_table_d.extend_depth_l (Z : M.Models ZF) {P a C T D f Y : M.Domain}
    (oa : M.IsOrdinal a) (lev : Ja_value_d P a C) (h : Rk_table_d T D f)
    (hT : M.mem T C) (hD : M.mem D C) (hf : M.mem f C) (hY : M.mem Y C)
    (ty : M.MemberSubset T Y) (tr : M.TransitiveSet Y)
    {n : Nat} (depth : ∀ x, M.mem x Y → Rd_depth_d T n x) :
    ∃ E g, M.mem E C ∧ M.mem g C ∧ Rk_table_d Y E g := by
  have levels (m : Nat) : ∃ S E g, M.mem S C ∧ M.mem E C ∧ M.mem g C ∧ Rk_table_d S E g ∧
      ∀ x, M.mem x S ↔ M.mem x Y ∧ Rd_depth_d T m x := by
    induction m with
    | zero => exact ⟨T, D, f, hT, hD, hf, h, fun x => ⟨fun hx => ⟨ty x hx, hx⟩, And.right⟩⟩
    | succ m ih =>
      obtain_dep ⟨S, E, g, sC, eC, gC, tab, read⟩ := ih
      let ψ : Delta0UnarySchema 1 := {
        code := closedₛ Formula.subset .newest (.bound 1)
        delta0 := deltaₛ .atom .. }
      let ρ : Env M 1 := ⟨fun _ => S, fun _ => S⟩
      obtain_dep ⟨B, bC, pick⟩ := ja_separation_l Z oa lev hY ψ ρ (fun _ => sC)
      have spec x : M.mem x B ↔ M.mem x Y ∧ M.MemberSubset x S := by
        simp only [pick x, ψ, schema_eval, Formula.satisfies_subset_iff]; rfl
      have next x : M.mem x B ↔ M.mem x Y ∧ Rd_depth_d T (m + 1) x :=
        (spec x).trans (and_congr_right fun hx => ⟨fun sub u hu => ((read u).mp (sub u hu)).2,
          fun h u hu => (read u).mpr ⟨tr x hx u hu, h u hu⟩⟩)
      have inc : M.MemberSubset S B := fun x hx => (next x).mpr
        ⟨((read x).mp hx).1, Rd_depth_d.mono_l h.1 (Nat.le_succ m) ((read x).mp hx).2⟩
      obtain_dep ⟨F, g', fC, g'C, tab'⟩ := tab.extend_l Z oa lev eC gC bC inc (fun x hx => ((spec x).mp hx).2)
      exact ⟨B, F, g', bC, fC, g'C, tab', next⟩
  obtain_dep ⟨S, E, g, _, eC, gC, tab, read⟩ := levels n
  have eq := Z.1.eq_of_same_members S Y (fun x => (read x).trans (and_iff_left_of_imp (depth x)))
  exact ⟨E, g, eC, gC, eq ▸ tab⟩

end YesMetaZFC.SetTheory.InnerModel

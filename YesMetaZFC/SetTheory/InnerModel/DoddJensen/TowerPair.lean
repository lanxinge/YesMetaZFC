import YesMetaZFC.SetTheory.InnerModel.DoddJensen.TowerTerms

/-! # 有序对坐标和多变量代入
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ L U δ V j X Y H : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "Good" => Dj_rel_d k ω L δ j H
local_alias "Var" => Dj_expr_d k ω L δ j H
variable {f g : M.Domain → M.Domain} {P Q : M.Domain → M.Domain → Prop}
  (t : Dj_tower_d k ω κ L U δ V j X Y H)

namespace Dj_tower_d
include t

theoremₛ left_l : Good (fun p x => ∃ y, KPair_d M p x y) := by
  let φ : Formula 1 3 := Formula.existsMem (.bound 1)
    (Formula.existsMem .newest (kpair0_m (.bound 3) (.bound 2) .newest))
  apply t.bounded_l Z (t.index_l Z) (φ := φ) (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))
    (by simp [φ]; exact kpair0_m_freeClosed _ _ _ rfl rfl rfl) (fun _ p x => ∃ y, KPair_d M p x y)
  intro ρ
  simp only [φ, Formula.satisfies_existsMem_iff, kpair0_sat_l Z.1]
  constructor
  · rintro ⟨_, _, y, _, h⟩
    exact ⟨y, h⟩
  · rintro ⟨y, h⟩
    obtain_dep ⟨s, sp, ys⟩ := (kpair_union_l M h y).mpr (.inr rfl)
    exact ⟨s, sp, y, ys, h⟩

theoremₛ right_l : Good (fun p y => ∃ x, KPair_d M p x y) := by
  let φ : Formula 1 3 := Formula.existsMem (.bound 1)
    (Formula.existsMem .newest (kpair0_m (.bound 3) .newest (.bound 2)))
  apply t.bounded_l Z (t.index_l Z) (φ := φ) (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))
    (by simp [φ]; exact kpair0_m_freeClosed _ _ _ rfl rfl rfl) (fun _ p y => ∃ x, KPair_d M p x y)
  intro ρ
  simp only [φ, Formula.satisfies_existsMem_iff, kpair0_sat_l Z.1]
  constructor
  · rintro ⟨_, _, x, _, h⟩
    exact ⟨x, h⟩
  · rintro ⟨x, h⟩
    obtain_dep ⟨s, sp, xs⟩ := (kpair_union_l M h x).mpr (.inl rfl)
    exact ⟨s, sp, x, xs, h⟩

theoremₛ valid_l : Good (fun p _ => Ri_valid_d p) :=
  t.bounded_l Z (t.index_l Z) (φ := ri_valid_m (.bound 1)) (ri_valid_delta_l ..)
    (ri_valid_m_freeClosed _ rfl) (fun _ p _ => Ri_valid_d p) (fun _ => ri_valid_sat_l Z.1 ..)

/-- 非有序对处仍用原标签；合法二元组上读取实际坐标。 -/
theoremₛ split_l :
    ∃ f g : M.Domain → M.Domain, Var f ∧ Var g ∧ ∀ p x y, KPair_d M p x y → f p = x ∧ g p = y := by
  have ex (p : M.Domain) :
      ∃ x y, (Ri_valid_d p → KPair_d M p x y) ∧ (¬ Ri_valid_d p → x = p ∧ y = p) := by
    by_cases h : Ri_valid_d p
    · obtain_dep ⟨x, y, pair⟩ := h
      exact ⟨x, y, fun _ => pair, fun hn => (hn ⟨x, y, pair⟩).elim⟩
    · exact ⟨p, p, fun hp => (h hp).elim, fun _ => ⟨rfl, rfl⟩⟩
  obtain_dep ⟨f, hf⟩ := Classical.axiomOfChoice ex
  obtain_dep ⟨g, hg⟩ := Classical.axiomOfChoice hf
  have inside p (pl : M.mem p L) : M.mem (f p) L ∧ M.mem (g p) L := by
    by_cases hp : Ri_valid_d p
    · exact ((hg p).1 hp).mem_l M (t.trans_l Z) pl
    · exact ⟨((hg p).2 hp).1.symm ▸ pl, ((hg p).2 hp).2.symm ▸ pl⟩
  have read p x y (h : KPair_d M p x y) := kpair_injective_l M ((hg p).1 ⟨x, y, h⟩) h
  have fallback := ((t.valid_l Z).neg_l Z t).and_l Z t (t.id_l Z).graph
  refine ⟨f, g, ⟨fun p pl => (inside p pl).1, ?_⟩, ⟨fun p pl => (inside p pl).2, ?_⟩, read⟩
  · refine ((t.left_l Z).or_l Z t fallback).congr_l Z ?_
    intro p _ x _
    constructor
    · rintro (⟨y, h⟩ | ⟨h, xp⟩)
      · exact (read p x y h).1.symm
      · exact xp.trans ((hg p).2 h).1.symm
    · rintro rfl
      exact (Classical.em (Ri_valid_d p)).imp (fun h => ⟨g p, (hg p).1 h⟩) (fun h => ⟨h, ((hg p).2 h).1⟩)
  · refine ((t.right_l Z).or_l Z t fallback).congr_l Z ?_
    intro p _ y _
    constructor
    · rintro (⟨x, h⟩ | ⟨h, yp⟩)
      · exact (read p x y h).2.symm
      · exact yp.trans ((hg p).2 h).2.symm
    · rintro rfl
      exact (Classical.em (Ri_valid_d p)).imp (fun h => ⟨f p, (hg p).1 h⟩) (fun h => ⟨h, ((hg p).2 h).2⟩)

/-- 任意两个标签由一个有序对给出。故只需验证同一自由变量上的代入。 -/
theoremₛ bind_l (P : M.Domain → M.Domain → Prop)
    (test : ∀ f g, Var f → Var g → Good (fun x _ => P (f x) (g x))) : Good P := by
  obtain_dep ⟨f, g, hf, hg, read⟩ := t.split_l Z
  have h := ((t.left_l Z).flip_l Z t).comp_l Z t ((test f g hf hg).and_l Z t (t.right_l Z))
  refine h.congr_l Z ?_
  intro x xl y yl
  constructor
  · rintro ⟨p, _, ⟨y', q⟩, val, x', r⟩
    exact (read p x y' q).1 ▸ (read p x' y r).2 ▸ val
  · intro val
    obtain_dep ⟨p, q⟩ := I.total x y
    obtain ⟨e, e'⟩ := read p x y q
    exact ⟨p, t.pair_l Z xl yl q, ⟨y, q⟩, e.symm ▸ e'.symm ▸ val, x, q⟩

end Dj_tower_d

include t in
theoremₛ Dj_expr_d.pair_l (a : Var f) (b : Var g) :
    ∃ h : M.Domain → M.Domain, Var h ∧ ∀ x, KPair_d M (h x) (f x) (g x) := by
  obtain_dep ⟨h, read⟩ := Classical.axiomOfChoice (fun x => I.total (f x) (g x))
  have left := ((t.left_l Z).flip_l Z t).pre_l Z t a
  have right := ((t.right_l Z).flip_l Z t).pre_l Z t b
  refine ⟨h, ⟨fun x xl => t.pair_l Z (a.into x xl) (b.into x xl) (read x), (left.and_l Z t right).congr_l Z ?_⟩, read⟩
  intro x _ p _
  constructor
  · rintro ⟨⟨y, l⟩, z, r⟩
    obtain ⟨_, e⟩ := kpair_injective_l M l r
    exact I.unique (e ▸ l) (read x)
  · rintro rfl
    exact ⟨⟨g x, read x⟩, f x, read x⟩

end YesMetaZFC.SetTheory.InnerModel

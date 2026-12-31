import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Branch
import YesMetaZFC.Model.Forcing.Distributive.NoNewCountable
import YesMetaZFC.Model.Forcing.Ground.Ordinals

/-! # 条件集的包含序与地模型泛型 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset

/-- 条件均为内部集合，子集更强。零元使用条件域本身作为域外排除值。 -/
set_predicate Lv_order_d[M] / lv_order_m (B R) in M :=
  ⟪(∀ a ∈ R, ∃ p q, kpair_sat_l(a, p, q)) ∧
    ∀ p q, entry_sat_l(p, q, R) ↔ p ∈ B ∧ q ∈ B ∧ p ⊆ q⟫

variable {B R b p q : M.Domain}

theoremₛ order_exists_l (z : M.Models ZF) (B : M.Domain) : ∃ R, Lv_order_d M B R := by
  let K := kpair_interpretation_l M z.1 (KP.exists_pair (ZF.modelsKP z))
  letₛ R := ⟪p, q ∈ B | p ⊆ q⟫ using K with hR, hr
  exact ⟨R, hR.1, hr⟩

namespace Lv_order_d
variable (O : Lv_order_d M B R)
include O

theoremₛ cond_l (z : M.Models ZF) : Cond_order_d M B R B where
  refl t m := (O.2 t t).mpr ⟨m, m, sub_refl_l _⟩
  trans t _ v m _ w g h := (O.2 t v).mpr
    ⟨m, w, sub_trans_l ((O.2 _ _).mp g).2.2 ((O.2 _ _).mp h).2.2⟩
  zero t _ h := (KP.mem_irrefl_d (ZF.modelsKP z) _ ((O.2 t B).mp h).2.1).elim

theoremₛ below_l (z : M.Models ZF) (m : M.mem p B) (n : M.mem q B) (e : q ⊑ p) :
    Below_d M B R B q p :=
  ⟨n, fun h => KP.mem_irrefl_d (ZF.modelsKP z) B (h ▸ n), (O.2 q p).mpr ⟨n, m, e⟩⟩

theoremₛ sub_l (h : Entry_d M q p R) : q ⊑ p := ((O.2 _ _).mp h).2.2

theoremₛ directed_l {U} (G : Generic_d M B R B U) (h : U p) (g : U q) :
    ∃ t, U t ∧ t ⊑ p ∧ t ⊑ q := by
  obtain ⟨t, u, x, y⟩ := G.directed p q h g
  exact ⟨t, u, O.sub_l x, O.sub_l y⟩

/-- 只使用来自 M 的集合 D 作为泛型稠密要求。 -/
theoremₛ meet_l (z : M.Models ZF) {U} (G : Generic_d M B R B U)
    (h : U p) {D} (d : ∀ t, M.mem t B → t ⊑ p → ∃ s, M.mem s B ∧ s ⊑ t ∧ M.mem s D) :
    ∃ q, U q ∧ M.mem q D := by
  apply G.meets p h
  intro t ht
  obtain ⟨s, v, w, m⟩ := d t ht.1 (O.sub_l ht.2.2)
  exact ⟨s, O.below_l z ht.1 v w, m⟩

end Lv_order_d

/-- 实际泛型中看到的坐标。 -/
defₛ Seen_l (M : Structure.{u}) (U : M.Domain → Prop) (C i x : M.Domain) : Prop :=
  ∃ P, U P ∧ Lc_val_d M C P i x

variable {κ X C : M.Domain} {U : M.Domain → Prop}
namespace Lv_rows_d

/-- 矩阵的正则性。若一个值没有被迫成立，可在某个加强上决定不同值。 -/
theoremₛ other_l (a : Lv_rows_d M B κ X C p) {i x} (hi : M.mem i κ) (hx : M.mem x X)
    (n : ¬Lc_val_d M C p i x) :
    ∃ q, M.mem q B ∧ q ⊑ p ∧ ∃ y, Lc_val_d M C q i y ∧ y ≠ x := by
  apply Classical.byContradiction
  intro miss
  apply n
  apply (a.2.2 p a.1 (sub_refl_l _)).2.2.2 i hi x hx
  intro t m e
  obtain ⟨q, g, u, y, v⟩ := (a.2.2 t m e).2.2.1 i hi
  have eq : y = x := Classical.byContradiction fun ne => miss ⟨q, g, sub_trans_l u e, y, v, ne⟩
  exact ⟨q, g, u, eq ▸ v⟩

variable (a : Lv_rows_d M B κ X C p)
  (O : Lv_order_d M B R) (G : Generic_d M B R B U) (h : U p)
include a O G h

theoremₛ seen_total_l (z : M.Models ZF) (i : M.Domain) (m : M.mem i κ) :
    ∃ x, M.mem x X ∧ Seen_l M U C i x := by
  letₛ D := ⟪Q ∈ B | Q ⊆ p ∧ ∃ x, Lc_val_d(C, Q, i, x)⟫
  obtain ⟨q, g, e⟩ := O.meet_l z G h (D := D) (by
    intro T t u
    obtain ⟨Q, b, d, y⟩ := (a.2.2 T t u).2.2.1 i m
    exact ⟨Q, b, d, (hD Q).mpr ⟨b, sub_trans_l d u, y⟩⟩)
  obtain ⟨b, d, x, v⟩ := (hD q).mp e
  exact ⟨x, ((a.2.2 q b d).1 i x v).2, q, g, v⟩

theoremₛ seen_unique_l {i x y} (u : Seen_l M U C i x) (v : Seen_l M U C i y) : x = y := by
  obtain ⟨P, hp, b⟩ := u
  obtain ⟨Q, hq, c⟩ := v
  obtain ⟨T, t, w, d⟩ := O.directed_l G hp hq
  obtain ⟨S, f, l, g⟩ := O.directed_l G t h
  have m := (G.proper _ f).1
  exact (a.2.2 _ m g).2.1 i x y
    (a.down (G.proper _ hp).1 m (sub_trans_l l w) b)
    (a.down (G.proper _ hq).1 m (sub_trans_l l d) c)

end Lv_rows_d

end YesMetaZFC.Model.Forcing.Internal.Laver

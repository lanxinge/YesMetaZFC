import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Full
import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Branch

/-! # 沿内部树序同构搬运决定矩阵 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset

variable {B D H C p q X κ : M.Domain}

/-- H 是地面集合中的对应表。只在两个指定的定义域内读边。 -/
structure Iso (M : Structure.{u}) (B D H : M.Domain) : Prop where
  forth : ∀ P, M.mem P B → ∃ Q, M.mem Q D ∧ Entry_d M P Q H
  back : ∀ Q, M.mem Q D → ∃ P, M.mem P B ∧ Entry_d M P Q H
  order : ∀ P Q T S, M.mem P B → M.mem Q D → M.mem T B → M.mem S D →
    Entry_d M P Q H → Entry_d M T S H → (M.MemberSubset P T ↔ M.MemberSubset Q S)

namespace Iso
variable (h : Iso M B D H)
include h

theoremₛ reverse_l (z : M.Models ZF) : ∃ G, Iso M D B G := by
  let K := kpair_interpretation_l M z.1 (KP.exists_pair (ZF.modelsKP z))
  letₛ G := ⟪q, p ∈ (B ∪ D as W) | q ∈ D ∧ p ∈ B ∧ Entry_d(p, q, H)⟫ using K with hG, g
  refine ⟨G, ?_, ?_, ?_⟩
  · intro Q m
    obtain ⟨P, n, e⟩ := h.back _ m
    exact ⟨P, n, (g Q P).mpr ⟨(hW Q).mpr (Or.inr m), (hW P).mpr (Or.inl n), m, n, e⟩⟩
  · intro P m
    obtain ⟨Q, n, e⟩ := h.forth _ m
    exact ⟨Q, n, (g Q P).mpr ⟨(hW Q).mpr (Or.inr n), (hW P).mpr (Or.inl m), n, m, e⟩⟩
  · intro Q P S T q p s t e f
    exact (h.order P Q T S p q t s ((g _ _).mp e).2.2.2.2 ((g _ _).mp f).2.2.2.2).symm

/-- C 中任意边的第二坐标都在 ⋃⋃C 中。直接分离新表，连定义域外的索引也逐项读回。 -/
theoremₛ copy_l (z : M.Models ZF) (C : M.Domain) :
    ∃ E, ∀ P Q, M.mem P B → M.mem Q D → Entry_d M P Q H →
      ∀ i x, Lc_val_d M C P i x ↔ Lc_val_d M E Q i x := by
  let K := kpair_interpretation_l M z.1 (KP.exists_pair (ZF.modelsKP z))
  letₛ A := ⟪⋃(⋃ C as V)⟫
  letₛ E := ⟪Q, t ∈ (D ∪ A as W) | ∃ P ∈ B, Entry_d(P, Q, H) ∧ Entry_d(P, t, C)⟫ using K with hE, e
  refine ⟨E, ?_⟩
  intro P Q m n y i x
  constructor
  · rintro ⟨t, c, v⟩
    have ta : M.mem t A := by
      obtain ⟨u, ⟨s, r, _, a, b⟩, k⟩ := v
      exact (hA t).mpr ⟨r, (hV r).mpr ⟨u, k, (b r).mpr (Or.inr rfl)⟩, (a t).mpr (Or.inr rfl)⟩
    exact ⟨t, c, (e _ _).mpr ⟨(hW _).mpr (Or.inl n), (hW _).mpr (Or.inr ta), P, m, y, v⟩⟩
  · rintro ⟨t, c, v⟩
    obtain ⟨_, _, P', m', y', v'⟩ := (e Q t).mp v
    have eq := sub_eq_l z.1 ((h.order _ _ _ _ m n m' n y y').mpr (sub_refl_l Q))
      ((h.order _ _ _ _ m' n m n y' y).mpr (sub_refl_l Q))
    exact ⟨t, c, eq.symm ▸ v'⟩

end Iso

namespace Site
variable {I : kpair_convention_l.Interpretation M} {ω J F : M.Domain}
variable (L : Site I ω J F B)
include L

theoremₛ full_iso_read_l (all : Lp_family_d I ω J F D) : ∃ H, Iso M B D H ∧
    ∀ T P, M.mem T B → M.mem P D → (Entry_d M T P H ↔ Lp_close_d M F T P) := by
  have z := L.zf
  let K := kpair_interpretation_l M z.1 (KP.exists_pair L.kp)
  letₛ H := ⟪T, P ∈ (B ∪ D as W) | T ∈ B ∧ P ∈ D ∧ Lp_close_d(F, T, P)⟫ using K with hH, h
  have read (T P) (m : M.mem T B) (n : M.mem P D) :
      Entry_d M T P H ↔ Lp_close_d M F T P :=
    (h T P).trans ⟨fun a => a.2.2.2.2, fun a =>
      ⟨(hW _).mpr (Or.inl m), (hW _).mpr (Or.inr n), m, n, a⟩⟩
  refine ⟨H, ⟨?_, ?_, ?_⟩, read⟩
  · intro T m
    obtain ⟨s, r⟩ := L.at_l m
    obtain ⟨P, a, c⟩ := L.complete_l m r
    have n := (all P).mpr ⟨s, a⟩
    exact ⟨P, n, (read T P m n).mpr c⟩
  · intro P n
    obtain ⟨s, a⟩ := (all P).mp n
    obtain ⟨T, m, _, c⟩ := L.cone_l a
    exact ⟨T, m, (read T P m n).mpr c⟩
  · intro T P V Q m n i j a b
    exact L.close_iff_l m i ((read T P m n).mp a) ((read V Q i j).mp b)

theoremₛ full_iso_l (all : Lp_family_d I ω J F D) : ∃ H, Iso M B D H := by
  obtain ⟨H, h, _⟩ := L.full_iso_read_l all
  exact ⟨H, h⟩

end Site

namespace Iso
variable (h : Iso M B D H)
include h

/-- 只需转移一个条件及其全部加强。用 copy_l 对全部坐标读回，
稠密性、正则性、各前缀旧与整体新随同一个序同构一起传递。 -/
theoremₛ copy_gap_l {K} (z : M.Models ZF) (m : M.mem q D) (e : Entry_d M p q H)
    (a : Lv_gap_d M B κ K X C p) : ∃ Y, Lv_gap_d M D κ K X Y q ∧
      ∀ P Q, M.mem P B → M.mem Q D → Entry_d M P Q H →
        ∀ i x, Lc_val_d M C P i x ↔ Lc_val_d M Y Q i x := by
  obtain ⟨Y, g⟩ := h.copy_l z C
  have b := a.1.1
  have back {Q} (u : M.mem Q D) (l : Q ⊑ q) :
      ∃ P, M.mem P B ∧ P ⊑ p ∧ Entry_d M P Q H := by
    obtain ⟨P, w, j⟩ := h.back _ u
    exact ⟨P, w, (h.order P Q p q w u b m j e).mpr l, j⟩
  have down {Q P T} (w : M.mem P B) (v : M.mem Q D) (f : Entry_d M P Q H)
      (t : M.mem T B) (l : T ⊑ P) : ∃ S, M.mem S D ∧ S ⊑ Q ∧ Entry_d M T S H := by
    obtain ⟨S, s, d⟩ := h.forth _ t
    exact ⟨S, s, (h.order T S P Q t s w v d f).mp l, d⟩
  refine ⟨Y, ⟨⟨m, ?_, ?_⟩, ?_, ?_⟩, g⟩
  · intro T t S s d i x y
    obtain ⟨P, n, f⟩ := h.back _ t
    obtain ⟨Q, u, j⟩ := h.back _ s
    exact (g Q S u s j i x).mp (a.1.down n u ((h.order _ _ _ _ u s n t j f).mpr d)
      ((g P T n t f i x).mpr y))
  · intro Q v l
    obtain ⟨P, w, y, f⟩ := back v l
    obtain ⟨bound, uniq, total, reg⟩ := a.1.2.2 P w y
    have val := g P Q w v f
    refine ⟨fun i x t => bound i x ((val i x).mpr t),
      fun i x u r s => uniq _ _ _ ((val i x).mpr r) ((val i u).mpr s), ?_, ?_⟩
    · intro i hi
      obtain ⟨T, t, d, x, j⟩ := total i hi
      obtain ⟨S, s, z', k⟩ := down w v f t d
      exact ⟨S, s, z', x, (g T S t s k i x).mp j⟩
    · intro i hi x hx u
      apply (val i x).mp
      apply reg i hi x hx
      intro T t d
      obtain ⟨S, s, r, k⟩ := down w v f t d
      obtain ⟨V, v', l', j⟩ := u S s r
      obtain ⟨U, u', e'⟩ := h.back V v'
      exact ⟨U, u', (h.order U V T S u' v' t s e' k).mpr l', (g U V u' v' e' i x).mpr j⟩
  · intro i hi Q v l
    obtain ⟨P, w, u, f⟩ := back v l
    obtain ⟨T, t, d, det⟩ := a.2.1 i hi P w u
    obtain ⟨S, s, r, j⟩ := down w v f t d
    exact ⟨S, s, r, fun k m => (det k m).imp fun x y => (g T S t s j k x).mp y⟩
  · intro Q v l det
    obtain ⟨P, w, u, f⟩ := back v l
    exact a.2.2 P w u fun k n => (det k n).imp fun x y => (g P Q w v f k x).mpr y

theoremₛ gap_l {K} (z : M.Models ZF) (m : M.mem q D) (e : Entry_d M p q H)
    (a : Lv_gap_d M B κ K X C p) : ∃ Y, Lv_gap_d M D κ K X Y q := by
  obtain ⟨Y, y, _⟩ := h.copy_gap_l z m e a
  exact ⟨Y, y⟩

theoremₛ fresh_l (z : M.Models ZF) (m : M.mem q D) (e : Entry_d M p q H)
    (a : Lv_fresh_d M B κ X C p) : ∃ Y, Lv_fresh_d M D κ X Y q :=
  h.gap_l z m e a

theoremₛ spectrum_l (z : M.Models ZF) (x : Lv_spectrum_d M B κ) : Lv_spectrum_d M D κ := by
  obtain ⟨X, C, p, ord, a⟩ := x
  obtain ⟨q, m, e⟩ := h.forth _ a.1.1
  obtain ⟨Y, v⟩ := h.fresh_l z m e a
  exact ⟨X, Y, q, ord, v⟩

end Iso

end YesMetaZFC.Model.Forcing.Internal.Laver

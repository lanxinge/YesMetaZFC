import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Approximation
import YesMetaZFC.SetTheory.Card.Arithmetic.PowerSet

/-! # 近似性质的集合版本 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset

open InnerModel
variable {B R b κ X C p : M.Domain} {U : M.Domain → Prop}
variable {z : M.Models ZF} {e : M.Domain → Name_quot_l M B R B U}
local_alias "E" => extension_l M z B R B U
local_alias "K" => kpair_interpretation_l M z.1 (KP.exists_pair (ZF.modelsKP z))
variable {I : kpair_convention_l.Interpretation M} {ω J F D : M.Domain}

private theorem char_l (z : M.Models ZF) (K : kpair_convention_l.Interpretation M)
    {Y u v} (a : M.mem u Y) (b : M.mem v Y) (A D : M.Domain) :
    ∃ f, M.IsCharacteristicFunctionOf K D Y u v A f := by
  obtainₛ (point) f, fn, g := ⟪x ∈ D ↦ y ∈ Y | (x ∈ A ∧ y = v) ∨ (x ∉ A ∧ y = u)⟫ using K
  case value =>
    intro x _
    by_cases h : M.mem x A
    · refine ⟨v, b, Or.inl ⟨h, rfl⟩, ?_⟩
      rintro w (⟨_, e⟩ | ⟨n, _⟩)
      · exact e.symm
      · exact (n h).elim
    · refine ⟨u, a, Or.inr ⟨h, rfl⟩, ?_⟩
      rintro w (⟨n, _⟩ | ⟨_, e⟩)
      · exact (h n).elim
      · exact e.symm
  exact ⟨f, fn, g⟩

namespace World
variable (W : World z B R U b e)
local_alias "K'" => InnerModel.kp_pair_l (ZF.modelsKP W.zf)
include W

/-- 仅用读数相同就可恢复。输入的 A 是任意地面集合的扩张子集。
所需旧限制在 M 中是真实集合，允许各自独立存在。 -/
theoremₛ subset_approx_l (L : View I ω J F B) {A : (E).Domain}
    (sub : (E).MemberSubset A (e D))
    (old : ∀ d, d ⊑ D → M.CardinalLessOrEqual I d ω →
      ∃ g, ∀ i, M.mem i d → (M.mem i g ↔ e i ∈ A)) :
    ∃ g, e g = A := by
  obtain ⟨u, emp, uω⟩ := L.nat_l.1.1
  obtain ⟨v, s, vω⟩ := L.nat_l.1.2 u uω
  have ne : u ≠ v := by
    intro h
    have m := succ_mem_l s
    rw [← h] at m
    exact emp u m
  obtain ⟨f, fn, flag⟩ := char_l W.zf (K') ((W.member_l ω u).mp uω)
    ((W.member_l ω v).mp vω) A (e D)
  have pieces (d) (dD : d ⊑ D) (c : M.CardinalLessOrEqual I d ω) :
      ∃ g, (E).IsRestrictionOf (K') (e g) f (e d) := by
    obtain ⟨H, a⟩ := old d dD c
    obtain ⟨g, hg, y⟩ := char_l z K uω vω H d
    have eg : (E).IsSetFunctionFromTo (K') (e g) (e d) (e ω) :=
      image_function_l (N := E) e W.inj W.full hg
    refine ⟨g, eg.1.1, ?_⟩
    intro x b
    by_cases m : x ∈ e d
    · obtain ⟨i, hi, rfl⟩ := (W.full d _).mp m
      have t : e i ∈ e D := (W.member_l _ _).mp (dD _ hi)
      have witness : ∃ b, (E).PairMember (K') (e i) b (e g) ∧ (E).PairMember (K') (e i) b f := by
        by_cases p : M.mem i H
        · exact ⟨e v, (W.entry_l i v g).mp ((y i v).mpr ⟨hi, Or.inl ⟨p, rfl⟩⟩),
            (flag _ _).mpr ⟨t, Or.inl ⟨(a i hi).mp p, rfl⟩⟩⟩
        · exact ⟨e u, (W.entry_l i u g).mp ((y i u).mpr ⟨hi, Or.inr ⟨p, rfl⟩⟩),
            (flag _ _).mpr ⟨t, Or.inr ⟨fun h => p ((a i hi).mpr h), rfl⟩⟩⟩
      obtain ⟨l, j, k⟩ := witness
      exact ⟨fun w => ⟨m, eg.1.2 _ l b j w ▸ k⟩,
        fun w => fn.1.2 _ l b k w.2 ▸ j⟩
    · exact iff_of_false (fun h => m (eg.input_mem_of_pairMember h)) (fun h => m h.1)
  obtain ⟨G, hG⟩ := W.function_approx_l L fn pieces
  letₛ g := ⟪i ∈ D | entry_sat_l(i, v, G)⟫
  refine ⟨g, W.zf.1.eq_of_same_members _ _ ?_⟩
  intro x
  constructor
  · intro m
    obtain ⟨i, hi, rfl⟩ := (W.full g _).mp m
    have a := (W.entry_l i v G).mp ((hg i).mp hi).2
    rw [hG] at a
    rcases ((flag (e i) (e v)).mp a).2 with ⟨n, _⟩ | ⟨_, eq⟩
    · exact n
    · exact (ne (W.inj eq.symm)).elim
  · intro n
    obtain ⟨i, hi, rfl⟩ := (W.full D _).mp (sub _ n)
    apply (W.full g _).mpr
    refine ⟨i, (hg i).mpr ⟨hi, (W.entry_l i v G).mpr ?_⟩, rfl⟩
    rw [hG]
    exact (flag _ _).mpr ⟨sub _ n, Or.inl ⟨n, rfl⟩⟩

end World

end YesMetaZFC.Model.Forcing.Internal.Laver

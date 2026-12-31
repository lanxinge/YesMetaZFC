import YesMetaZFC.Model.SetTheory.Supertasks.ArrivalHarvest

/-! # 单侧到达界下重排和的精确分类

原级数收敛。可以降低极限当且仅当存在满足所有预留约束、
总质量无界的非负子列。升高极限对负项取反即可。
因此所有可达有限和只有单点、两个方向的闭半线和全空间四种可能。
-/
namespace YesMetaZFC.SetTheory.Supertasks.Arrival
open Urn Masks Classical Lean.Grind
universe u
variable {M : Type u} [IntModule M] [LE M] [LT M] [Std.LawfulOrderLT M]
  [Std.IsLinearOrder M] [OrderedAdd M]

variable {a : Nat → M} {L T : M} {b : Plan}

theoremₛ down_iff_l (growth : Front_l b) (shrink : Shrink_l M) (arch : Arch_l M)
    (orig : Limit_l (total_l a) L) (lt : T < L) :
    Attains_l b a T ↔ Available_l b a := by
  constructor
  · intro h
    obtain ⟨c,p,v⟩ := h.stock_l growth shrink orig lt
    exact v.available_l growth shrink arch (orig.terms_l shrink) p
  exact fun v => v.down_l shrink orig lt

theoremₛ up_iff_l (growth : Front_l b) (shrink : Shrink_l M) (arch : Arch_l M)
    (orig : Limit_l (total_l a) L) (lt : L < T) :
    Attains_l b a T ↔ Available_l b (fun i => -a i) :=
  ⟨fun g => (down_iff_l growth shrink arch orig.neg_l (by grind : -T < -L)).mp g.neg_l,
    fun v => up_l v shrink orig lt⟩

omit [LE M] [Std.LawfulOrderLT M] [Std.IsLinearOrder M] [OrderedAdd M] in
theoremₛ original_l (growth : Front_l b) (orig : Limit_l (total_l a) L) :
    Attains_l b a L :=
  ⟨id,⟨⟨fun _ _ h => h,fun i => ⟨i,rfl⟩⟩,fun i => growth.1 (i+1)⟩,orig⟩

theoremₛ classification_l (growth : Front_l b) (shrink : Shrink_l M) (arch : Arch_l M)
    (orig : Limit_l (total_l a) L) (T : M) :
    Attains_l b a T ↔
      T = L ∨ (T < L ∧ Available_l b a) ∨ (L < T ∧ Available_l b (fun i => -a i)) := by
  constructor
  · intro h
    have tr : T = L ∨ T < L ∨ L < T := by grind
    rcases tr with e|u|v
    · exact Or.inl e
    · exact Or.inr (Or.inl ⟨u,(down_iff_l growth shrink arch orig u).mp h⟩)
    · exact Or.inr (Or.inr ⟨v,(up_iff_l growth shrink arch orig v).mp h⟩)
  rintro (rfl|⟨u,v⟩|⟨u,v⟩)
  · exact original_l growth orig
  · exact v.down_l shrink orig u
  · exact up_l v shrink orig u

/-- 可达一个严格较小的目标，就可达每个严格较小目标。 -/
theoremₛ lower_ray_l (growth : Front_l b) (shrink : Shrink_l M) (arch : Arch_l M)
    (orig : Limit_l (total_l a) L) (h : Attains_l b a T) (l : T < L) :
    ∀ U, U < L → Attains_l b a U :=
  fun _ u => ((down_iff_l growth shrink arch orig l).mp h).down_l shrink orig u

end YesMetaZFC.SetTheory.Supertasks.Arrival

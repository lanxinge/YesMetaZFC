import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Restriction

/-! # 在固定泛型中决定全部旧前缀与新函数 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset

open InnerModel
universe v
variable {B R b κ X C p : M.Domain} {U : M.Domain → Prop}
variable {z : M.Models ZF} {e : M.Domain → Name_quot_l M B R B U}
local_alias "E" => extension_l M z B R B U
local_alias "K" => kpair_interpretation_l M z.1 (KP.exists_pair (ZF.modelsKP z))

/-- 相对于给定地嵌入，每个指定集合上的限制均为旧图，整图不为旧对象。 -/
defₛ Cuts_l {N : Structure.{v}} (M : Structure.{u}) (I : kpair_convention_l.Interpretation N)
    (j : M.Domain → N.Domain) (κ : M.Domain) (f : N.Domain) : Prop :=
  (∀ d, M.mem d κ → ∃ g, N.IsRestrictionOf I (j g) f (j d)) ∧ ¬∃ g, j g = f

/-- 固定名称时，先一次性区分整段已决定、某个测试集永远不能决定、
以及该条件本身迫使新鲜性。测试集合属于地面模型。 -/
theoremₛ test_l (z : M.Models ZF) (O : Lv_order_d M B R) (G : Generic_d M B R B U)
    (c : Lv_rows_d M B κ X C p) (m : U p) (K : M.Domain) :
    ∃ Q, U Q ∧ Q ⊑ p ∧ (Lc_dec_d M C Q κ ∨
      (∃ d, M.mem d K ∧ Lv_new_d M B C Q d) ∨ Lv_gap_d M B κ K X C Q) := by
  letₛ D := ⟪Q ∈ B | Q ⊆ p ∧ (Lc_dec_d(C, Q, κ) ∨
    (∃ d ∈ K, Lv_new_d(B, C, Q, d)) ∨ Lv_gap_d(B, κ, K, X, C, Q))⟫
  obtain ⟨q, h, w⟩ := O.meet_l z G m (D := D) (by
    intro T t l
    by_cases n : Lv_new_d M B C T κ
    · by_cases s : ∀ d, M.mem d K → Lv_old_d M B C T d
      · exact ⟨T, t, sub_refl_l _, (hD T).mpr ⟨t, l, Or.inr (Or.inr ⟨c.mono t l, s, n⟩)⟩⟩
      · apply Classical.byContradiction
        intro none
        apply s
        intro d hd Q q u
        apply Classical.byContradiction
        intro fail
        have v : Lv_new_d M B C Q d := fun S y o g => fail ⟨S, y, o, g⟩
        exact none ⟨Q, q, u, (hD Q).mpr ⟨q, sub_trans_l u l, Or.inr (Or.inl ⟨d, hd, v⟩)⟩⟩
    · apply Classical.byContradiction
      intro none
      exact n (fun Q q u a => none ⟨Q, q, u, (hD Q).mpr ⟨q, sub_trans_l u l, Or.inl a⟩⟩))
  exact ⟨q, h, ((hD q).mp w).2⟩

namespace World
variable (W : World z B R U b e)
local_alias "K'" => InnerModel.kp_pair_l (ZF.modelsKP W.zf)
include W
variable {f : Name_quot_l M B R B U}
variable (A : Reads (B := B) (R := R) z U e κ X C p f)
include A

theoremₛ gap_iff_l {K : M.Domain} (sub : ∀ d, M.mem d K → d ⊑ κ) :
    Cuts_l M (N := E) (K') e K f ↔ ∃ Q, U Q ∧ Q ⊑ p ∧ Lv_gap_d M B κ K X C Q := by
  constructor
  · rintro ⟨old, new⟩
    obtain ⟨Q, h, u, test⟩ := test_l z W.order W.generic A.rows A.accepted K
    rcases test with d | ⟨i, m, n⟩ | good
    · exact (new ((W.whole_iff_l A).mpr ⟨Q, h, u, d⟩)).elim
    · obtain ⟨P, g, _, d⟩ := (W.old_iff_l A (sub i m)).mp (old i m)
      obtain ⟨S, v, l, r⟩ := W.order.directed_l W.generic h g
      have b := (W.generic.proper _ v).1
      exact (n S b l (fun j hj => (d j hj).imp fun x y =>
        A.rows.down (W.generic.proper _ g).1 b r y)).elim
    · exact ⟨Q, h, u, good⟩
  · rintro ⟨Q, h, u, _, all, n⟩
    constructor
    · intro i m
      apply (W.old_iff_l A (sub i m)).mpr
      letₛ D := ⟪P ∈ B | P ⊆ Q ∧ Lc_dec_d(C, P, i)⟫
      obtain ⟨P, g, t⟩ := W.order.meet_l z W.generic h (D := D) (by
        intro V v j
        obtain ⟨S, y, w, d⟩ := all i m V v j
        exact ⟨S, y, w, (hD S).mpr ⟨y, sub_trans_l w j, d⟩⟩)
      obtain ⟨_, l, d⟩ := (hD P).mp t
      exact ⟨P, g, sub_trans_l l u, d⟩
    · intro a
      obtain ⟨V, v, _, d⟩ := (W.whole_iff_l A).mp a
      obtain ⟨P, hp, l, r⟩ := W.order.directed_l W.generic h v
      have b := (W.generic.proper _ hp).1
      exact n P b l (fun i hi => (d i hi).imp fun x y =>
        A.rows.down (W.generic.proper _ v).1 b r y)

theoremₛ cuts_iff_l (ord : M.IsOrdinal κ) :
    Cuts_l M (N := E) (K') e κ f ↔ ∃ Q, U Q ∧ Q ⊑ p ∧ Lv_fresh_d M B κ X C Q :=
  W.gap_iff_l A ord.transitive

end World

end YesMetaZFC.Model.Forcing.Internal.Laver

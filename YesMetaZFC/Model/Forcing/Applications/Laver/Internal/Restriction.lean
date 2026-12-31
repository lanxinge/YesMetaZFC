import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Read

/-! # 旧限制图与同一泛型内的同时决定 -/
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

defₛ Fixed_l (M : Structure.{u}) (U : M.Domain → Prop) (C p d : M.Domain) : Prop :=
  ∃ Q, U Q ∧ M.MemberSubset Q p ∧ Lc_dec_d M C Q d

namespace World
variable (W : World z B R U b e)
local_alias "K'" => InnerModel.kp_pair_l (ZF.modelsKP W.zf)
include W
variable {f : Name_quot_l M B R B U}
variable (A : Reads (B := B) (R := R) z U e κ X C p f)
include A

/-- 泛型中某一条件同时决定 d 上的各位时，在地面分离出整段图。 -/
theoremₛ fixed_old_l {d} (h : Fixed_l M U C p d) :
    ∃ g, (E).IsRestrictionOf (K') (e g) f (e d) := by
  obtain ⟨Q, m, l, dec⟩ := h
  have fn := fn0_function_l (ZF.modelsKP W.zf) A.fn
  letₛ G := ⟪i, x ∈ (d ∪ X as Y) | i ∈ d ∧ x ∈ X ∧ Lc_val_d(C, Q, i, x)⟫ using K with hG, graph
  have rel : ∀ a, M.mem a G → ∃ i x, KPair_d M a i x := hG.1
  refine ⟨G, ?_, ?_⟩
  · intro v hv
    obtain ⟨a, u, rfl⟩ := (W.full _ _).mp hv
    obtain ⟨i, x, y⟩ := rel a u
    exact ⟨e i, e x, image_kpair_l (N := E) e W.full y⟩
  · intro a y
    rw [show (E).PairMember (K') a y (e G) ↔ _ from
      image_entries_l (N := E) e W.full rel a y]
    constructor
    · rintro ⟨i, x, v, rfl, rfl⟩
      obtain ⟨_, _, u, _, t⟩ := (graph i x).mp v
      exact ⟨(W.member_l _ _).mp u, (A.entry i x).mp ⟨Q, m, t⟩⟩
    · rintro ⟨h, v⟩
      obtain ⟨i, u, rfl⟩ := (W.full _ _).mp h
      obtain ⟨x, t⟩ := dec i u
      have hx := ((A.rows.2.2 Q (W.generic.proper _ m).1 l).1 i x t).2
      have e' := fn.1.2 (e i) (e x) y ((A.entry i x).mp ⟨Q, m, t⟩) v
      exact ⟨i, x, (graph i x).mpr ⟨(hY i).mpr (Or.inl u), (hY x).mpr (Or.inr hx), u, hx, t⟩, rfl, e'⟩

/-- 一个旧限制图给出一个内部稠密要求。若选中的条件与旧图分歧，
则同一个泛型会在某一输入处接受两个不同输出。 -/
theoremₛ old_fixed_l {d} (sub : d ⊑ κ) {g}
    (h : (E).IsRestrictionOf (K') (e g) f (e d)) : Fixed_l M U C p d := by
  letₛ D := ⟪Q ∈ B | Q ⊆ p ∧ (Lc_dec_d(C, Q, d) ∨
    ∃ i ∈ d, ∃ x y, entry_sat_l(i, x, g) ∧ Lc_val_d(C, Q, i, y) ∧
      ¬ x = y)⟫
  have match' (i) (hi : M.mem i d) (x) :
      Entry_d M i x g ↔ Seen_l M U C i x := by
    exact (W.entry_l _ _ _).trans ((h.2 (e i) (e x)).trans
      ⟨fun a => (A.entry i x).mpr a.2, fun a => ⟨(W.member_l _ _).mp hi, (A.entry i x).mp a⟩⟩)
  have row := A.rows
  have G := W.generic
  obtain ⟨Q, m, y⟩ := W.order.meet_l z G A.accepted (D := D) (by
    intro T b l
    by_cases now : Lc_dec_d M C T d
    · exact ⟨T, b, sub_refl_l _, (hD T).mpr ⟨b, l, Or.inl now⟩⟩
    apply Classical.byContradiction
    intro bad
    apply now
    intro i hi
    obtain ⟨x, hx, u⟩ := row.seen_total_l W.order G A.accepted z i (sub i hi)
    refine ⟨x, ?_⟩
    apply Classical.byContradiction
    intro n
    obtain ⟨S, s, e', v, a, ne⟩ := (row.mono b l).other_l (sub i hi) hx n
    exact bad ⟨S, s, e', (hD S).mpr ⟨s, sub_trans_l e' l,
      Or.inr ⟨i, hi, x, v, (match' i hi x).mpr u, a, Ne.symm ne⟩⟩⟩)
  obtain ⟨_, l, w⟩ := (hD Q).mp y
  rcases w with a | ⟨i, hi, x, v, t, u, ne⟩
  · exact ⟨Q, m, l, a⟩
  · exact (ne (row.seen_unique_l W.order G A.accepted ((match' i hi x).mp t) ⟨Q, m, u⟩)).elim

theoremₛ old_iff_l {d} (sub : d ⊑ κ) :
    (∃ g, (E).IsRestrictionOf (K') (e g) f (e d)) ↔ Fixed_l M U C p d :=
  ⟨fun ⟨_, h⟩ => W.old_fixed_l A sub h, W.fixed_old_l A⟩

theoremₛ whole_iff_l :
    (∃ g, e g = f) ↔ Fixed_l M U C p κ := by
  have fn := fn0_function_l (ZF.modelsKP W.zf) A.fn
  rw [← W.old_iff_l A (sub_refl_l κ)]
  apply exists_congr
  intro g
  constructor
  · intro h
    rw [h]
    exact ⟨fn.1.1, fun _ _ => ⟨fun k => ⟨fn.input_mem_of_pairMember k, k⟩, And.right⟩⟩
  · intro h
    refine Structure.IsSetRelation.eq_of_pairMember_iff W.zf.1 h.1 fn.1.1 ?_
    exact fun i x => (h.2 i x).trans
      ⟨And.right, fun k => ⟨fn.input_mem_of_pairMember k, k⟩⟩

end World

end YesMetaZFC.Model.Forcing.Internal.Laver

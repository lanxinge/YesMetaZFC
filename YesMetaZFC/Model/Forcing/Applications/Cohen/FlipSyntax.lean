import YesMetaZFC.Model.Forcing.Applications.Cohen.Presentation
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 指定坐标集上的 Cohen 位翻转

S 中的坐标交换 o、l，S 外的坐标保持原值。S 是任意内部集合，不要求它在外部
有限；有限性只施加于条件本身。逐条目翻转及整个条件的像均给出实际原公式。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

set_predicate Cflip_val_d / cflip_val_m (S o l a b c) in M :=
  ⟪a ∈ S ∧ (Formula.satisfies_extensionalEq_iff_eq(b, o) ∧ Formula.satisfies_extensionalEq_iff_eq(c, l) ∨
    Formula.satisfies_extensionalEq_iff_eq(b, l) ∧ Formula.satisfies_extensionalEq_iff_eq(c, o)) ∨ ¬ a ∈ S ∧
    Formula.satisfies_extensionalEq_iff_eq(c, b)⟫


set_predicate Cflip_pair_d / cflip_pair_m (S o l v w) in M :=
  ⟪∃ a, ∃ b, ∃ c, kpair_sat_l(v, a, b) ∧ kpair_sat_l(w, a, c) ∧ cflip_val_sat_l(S, o, l, a, b, c)⟫


set_predicate Cflip_d / cflip_m (S o l p q) in M :=
  ⟪(∀ v ∈ q, ∃ a b, kpair_sat_l(v, a, b)) ∧ (∀ v, v ∈ q ↔ (∃ w, w ∈ p ∧ cflip_pair_sat_l(S, o, l, w, v)))⟫


variable {S o l a b c d v w t p q : M.Domain}

theorem cflip_val_symm_l (h : Cflip_val_d S o l a b c) : Cflip_val_d S o l a c b := by
  rcases h with ⟨ha, ⟨hb, hc⟩ | ⟨hb, hc⟩⟩ | ⟨ha, hc⟩
  · exact Or.inl ⟨ha, Or.inr ⟨hc, hb⟩⟩
  · exact Or.inl ⟨ha, Or.inl ⟨hc, hb⟩⟩
  · exact Or.inr ⟨ha, hc.symm⟩

theorem cflip_val_unique_l (h : Cflip_val_d S o l a b c) (k : Cflip_val_d S o l a b d) : c = d := by
  rcases h with ⟨ha, ⟨hb, hc⟩ | ⟨hb, hc⟩⟩ | ⟨ha, hc⟩ <;>
    rcases k with ⟨ka, ⟨kb, kd⟩ | ⟨kb, kd⟩⟩ | ⟨ka, kd⟩
  · exact hc.trans kd.symm
  · exact hc.trans (kb.symm.trans (hb.trans kd.symm))
  · exact False.elim (ka ha)
  · exact hc.trans (kb.symm.trans (hb.trans kd.symm))
  · exact hc.trans kd.symm
  · exact False.elim (ka ha)
  · exact False.elim (ha ka)
  · exact False.elim (ha ka)
  · exact hc.trans kd.symm

theorem cflip_val_total_l {Y} (hY : Pair_d M Y o l) (hb : M.mem b Y) (S a : M.Domain) :
    ∃ c, M.mem c Y ∧ Cflip_val_d S o l a b c := by
  classical
  by_cases ha : M.mem a S
  · rcases (hY b).mp hb with rfl | rfl
    · exact ⟨l, (hY l).mpr (Or.inr rfl), Or.inl ⟨ha, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨o, (hY o).mpr (Or.inl rfl), Or.inl ⟨ha, Or.inr ⟨rfl, rfl⟩⟩⟩
  · exact ⟨b, hb, Or.inr ⟨ha, rfl⟩⟩

theorem cflip_val_target_l {Y} (hY : Pair_d M Y o l) (hb : M.mem b Y)
    (h : Cflip_val_d S o l a b c) : M.mem c Y := by
  rcases h with ⟨_, ⟨_, hc⟩ | ⟨_, hc⟩⟩ | ⟨_, hc⟩
  · exact (hY c).mpr (Or.inr hc)
  · exact (hY c).mpr (Or.inl hc)
  · exact hc.symm ▸ hb

theorem cflip_pair_symm_l (h : Cflip_pair_d S o l v w) : Cflip_pair_d S o l w v :=
  h.elim fun a ⟨b, c, hv, hw, h⟩ => ⟨a, c, b, hw, hv, cflip_val_symm_l h⟩

theorem cflip_pair_unique_l (hE : Extensional M)
    (h : Cflip_pair_d S o l v w) (k : Cflip_pair_d S o l v t) : w = t := by
  obtain ⟨a, b, c, hv, hw, h⟩ := h
  obtain ⟨a', b', d, hv', ht, k⟩ := k
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M hv hv'
  exact kpair_unique_l M hE ((cflip_val_unique_l h k) ▸ hw) ht

theorem cflip_unique_l (hE : Extensional M) {r} (h : Cflip_d S o l p q) (k : Cflip_d S o l p r) : q = r :=
  hE.eq_of_same_members q r (fun v => (h.2 v).trans (k.2 v).symm)

/-- 逐条目刻画把集合像转换为有限部分函数可直接消费的值关系。 -/
theorem cflip_entry_l (hE : Extensional M) (hP : ∀ a b, ∃ p, Pair_d M p a b)
    (h : Cflip_d S o l p q) (a c) :
    Entry_d M a c q ↔ ∃ b, Entry_d M a b p ∧ Cflip_val_d S o l a b c := by
  constructor
  · rintro ⟨v, hv, hvq⟩
    obtain ⟨w, hwp, a', b, c', hw, hv', hh⟩ := (h.2 v).mp hvq
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hv hv'
    exact ⟨b, ⟨w, hw, hwp⟩, hh⟩
  · rintro ⟨b, ⟨w, hw, hwp⟩, hh⟩
    obtain ⟨v, hv⟩ := (kpair_interpretation_l M hE hP).total a c
    exact ⟨v, hv, (h.2 v).mpr ⟨w, hwp, a, b, c, hw, hv, hh⟩⟩

end YesMetaZFC.Model.Forcing.Internal

import YesMetaZFC.SetTheory.InnerModel.Order.Relation
import YesMetaZFC.SetTheory.InnerModel.Order.Image
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Step

section _merged_0_Append
/-! # 保留旧序并追加新对象

两个集合可以重叠；交叠对象只保留在旧部分，新部分为 Y\V。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def Rw_append_d (V R S x y : M.Domain) : Prop :=
  (M.mem x V ∧ (¬ M.mem y V ∨ Rd_entry_d x y R)) ∨ (¬ M.mem x V ∧ ¬ M.mem y V ∧ Rd_entry_d x y S)
noncomputable def rw_append_s : Delta0BinarySchema 3 where
  code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] .disj (.conj (.mem (.bound 1) (.bound 2))
    (.disj (.neg (.mem .newest (.bound 2))) (rd_entry0_m (.bound 1) .newest (.bound 3))))
    (.conj (.neg (.mem (.bound 1) (.bound 2)))
      (.conj (.neg (.mem .newest (.bound 2))) (rd_entry0_m (.bound 1) .newest (.bound 4))))
  delta0 := deltaₛ .disj (.conj (.mem _ _) (.disj (.neg (.mem _ _)) (rd_entry0_delta_l ..)))
    (.conj (.neg (.mem _ _)) (.conj (.neg (.mem _ _)) (rd_entry0_delta_l ..)))
theorem rw_append_sat_l (hE : Extensional M) (ρ : Env M 3) (x y : M.Domain) :
    rw_append_s.toBinarySchema.denote ρ x y ↔ Rw_append_d (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) x y := by
  simp only [schema_eval, rw_append_s, Rw_append_d, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_neg_iff, Formula.satisfies_mem_iff, rd_entry0_sat_l hE]; rfl

noncomputable def Rw_end_d (U R V S : M.Domain) : Prop := M.MemberSubset U V ∧
  ∀ x y, M.mem y U → (Rd_entry_d x y S ↔ M.mem x U ∧ Rd_entry_d x y R)
theorem rw_end_refl_l {U R : M.Domain} (hr : ∀ x y, Rd_entry_d x y R → M.mem x U ∧ M.mem y U) : Rw_end_d U R U R :=
  ⟨fun _ h => h, fun x y _ => ⟨fun h => ⟨(hr x y h).1, h⟩, And.right⟩⟩
theorem rw_end_trans_l {U R V S W T : M.Domain} (h : Rw_end_d U R V S) (g : Rw_end_d V S W T) : Rw_end_d U R W T := by
  refine ⟨fun x hx => g.1 x (h.1 x hx), fun x y hy => ?_⟩
  rw [g.2 x y (h.1 y hy), h.2 x y hy]
  exact ⟨fun ⟨_, h⟩ => h, fun hx => ⟨h.1 x hx.1, hx⟩⟩

theorem rw_append_old_l {V R S x y : M.Domain} (hy : M.mem y V) : Rw_append_d V R S x y ↔ M.mem x V ∧ Rd_entry_d x y R := by
  refine ⟨?_, fun h => Or.inl ⟨h.1, Or.inr h.2⟩⟩
  rintro (⟨hx, h⟩ | ⟨_, hn, _⟩)
  · exact ⟨hx, h.elim (fun hn => (hn hy).elim) id⟩
  · exact (hn hy).elim

theorem rw_append_exists_l (hKP : M.Models KP) (V R Y S : M.Domain) :
    ∃ W T, M.IsUnionOfTwo W V Y ∧ Rw_rel_d (Rw_append_d V R S) W T := by
  obtain_dep ⟨W, hw⟩ := KP.exists_unionOfTwo hKP V Y
  let ρ : Env M 3 := ⟨Fin.cases V (Fin.cases R (fun _ => S)), fun _ => V⟩
  obtain_dep ⟨T, ht⟩ := rw_rel_exists_l hKP rw_append_s ρ W
  exact ⟨W, T, hw, fun p => (ht p).trans (exists_congr fun x => and_congr_right fun _ =>
    exists_congr fun y => and_congr_right fun _ => and_congr_right fun _ => rw_append_sat_l hKP.1 ρ x y)⟩

theorem rw_append_end_l (hKP : M.Models KP) {V R Y S W T : M.Domain}
    (hw : M.IsUnionOfTwo W V Y) (ht : Rw_rel_d (Rw_append_d V R S) W T) : Rw_end_d V R W T := by
  refine ⟨fun x hx => (hw x).mpr (Or.inl hx), fun x y hy => ?_⟩
  rw [ht.entry_l hKP, rw_append_old_l hy]
  exact ⟨fun h => h.2.2, fun h => ⟨(hw x).mpr (Or.inl h.1), (hw y).mpr (Or.inl hy), h⟩⟩

theorem rw_append_wellorder_l (hKP : M.Models KP) {V R Y S W T : M.Domain}
    (hr : M.IsSetCodedWellOrder (kp_pair_l hKP) R V) (hs : M.IsSetCodedWellOrder (kp_pair_l hKP) S Y)
    (hw : M.IsUnionOfTwo W V Y) (ht : Rw_rel_d (Rw_append_d V R S) W T) :
    M.IsSetCodedWellOrder (kp_pair_l hKP) T W := by
  classical
  have fresh {x} (hx : M.mem x W) (hn : ¬ M.mem x V) : M.mem x Y := ((hw x).mp hx).elim (fun h => (hn h).elim) id
  apply ht.wellorder_l hKP
  · intro x hx h
    rcases h with ⟨hv, hn | he⟩ | ⟨hn, _, he⟩
    · exact hn hv
    · exact hr.linear.2.1.1 x hv he
    · exact hs.linear.2.1.1 x (fresh hx hn) he
  · intro x hx y hy z hz h g
    by_cases hxV : M.mem x V
    · refine Or.inl ⟨hxV, ?_⟩
      by_cases hzV : M.mem z V
      · obtain_dep ⟨hyV, hyz⟩ := (rw_append_old_l hzV).mp g
        exact Or.inr (hr.linear.2.1.2 x hxV y hyV z hzV ((rw_append_old_l hyV).mp h).2 hyz)
      · exact Or.inl hzV
    · obtain ⟨hyV, hxy⟩ : ¬ M.mem y V ∧ Rd_entry_d x y S :=
        h.elim (fun h => (hxV h.1).elim) (fun h => h.2)
      obtain ⟨hzV, hyz⟩ : ¬ M.mem z V ∧ Rd_entry_d y z S :=
        g.elim (fun h => (hyV h.1).elim) (fun h => h.2)
      exact Or.inr ⟨hxV, hzV, hs.linear.2.1.2 x (fresh hx hxV) y (fresh hy hyV) z (fresh hz hzV) hxy hyz⟩
  · intro x hx y hy
    by_cases hxV : M.mem x V <;> by_cases hyV : M.mem y V
    · exact ((hr.linear.2.2 x hxV y hyV).imp_left (hKP.1.eq_of_same_members _ _)).elim Or.inl
        (fun h => h.elim (fun h => Or.inr (Or.inl (Or.inl ⟨hxV, Or.inr h⟩))) (fun h => Or.inr (Or.inr (Or.inl ⟨hyV, Or.inr h⟩))))
    · exact Or.inr (Or.inl (Or.inl ⟨hxV, Or.inl hyV⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hyV, Or.inl hxV⟩))
    · exact ((hs.linear.2.2 x (fresh hx hxV) y (fresh hy hyV)).imp_left (hKP.1.eq_of_same_members _ _)).elim Or.inl
        (fun h => h.elim (fun h => Or.inr (Or.inl (Or.inr ⟨hxV, hyV, h⟩))) (fun h => Or.inr (Or.inr (Or.inr ⟨hyV, hxV, h⟩))))
  · intro X hx hn
    obtain_dep ⟨A, ha⟩ := KP.intersection_exists_d hKP X V
    by_cases hA : ∃ a, M.mem a A
    · obtain_dep ⟨a, haA, hm⟩ := hr.least A (fun a haA => ((ha a).mp haA).2) hA
      obtain_dep ⟨haX, haV⟩ := (ha a).mp haA
      refine ⟨a, haX, fun b hbX => ?_⟩
      by_cases hbV : M.mem b V
      · exact (hm b ((ha b).mpr ⟨hbX, hbV⟩)).elim (fun he => Or.inl (hKP.1.eq_of_same_members _ _ he))
          (fun he => Or.inr (Or.inl ⟨haV, Or.inr he⟩))
      · exact Or.inr (Or.inl ⟨haV, Or.inl hbV⟩)
    · have outside x hxX : ¬ M.mem x V := fun hxV => hA ⟨x, (ha x).mpr ⟨hxX, hxV⟩⟩
      obtain_dep ⟨a, haX, hm⟩ := hs.least X (fun x hxX => fresh (hx x hxX) (outside x hxX)) hn
      exact ⟨a, haX, fun b hbX => (hm b hbX).elim (fun he => Or.inl (hKP.1.eq_of_same_members _ _ he))
        (fun he => Or.inr (Or.inr ⟨outside a haX, outside b hbX, he⟩))⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Append

section _merged_1_Step
/-! # 十三个生成像的规范追加

输入参数始终取自原集合 U，使用原良序 R；已加入的像只改变当前载体和当前序。
因此结果正好是已有的一步 rud 扩张，并且运算优先级由固定菜单确定。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def Rw_add_d (k : Rd_sym) (U R P V S W T : M.Domain) : Prop := ∃ Y Q,
  Rw_image_d k U P Y ∧ Rw_rel_d (Rw_cmp_d k U R P) Y Q ∧ M.IsUnionOfTwo W V Y ∧ Rw_rel_d (Rw_append_d V S Q) W T

theorem rw_add_exists_l (hKP : M.Models KP) (k : Rd_sym) {U R P V S : M.Domain} (hp : Rw_domain_d U P) :
    ∃ W T, Rw_add_d k U R P V S W T := by
  obtain_dep ⟨Y, hy⟩ := rw_image_exists_l hKP k hp
  obtain_dep ⟨Q, hq⟩ := rw_image_rel_exists_l hKP k U R P Y
  obtain_dep ⟨W, T, hw, ht⟩ := rw_append_exists_l hKP V S Y Q
  exact_pack ⟨W, T, Y, Q, hy, hq, hw, ht⟩

theorem rw_add_unique_l (hE : Extensional M) {k U R P V S W T W' T'}
    (h : Rw_add_d (M := M) k U R P V S W T) (g : Rw_add_d k U R P V S W' T') : W = W' ∧ T = T' := by
  obtain_dep ⟨Y, Q, hy, hq, hw, ht⟩ := h
  obtain_dep ⟨Y', Q', hy', hq', hw', ht'⟩ := g
  have he := hE.eq_of_same_members Y Y' (fun x => (hy x).trans (hy' x).symm); subst Y'
  have he := hq.unique_l hE hq'; subst Q'
  have he := hE.eq_of_same_members W W' (fun x => (hw x).trans (hw' x).symm); subst W'
  exact ⟨rfl, ht.unique_l hE ht'⟩

theorem rw_add_mem_l {k U R P V S W T} (h : Rw_add_d (M := M) k U R P V S W T) (x : M.Domain) :
    M.mem x W ↔ M.mem x V ∨ ∃ p, M.mem p P ∧ Rw_fun_d k U p x := by
  obtain_dep ⟨Y, _, hy, _, hw, _⟩ := h
  exact (hw x).trans (or_congr Iff.rfl (hy x))

theorem rw_add_bound_l (hKP : M.Models KP) {k U R P V S W T} (h : Rw_add_d (M := M) k U R P V S W T) :
    ∀ x y, Rd_entry_d x y T → M.mem x W ∧ M.mem y W := by
  obtain_dep ⟨_, _, _, _, _, ht⟩ := h
  exact fun x y h => ⟨((ht.entry_l hKP).mp h).1, ((ht.entry_l hKP).mp h).2.1⟩

theorem rw_add_correct_l (hKP : M.Models KP) {k U R P V S W T}
    (hr : M.IsSetCodedWellOrder (kp_pair_l hKP) R U) (hp : Rw_domain_d U P)
    (hs : M.IsSetCodedWellOrder (kp_pair_l hKP) S V) (h : Rw_add_d k U R P V S W T) :
    M.IsSetCodedWellOrder (kp_pair_l hKP) T W ∧ Rw_end_d V S W T := by
  obtain_dep ⟨Y, Q, hy, hq, hw, ht⟩ := h
  exact ⟨rw_append_wellorder_l hKP hs (rw_image_wellorder_l hKP hr hp hy hq) hw ht, rw_append_end_l hKP hw ht⟩

noncomputable def Rw_fold_d (L : List Rd_sym) (U R P V S W T : M.Domain) : Prop := match L with
  | [] => W = V ∧ T = S
  | k :: L => ∃ A Q, Rw_add_d k U R P V S A Q ∧ Rw_fold_d L U R P A Q W T

theorem rw_fold_exists_l (hKP : M.Models KP) (L : List Rd_sym) {U R P : M.Domain} (hp : Rw_domain_d U P) (V S : M.Domain) :
    ∃ W T, Rw_fold_d L U R P V S W T := by
  induction L generalizing V S with
  | nil => exact ⟨V, S, rfl, rfl⟩
  | cons k L ih =>
    obtain_dep ⟨A, Q, ha⟩ := rw_add_exists_l hKP k (R := R) (V := V) (S := S) hp
    obtain_dep ⟨W, T, ht⟩ := ih A Q
    exact_pack ⟨W, T, A, Q, ha, ht⟩

theorem rw_fold_unique_l (hE : Extensional M) {L U R P V S W T W' T'}
    (h : Rw_fold_d (M := M) L U R P V S W T) (g : Rw_fold_d L U R P V S W' T') : W = W' ∧ T = T' := by
  induction L generalizing V S with
  | nil => exact ⟨h.1.trans g.1.symm, h.2.trans g.2.symm⟩
  | cons k L ih =>
    obtain_dep ⟨A, Q, ha, h⟩ := h
    obtain_dep ⟨A', Q', ha', g⟩ := g
    obtain ⟨rfl, rfl⟩ := rw_add_unique_l hE ha ha'
    exact ih h g

theorem rw_fold_mem_l {L U R P V S W T} (h : Rw_fold_d (M := M) L U R P V S W T) (x : M.Domain) :
    M.mem x W ↔ M.mem x V ∨ ∃ k, k ∈ L ∧ ∃ p, M.mem p P ∧ Rw_fun_d k U p x := by
  induction L generalizing V S with
  | nil => rw [h.1]; simp only [List.not_mem_nil, false_and, exists_false, or_false]
  | cons k L ih =>
    obtain_dep ⟨A, Q, ha, h⟩ := h
    rw [ih h, rw_add_mem_l ha x]
    constructor
    · rintro ((hx | hx) | ⟨j, hj, hx⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨k, List.mem_cons_self .., hx⟩
      · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, hx⟩
    · rintro (hx | ⟨j, hj, hx⟩)
      · exact Or.inl (Or.inl hx)
      · rcases List.mem_cons.mp hj with rfl | hj
        · exact Or.inl (Or.inr hx)
        · exact Or.inr ⟨j, hj, hx⟩

theorem rw_fold_correct_l (hKP : M.Models KP) {L U R P V S W T}
    (hr : M.IsSetCodedWellOrder (kp_pair_l hKP) R U) (hp : Rw_domain_d U P)
    (hs : M.IsSetCodedWellOrder (kp_pair_l hKP) S V)
    (hb : ∀ x y, Rd_entry_d x y S → M.mem x V ∧ M.mem y V) (h : Rw_fold_d L U R P V S W T) :
    M.IsSetCodedWellOrder (kp_pair_l hKP) T W ∧ Rw_end_d V S W T := by
  induction L generalizing V S with
  | nil => obtain ⟨rfl, rfl⟩ := h; exact ⟨hs, rw_end_refl_l hb⟩
  | cons k L ih =>
    obtain_dep ⟨A, Q, ha, h⟩ := h
    have hA := rw_add_correct_l hKP hr hp hs ha
    obtain_dep ⟨hw, he⟩ := ih hA.1 (rw_add_bound_l hKP ha) h
    exact ⟨hw, rw_end_trans_l hA.2 he⟩

noncomputable def Rw_step_d (U R V S : M.Domain) : Prop := ∃ P, Rw_domain_d U P ∧ Rw_fold_d rd_menu_l U R P U R V S

theorem rw_fold_bounded_l {L : List Rd_sym} {U R P V S W T : M.Domain}
    (hb : Rw_bound_d V S) (h : Rw_fold_d L U R P V S W T) : Rw_bound_d W T := by
  induction L generalizing V S with
  | nil => exact h.1.symm ▸ h.2.symm ▸ hb
  | cons k L ih =>
    obtain_dep ⟨A, Q, ⟨Y, Z, _, _, _, hq⟩, hf⟩ := h
    exact ih hq.bounded_l hf
theorem rw_step_exists_l (hKP : M.Models KP) (U R : M.Domain) : ∃ V S, Rw_step_d U R V S := by
  obtain_dep ⟨P, hp⟩ := rd_triples_exists_l hKP U U U
  obtain_dep ⟨V, S, hs⟩ := rw_fold_exists_l hKP rd_menu_l (R := R) hp U R
  exact ⟨V, S, P, hp, hs⟩
theorem rw_step_unique_l (hE : Extensional M) {U R V S V' S'} (h : Rw_step_d (M := M) U R V S)
    (g : Rw_step_d U R V' S') : V = V' ∧ S = S' := by
  obtain_dep ⟨P, hp, h⟩ := h
  obtain_dep ⟨Q, hq, g⟩ := g
  have he := hE.eq_of_same_members P Q (fun p => (hp p).trans (hq p).symm); subst Q
  exact rw_fold_unique_l hE h g

theorem rw_step_carrier_l (hKP : M.Models KP) {U R V S : M.Domain} (h : Rw_step_d U R V S) : Rd_step_d U V := by
  obtain_dep ⟨P, hp, h⟩ := h
  intro x
  rw [rw_fold_mem_l h x]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨k, _, p, _, a, ha, b, hb, c, hc, _, hx⟩
    exact_pack ⟨k, a, b, c, ha, hb, hc, hx⟩
  · rintro ⟨k, a, b, c, ha, hb, hc, hx⟩
    obtain_dep ⟨q, hq⟩ := (kp_pair_l hKP).total b c
    obtain_dep ⟨p, hp'⟩ := (kp_pair_l hKP).total a q
    have ht : Rd_triple_d p a b c := ⟨q, hq, hp'⟩
    exact_pack ⟨k, rd_menu_mem_l k, p, (hp p).mpr ⟨a, ha, b, hb, c, hc, ht⟩, a, ha, b, hb, c, hc, ht, hx⟩

theorem rw_step_correct_l (hKP : M.Models KP) {U R V S : M.Domain}
    (hr : M.IsSetCodedWellOrder (kp_pair_l hKP) R U)
    (hb : ∀ x y, Rd_entry_d x y R → M.mem x U ∧ M.mem y U) (h : Rw_step_d U R V S) :
    Rd_step_d U V ∧ M.IsSetCodedWellOrder (kp_pair_l hKP) S V ∧ Rw_end_d U R V S := by
  obtain_dep ⟨P, hp, hf⟩ := h
  exact ⟨rw_step_carrier_l hKP ⟨P, hp, hf⟩, rw_fold_correct_l hKP hr hp hr hb hf⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Step

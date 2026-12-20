import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFinite
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.FamilyBound

/-! # 三参数截面族对 Jensen 有限基和相对后继的封闭性

测度分支的关系代数和固定谓词分支的内部公式都给出这样的族。
整个推导只用传递性与在较大载体中同时容纳一个有界公式的所有截面。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

/-- 可同时加入给定公式所定义的所有三参数截面的传递集族。 -/
structure Rj_family_d (C : M.Domain → Prop) : Prop where
  trans : ∀ ⦃D⦄, C D → M.TransitiveSet D
  form : ∀ ⦃D⦄, C D → ∀ ⦃φ : Formula 1 4⦄, φ.IsDelta0 → φ.FreeClosed →
    ∀ F : M.Domain → M.Domain → M.Domain → M.Domain → Prop,
    (∀ ρ : Env M 4, Formula.satisfies ρ φ ↔ F (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3)) →
    ∃ E, C E ∧ M.MemberSubset D E ∧
      ∀ x y z w, M.mem x D → M.mem y D → M.mem z D → M.MemberSubset w D →
        (∀ u, M.mem u D → (M.mem u w ↔ F x y z u)) → M.mem w E

variable (l : M.Models KP) in
private set_predicate Rj_micro_member_d / rj_micro_member_m (S W y) in M using l, l.1 :=
  ⟪y ∈ S ∨ rd_value_sat_l(S,y) ∨ ∃ x ∈ S, Ra_cut_d(W,x,y)⟫

private theoremₛ rj_micro_member_delta_l {n} (S W y : Term n) : (rj_micro_member_m S W y).IsDelta0 :=
  .disj (.mem ..) (.disj (rd_value_delta_l ..) (.existsMem _ (ra_cut_delta_l ..)))

namespace Rj_family_d
variable {C : M.Domain → Prop} {D : M.Domain} (k : M.Models KP) (t : Rj_family_d C) (cd : C D)
include k t cd

/-- 先添入原参数本身，作为下一轮的一个输入。 -/
theoremₛ successor_l {x y} (xd : M.mem x D) (sy : M.SuccessorOf y x) :
    ∃ E, C E ∧ M.MemberSubset D E ∧ M.mem y E := by
  let φ : Formula 1 4 := .disj (.mem (.bound 3) (.bound 0)) (Formula.extensionalEq (.bound 3) (.bound 0))
  obtain_dep ⟨E,ce,sub,add⟩ := t.form cd (φ := φ) (.disj (.mem ..) (.atom ..))
    ⟨⟨rfl,rfl⟩,(Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩⟩
    (fun a _ _ u => M.mem u a ∨ u = a) (fun ρ =>
      or_congr Iff.rfl (Formula.satisfies_extensionalEq_iff_eq k.1 ρ (.bound 3) (.bound 0)))
  have read z : M.mem z y ↔ M.mem z x ∨ z = x :=
    (sy z).trans (or_congr_right ⟨k.1.eq_of_same_members _ _,fun e => e ▸ fun _ => Iff.rfl⟩)
  refine ⟨E,ce,sub,add x x x y xd xd xd ?_ (fun z _ => read z)⟩
  exact fun z zy => ((read z).mp zy).elim (t.trans cd _ xd z) (fun e => e.symm ▸ xd)

/-- 给定一个函数符号，同时加入所有成员已在原载体中的输出。 -/
theoremₛ rud_l (r : Rd_sym) :
    ∃ E, C E ∧ M.MemberSubset D E ∧
      ∀ a b c x, M.mem a D → M.mem b D → M.mem c D → M.MemberSubset x D → Rd_fun_d r a b c x → M.mem x E := by
  let φ : Formula 1 4 := rd_member_m r (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  obtain_dep ⟨E, ce, sub, add⟩ := t.form cd (φ := φ) (rd_member_delta_l ..)
    (rd_member_closed_l _ _ _ _ _ rfl rfl rfl rfl) (Rd_mem_d r) (fun ρ => rd_member_sat_l k ρ r _ _ _ _)
  exact ⟨E, ce, sub, fun a b c x ha hb hc xd val =>
    add a b c x ha hb hc xd (fun u _ => val u)⟩

theoremₛ pairs_l : ∃ E, C E ∧ Rd_pair_step_d D E := by
  obtain_dep ⟨E, ce, sub, add⟩ := t.rud_l k cd .pair
  refine ⟨E, ce, sub, fun a b p ha hb pair => add a b a p ha hb ha ?_ pair⟩
  intro x xp
  exact ((pair x).mp xp).elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)

theoremₛ bound_l :
    ∃ E, C E ∧ M.MemberSubset D E ∧
      ∀ r a b c x, M.mem a D → M.mem b D → M.mem c D → Rd_fun_d r a b c x → M.MemberSubset x E := by
  obtain_dep ⟨D₁, c₁, p₁⟩ := t.pairs_l k cd
  obtain_dep ⟨D₂, c₂, p₂⟩ := t.pairs_l k c₁
  obtain_dep ⟨D₃, c₃, p₃⟩ := t.pairs_l k c₂
  obtain_dep ⟨D₄, c₄, p₄⟩ := t.pairs_l k c₃
  obtain_dep ⟨E, ce, sub, add⟩ := t.rud_l k c₄ .fiber
  have old : M.MemberSubset D D₄ := fun x hx => p₄.1 x (p₃.1 x (p₂.1 x (p₁.1 x hx)))
  have tr := t.trans cd
  have fibres a b x (ha : M.mem a D) (hb : M.mem b D) (hx : Rd_fiber_d a b x) : M.mem x E :=
    add a b a x (old a ha) (old b hb) (old a ha)
      (fun y hy => old y (rd_entry_transitive_l tr ha ((hx y).mp hy)).1) hx
  have bound := rd_output_bound_l tr p₁ p₂ p₃ p₄ sub fibres
  exact ⟨E, ce, fun x hx => sub x (old x hx), fun r a b c x ha hb hc h y hy =>
    bound r a b c y ha hb hc ((h y).mp hy)⟩

/-- 归纳只遍历固定的十三个符号。各次加入针对原载体中的所有参数，
后续载体的增大不改变已得到的输出。 -/
theoremₛ values_l :
    ∃ E, C E ∧ M.MemberSubset D E ∧ ∀ x, Rd_value_d D x → M.mem x E := by
  obtain_dep ⟨B, cb, db, bound⟩ := t.bound_l k cd
  have go (s : List Rd_sym) : ∃ E, C E ∧ M.MemberSubset B E ∧
      ∀ r, r ∈ s → ∀ a b c x, M.mem a D → M.mem b D → M.mem c D → Rd_fun_d r a b c x → M.mem x E := by
    induction s with
    | nil => exact ⟨B, cb, fun _ h => h, fun _ h => (List.not_mem_nil h).elim⟩
    | cons r s ih =>
      obtain_dep ⟨T, ct, bt, prev⟩ := ih
      obtain_dep ⟨E, ce, te, add⟩ := t.rud_l k ct r
      have dt : M.MemberSubset D T := fun x xd => bt x (db x xd)
      refine ⟨E, ce, fun x xb => te x (bt x xb), ?_⟩
      intro q hq a b c x ha hb hc val
      rcases List.mem_cons.mp hq with rfl | hs
      · exact add a b c x (dt a ha) (dt b hb) (dt c hc)
          (fun y hy => bt y (bound _ a b c x ha hb hc val y hy)) val
      · exact te x (prev _ hs a b c x ha hb hc val)
  obtain_dep ⟨E, ce, be, all⟩ := go rd_menu_l
  refine ⟨E, ce, fun x xd => be x (db x xd), ?_⟩
  rintro x ⟨r, a, b, c, ha, hb, hc, val⟩
  balance [all, rd_menu_mem_l]

/-- 先收集有限基的所有输出，再同时加入每个输入的谓词截面。
最后由有界分离加入完整的后继集，作为下轮的单个参数。 -/
theoremₛ step_l {S W T} (sd : M.mem S D) (wd : M.mem W D) (st : Ra_step_d W S T) :
    ∃ E, C E ∧ M.mem T E := by
  obtain_dep ⟨B, cb, db, vals⟩ := t.values_l k cd
  have sb := db S sd
  have wb := db W wd
  let cut : Formula 1 4 := .conj (.mem (.bound 3) (.bound 0)) (.mem (.bound 3) (.bound 1))
  obtain_dep ⟨V, cc, bc, trace⟩ := t.form cb (φ := cut) (.conj (.mem ..) (.mem ..))
    ⟨⟨rfl,rfl⟩,rfl,rfl⟩ (fun x y _ u => M.mem u x ∧ M.mem u y)
    (fun _ => by simp only [cut, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff]; rfl)
  have tc : M.MemberSubset T V := by
    intro y yt
    rcases (st y).mp yt with ys | ⟨r, a, b, c, ha, hb, hc, val⟩ | ⟨x, xs, xy⟩
    · exact bc _ (t.trans cb S sb _ ys)
    · exact bc _ (vals y ⟨r, a, b, c, t.trans cd S sd _ ha, t.trans cd S sd _ hb, t.trans cd S sd _ hc, val⟩)
    · have xb := t.trans cb S sb x xs
      exact trace x W W y xb wb wb (fun u uy => t.trans cb x xb u (xy.1 u uy).1) (fun _ _ => ra_cut_iff_l.mp xy _)
  let φ : Formula 1 4 := rj_micro_member_m (.bound 0) (.bound 1) (.bound 3)
  obtain_dep ⟨E, ce, _, add⟩ := t.form cc (φ := φ) (rj_micro_member_delta_l ..)
    (rj_micro_member_m_freeClosed _ _ _ rfl rfl rfl) (fun s w _ y => Rj_micro_member_d s w y)
    (fun ρ => rj_micro_member_sat_l k ρ _ _ _)
  exact ⟨E, ce, add S W S T (bc _ sb) (bc _ wb) (bc _ sb) tc (fun y _ => st y)⟩

/-- 若实际使用的传递输入 S 在某个载体中有谓词迹，整轮输出也可放入一个载体。
直接用 A 作迹和只取 A ∩ S 都满足这个条件。 -/
theoremₛ micro_l {A U V} (ud : M.mem U D) (tr : M.TransitiveSet U)
    (trace : ∀ ⦃B S⦄, C B → M.mem S B → M.TransitiveSet S →
      ∃ E W, C E ∧ M.mem S E ∧ M.mem W E ∧ ∀ z, M.mem z S → (M.mem z W ↔ M.mem z A))
    (st : Ra_micro_d A U V) : ∃ E, C E ∧ M.mem V E := by
  obtain_dep ⟨S,su,step⟩ := (ra_micro_iff_l k).mp st
  obtain_dep ⟨B,cb,_,sb⟩ := t.successor_l k cd ud su
  have ts := ra_succ_trans_l k.1 tr su
  obtain_dep ⟨E,W,ce,se,we,agree⟩ := trace cb sb ts
  refine t.step_l k ce se we ?_
  intro y
  refine (step y).trans (or_congr_right (or_congr_right (exists_congr fun x => and_congr_right fun xs => ?_)))
  rw [ra_cut_iff_l,ra_cut_iff_l]
  exact forall_congr' fun z => iff_congr Iff.rfl (and_congr_right fun zx => (agree z (ts x xs z zx)).symm)

end Rj_family_d

/-- 按背景模型自己的自然数归纳，每个微层作为一个元素被命名。
最终的并层只要求它的每个成员各有一个名字。 -/
theoremₛ Rj_family_d.cover_l (Z : M.Models ZF) {C : M.Domain → Prop} {ω A X Y x}
    (t : Rj_family_d C) (hw : M.IsOmega ω) (tr : M.TransitiveSet X)
    (base : ∃ D, C D ∧ M.mem X D)
    (trace : ∀ ⦃B S⦄, C B → M.mem S B → M.TransitiveSet S →
      ∃ E W, C E ∧ M.mem S E ∧ M.mem W E ∧ ∀ z, M.mem z S → (M.mem z W ↔ M.mem z A))
    (sep : ∀ F, ∃ P, ∀ i, M.mem i P ↔ M.mem i ω ∧ ∀ S, Rd_entry_d i S F → ∃ D, C D ∧ M.mem S D)
    (step : Ja_step_d A X Y) (xy : M.mem x Y) : ∃ D, C D ∧ M.mem x D := by
  obtain_dep ⟨_,F,fn,start,next,inside,_,cover⟩ := ja_step_finite_l Z hw tr step
  have all := hw.induction (fun i => ∀ S, Rd_entry_d i S F → ∃ D, C D ∧ M.mem S D)
    (sep F) (by
      intro e empty S es
      exact fn.1.2 e X S (start e empty) es ▸ base) (by
      intro i iw ih j ij S js
      obtain_dep ⟨U,_,iu⟩ := fn.2.2 i iw
      obtain_dep ⟨D,cd,ud⟩ := ih U iu
      exact t.micro_l (ZF.modelsKP Z) cd ud (inside i U iu).2 trace (next i j U S ij iu js))
  obtain_dep ⟨i,S,row,xs⟩ := (cover x).mp xy
  obtain_dep ⟨D,cd,sd⟩ := all i (fn.input_mem_of_pairMember row) S row
  exact ⟨D,cd,t.trans cd S sd x xs⟩

end YesMetaZFC.SetTheory.InnerModel

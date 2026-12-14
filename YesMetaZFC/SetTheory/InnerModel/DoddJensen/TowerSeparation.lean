import YesMetaZFC.SetTheory.InnerModel.DoddJensen.TowerFormula
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.TowerRecovery

/-! # 同时实现三参数的有界分离及测度截取
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ L U δ V j X Y H : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {D : M.Domain} (t : Dj_tower_d k ω κ L U δ V j X Y H) (cd : Dj_coded_d k ω L δ j H D)
include t cd

namespace Dj_coded_d

/-- 把三个参数的标签装入一个有序三元组。一个扩张同时容纳全部参数组合的截面。 -/
theoremₛ form_l {φ} (d : φ.IsDelta0) (c : φ.FreeClosed)
    (F : M.Domain → M.Domain → M.Domain → M.Domain → Prop)
    (read : ∀ ρ : Env M 4, Formula.satisfies ρ φ ↔ F (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3)) :
    ∃ E, Dj_coded_d k ω L δ j H E ∧ M.MemberSubset D E ∧
      ∀ x y z w, M.mem x D → M.mem y D → M.mem z D → M.MemberSubset w D →
        (∀ u, M.mem u D → (M.mem u w ↔ F x y z u)) → M.mem w E := by
  obtain ⟨h⟩ := cd.chart_l Z
  obtain_dep ⟨l, r, hl, hr, pair⟩ := t.split_l Z
  let ρ (a b : M.Domain) : Env M 4 :=
    ⟨Fin.cases (h.π (l a)) (Fin.cases (h.π (l (r a))) (Fin.cases (h.π (r (r a))) (fun _ => h.π b))), fun _ => L⟩
  have rel := t.bind_l Z (fun a b => Formula.satisfies (ρ a b) φ) (by
    intro f g hf hg
    refine h.delta_l Z t d c (v := fun x => ρ (f x) (g x)) ?_
    have a := hr.comp_l Z t hf
    exact Fin.cases ⟨_, hl.comp_l Z t hf, fun _ => rfl⟩
      (Fin.cases ⟨_, hl.comp_l Z t a, fun _ => rfl⟩ (Fin.cases ⟨_, hr.comp_l Z t a, fun _ => rfl⟩
        (Fin.cases ⟨_, hg, fun _ => rfl⟩ (fun i => i.elim0)))))
  obtain_dep ⟨E, ce, sub, add⟩ := h.adjoin_l Z t rel
  refine ⟨E, ce, sub, ?_⟩
  intro x y z w xd yd zd wd spec
  obtain_dep ⟨a, al, rfl⟩ := h.onto x xd
  obtain_dep ⟨b, bl, rfl⟩ := h.onto y yd
  obtain_dep ⟨c, cl, rfl⟩ := h.onto z zd
  obtain_dep ⟨p, bc⟩ := I.total b c
  obtain_dep ⟨q, aq⟩ := I.total a p
  have ql := t.pair_l Z al (t.pair_l Z bl cl bc) aq
  refine add q ql w wd fun i il => (spec _ (h.into_l Z il)).trans ?_
  obtain ⟨qa, qp⟩ := pair q a p aq
  obtain ⟨pb, pc⟩ := pair p b c bc
  rw [read]
  change _ ↔ F (h.π (l q)) (h.π (l (r q))) (h.π (r (r q))) (h.π i)
  rw [qa, qp, pb, pc]

/-- 对已编码集中的一个元素，加入它的测度截面。 -/
theoremₛ cut_l {A x y} (bound : ∀ z, M.mem z A → M.MemberSubset z κ)
    (cut : Ra_cut_d A X U) (xd : M.mem x D) (xy : Ra_cut_d A x y) :
    ∃ E, Dj_coded_d k ω L δ j H E ∧ M.MemberSubset D E ∧ M.mem y E := by
  obtain ⟨h⟩ := cd.chart_l Z
  obtain_dep ⟨a, al, rfl⟩ := h.onto x xd
  have p := (h.member.post_l Z t (t.const_l Z al)).and_l Z t (h.trace_l Z t bound cut)
  exact h.insert_l Z t (fun z zy => h.tr _ xd _ (xy.1 z zy).1)
    (p.congr_l Z fun _ _ _ _ => (ra_cut_iff_l.mp xy _).symm)

/-- 先添入参数本身，才能在下一次微后继中把它与旧成员一并作为输入。 -/
theoremₛ successor_l {x y} (xd) (sy : M.SuccessorOf y x) :
    ∃ E, Dj_coded_d k ω L δ j H E ∧ M.MemberSubset D E ∧ M.mem y E := by
  obtain ⟨h⟩ := cd.chart_l Z
  obtain_dep ⟨a, al, rfl⟩ := h.onto x xd
  have v := t.const_l Z al
  have p := (h.member.post_l Z t v).or_l Z t ((h.equal_l Z t).post_l Z t v)
  have read z : M.mem z y ↔ M.mem z (h.π a) ∨ z = h.π a :=
    (sy z).trans (or_congr_right ⟨Z.1.eq_of_same_members _ _, fun e => e ▸ fun _ => Iff.rfl⟩)
  exact h.insert_l Z t (fun z zy => ((read z).mp zy).elim (h.tr _ xd z) (fun e => e.symm ▸ xd))
    (p.congr_l Z fun _ _ _ _ => (read _).symm)

end Dj_coded_d

end YesMetaZFC.SetTheory.InnerModel

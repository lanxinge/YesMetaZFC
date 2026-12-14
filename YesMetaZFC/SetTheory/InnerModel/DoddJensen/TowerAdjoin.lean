import YesMetaZFC.SetTheory.InnerModel.DoddJensen.TowerFibres

/-! # 同时加入可搬运关系的全部截面
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ L U δ V j X Y H : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "Good" => Dj_rel_d k ω L δ j H
local_alias "Var" => Dj_expr_d k ω L δ j H
variable {f g : M.Domain → M.Domain} {P Q : M.Domain → M.Domain → Prop}
  (t : Dj_tower_d k ω κ L U δ V j X Y H)
variable {D : M.Domain} (h : Dj_chart_m k ω L δ j H D)

namespace Dj_chart_m
include t h

/-- 以 κ 和一个小于 κ 的指标区分旧行与新行。并不要求新增集合互异。 -/
theoremₛ adjoin_l (p : Good P) :
    ∃ E, Dj_coded_d k ω L δ j H E ∧ M.MemberSubset D E ∧
      ∀ a, M.mem a L → ∀ x, M.MemberSubset x D → (∀ b, M.mem b L → (M.mem (h.π b) x ↔ P a b)) → M.mem x E := by
  obtain_dep ⟨i, ik⟩ := t.limit.2.1
  have kl := t.index_l Z
  have il := t.trans_l Z _ kl _ ik
  have ne : i ≠ κ := fun e => KP.mem_irrefl_d k κ (e ▸ ik)
  have tag {a b x y : M.Domain} (pair : KPair_d M x a b) : (∃ z, KPair_d M x y z) ↔ a = y :=
    ⟨fun ⟨_, h⟩ => (kpair_injective_l M pair h).1, fun eq => ⟨b, eq ▸ pair⟩⟩
  have row {a b x : M.Domain} (pair : KPair_d M x a b) (bl : M.mem b L) (f : M.Domain → Prop) :
      (∃ z, M.mem z L ∧ (∃ v, KPair_d M x v z) ∧ f z) ↔ f b :=
    ⟨fun ⟨_, _, ⟨_, q⟩, h⟩ => (kpair_injective_l M q pair).2 ▸ h, fun h => ⟨b, bl, ⟨a, pair⟩, h⟩⟩
  have old := ((t.left_l Z).post_l Z t (t.const_l Z kl)).and_l Z t
    ((t.right_l Z).comp_l Z t (h.member.flip_l Z t))
  have fresh := ((t.left_l Z).post_l Z t (t.const_l Z il)).and_l Z t ((t.right_l Z).comp_l Z t p)
  obtain_dep ⟨E, ce, sub, add⟩ := h.enlarge_l Z t (old.or_l Z t fresh) (by
    intro a al
    obtain_dep ⟨r, ra⟩ := I.total κ a
    refine ⟨r, t.pair_l Z kl al ra, fun b _ => ?_⟩
    exact or_iff_left (fun g => ne ((tag ra).mp g.1).symm) |>.trans
      ((and_iff_right ((tag ra).mpr rfl)).trans (row ra al (fun z => M.mem (h.π b) (h.π z)))))
  refine ⟨E, ce, sub, ?_⟩
  intro a al x xd test
  obtain_dep ⟨r, ra⟩ := I.total i a
  apply add r (t.pair_l Z il al ra) x
  intro y
  constructor
  · intro yx
    obtain_dep ⟨b, bl, rfl⟩ := h.onto y (xd _ yx)
    exact ⟨b, bl, rfl, .inr ⟨(tag ra).mpr rfl, (row ra al (fun z => P z b)).mpr ((test b bl).mp yx)⟩⟩
  · rintro ⟨b, bl, rfl, left | right⟩
    · exact (ne ((tag ra).mp left.1)).elim
    · exact (test b bl).mpr ((row ra al (fun z => P z b)).mp right.2)

/-- 一个已知子集的成员表可搬运时，可把这个子集本身当作下一层的参数。 -/
theoremₛ insert_l {x} (xd : M.MemberSubset x D) (p : Good (fun y _ => M.mem (h.π y) x)) :
    ∃ E, Dj_coded_d k ω L δ j H E ∧ M.MemberSubset D E ∧ M.mem x E := by
  obtain_dep ⟨E, ce, sub, add⟩ := h.adjoin_l Z t (p.flip_l Z t)
  exact ⟨E, ce, sub, add κ (t.index_l Z) x xd (fun _ _ => Iff.rfl)⟩

end Dj_chart_m

include t in
theoremₛ Dj_coded_d.self_l {D} (cd : Dj_coded_d k ω L δ j H D) :
    ∃ E, Dj_coded_d k ω L δ j H E ∧ M.mem D E := by
  obtain ⟨h⟩ := cd.chart_l Z
  obtain_dep ⟨E, ce, _, de⟩ := h.insert_l Z t (x := D) (fun _ a => a)
    ((t.truth_l Z).congr_l Z fun _ xl _ _ => iff_of_true trivial (h.into_l Z xl))
  exact ⟨E, ce, de⟩

end YesMetaZFC.SetTheory.InnerModel

import YesMetaZFC.SetTheory.InnerModel.DoddJensen.TowerCoding

/-! # 传递集编码的外延性与按行扩张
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

include h

/-- 对旧集的任意两个子集，比较所有旧标签已经足够。 -/
theoremₛ ext_l {x y} (xd : M.MemberSubset x D) (yd : M.MemberSubset y D) :
    x = y ↔ ∀ z, M.mem z L → (M.mem (h.π z) x ↔ M.mem (h.π z) y) := by
  refine ⟨fun e => e ▸ fun _ _ => Iff.rfl, fun eq => Z.1.eq_of_same_members x y ?_⟩
  intro u
  by_cases ud : M.mem u D
  · obtain_dep ⟨a, al, rfl⟩ := h.onto u ud
    exact eq a al
  exact iff_of_false (fun ux => ud (xd u ux)) (fun uy => ud (yd u uy))

include t in
theoremₛ equal_l : Good (fun x y => h.π x = h.π y) := by
  have r := h.member.flip_l Z t
  exact (r.same_l Z t r).congr_l Z fun _ xl _ yl =>
    (h.ext_l Z (h.tr _ (h.into_l Z xl)) (h.tr _ (h.into_l Z yl))).symm

/-- 第 a 行给出的集合是带有该行标记的旧标签的像。 -/
private theoremₛ fibre_l (p : Good P) :
    ∃ E e, ∃ π : M.Domain → M.Domain, Fn0_d L E e ∧ (∀ a, M.mem a L → Rd_entry_d a (π a) e) ∧
      (∀ x, M.mem x E → ∃ a, M.mem a L ∧ π a = x) ∧
      ∀ a, M.mem a L → ∀ x, M.mem x (π a) ↔ ∃ b, M.mem b L ∧ h.π b = x ∧ P a b := by
  obtain_dep ⟨R, _, rel⟩ := p
  let φ : BinarySchema 3 := ⟨closedₛ Formula.existsMem (.bound 2)
    (.conj (rd_entry0_m .newest (.bound 1) (.bound 4)) (rd_entry0_m (.bound 2) .newest (.bound 5)))⟩
  let ρ : Env M 3 := ⟨Fin.cases L (Fin.cases h.e (fun _ => R)), fun _ => L⟩
  have read a x : φ.denote ρ a x ↔ ∃ b, M.mem b L ∧ Rd_entry_d b x h.e ∧ Rd_entry_d a b R := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨_, _, e, fn, val⟩ := ZF.fiber_function_l I Z φ ρ L D
  obtainₛ E, ran := ⟪ranₛ(e)⟫
  have fe := (fn0_of_function_l k fn).retarget_l (C := E) fun a x ax => (ran x).mpr ⟨a, ax⟩
  obtain_dep ⟨π, hp⟩ := dj_eval_l fe
  refine ⟨E, e, π, fe, hp, ?_, ?_⟩
  · intro x xe
    obtain_dep ⟨a, ax⟩ := (ran x).mp xe
    have al := fn.input_mem_of_pairMember ax
    exact ⟨a, al, fn.1.2 a _ _ (hp a al) ax⟩
  intro a al x
  refine (((val a _).mp (hp a al)).2 x).trans ⟨?_, ?_⟩
  · intro hx
    obtain_dep ⟨b, bl, bx, ab⟩ := (read a x).mp hx.2
    exact ⟨b, bl, h.eq_l Z bx, (rel a al b bl).mp ab⟩
  · rintro ⟨b, bl, rfl, ab⟩
    exact ⟨h.into_l Z bl, (read a _).mpr ⟨b, bl, h.val b bl, (rel a al b bl).mpr ab⟩⟩

include t

/-- 若各旧元素的成员行仍在表中，则新像传递。先按旧集的外延性识别新旧标签，
再由旧标签枚举每个新元素中的全部成员。 -/
theoremₛ enlarge_l (p)
    (old : ∀ a, M.mem a L → ∃ r, M.mem r L ∧ ∀ b, M.mem b L → (P r b ↔ M.mem (h.π b) (h.π a))) :
    ∃ E, Dj_coded_d k ω L δ j H E ∧ M.MemberSubset D E ∧
      ∀ a, M.mem a L → ∀ x, (∀ y, M.mem y x ↔ ∃ b, M.mem b L ∧ h.π b = y ∧ P a b) → M.mem x E := by
  obtain_dep ⟨E, e, π, fn, val, onto, row⟩ := h.fibre_l Z p
  have insert a (al : M.mem a L) x (hx : ∀ y, M.mem y x ↔ ∃ b, M.mem b L ∧ h.π b = y ∧ P a b) : M.mem x E := by
    have eq := Z.1.eq_of_same_members (π a) x fun y => (row a al y).trans (hx y).symm
    exact eq ▸ (fn.bound_l (val a al)).2
  have sub : M.MemberSubset D E := by
    intro x xd
    obtain_dep ⟨a, al, rfl⟩ := h.onto x xd
    obtain_dep ⟨r, rl, test⟩ := old a al
    refine insert r rl _ fun y => ⟨fun yx => ?_, ?_⟩
    · obtain_dep ⟨b, bl, rfl⟩ := h.onto y (h.tr _ xd _ yx)
      exact ⟨b, bl, rfl, (test b bl).mpr yx⟩
    · rintro ⟨b, bl, rfl, rb⟩
      exact (test b bl).mp rb
  have part a (al : M.mem a L) : M.MemberSubset (π a) D := by
    intro y ya
    obtain_dep ⟨b, bl, rfl, _⟩ := (row a al y).mp ya
    exact h.into_l Z bl
  have tr : M.TransitiveSet E := by
    intro x xe
    obtain_dep ⟨a, al, rfl⟩ := onto x xe
    exact fun y ya => sub _ (part a al y ya)
  have test : Good (fun a b => M.mem (h.π b) (π a)) :=
    (p.comp_l Z t (h.equal_l Z t)).congr_l Z fun a al b _ => (exists_congr fun _ =>
      and_congr_right fun _ => and_comm).trans (row a al (h.π b)).symm
  have cross : Good (fun a b => π a = h.π b) :=
    (test.same_l Z t (h.member.flip_l Z t)).congr_l Z fun a al _ bl =>
      (h.ext_l Z (part a al) (h.tr _ (h.into_l Z bl))).symm
  have mem : Good (fun a b => M.mem (π a) (π b)) := by
    refine (cross.comp_l Z t (p.flip_l Z t)).congr_l Z ?_
    intro a _ b bl
    exact (exists_congr fun _ => and_congr_right fun _ => and_congr eq_comm Iff.rfl).trans (row b bl _).symm
  have orig : Good (fun a b => π a = b) := by
    refine (cross.comp_l Z t h.old).congr_l Z ?_
    intro a _ b bl
    refine ⟨fun ⟨_, _, u, v⟩ => u.trans v, fun eq => ?_⟩
    obtain_dep ⟨z, zl, zb⟩ := h.onto b (h.sub b bl)
    exact ⟨z, zl, eq.trans zb.symm, zb⟩
  have out : Dj_chart_m k ω L δ j H E :=
    ⟨tr, fun z zl => sub _ (h.sub z zl), e, fn, π, val, onto, mem, orig⟩
  exact ⟨E, out.coded_l Z, sub, insert⟩

end Dj_chart_m

end YesMetaZFC.SetTheory.InnerModel

import YesMetaZFC.SetTheory.InnerModel.RankModel
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreMinimum
import YesMetaZFC.SetTheory.InnerModel.Relative.TransitiveRecognition
import YesMetaZFC.SetTheory.InnerModel.Relative.WellOrderedSeed
import YesMetaZFC.SetTheory.InnerModel.Jensen.ZF.Choice
import YesMetaZFC.SetTheory.Card.Finite

/-! # 单测度层生成的相对构造类满足 ZFC

在相对类自身的 ZF 中，鼠模型的规范 Jensen 良序给载体一个序数编号。
测度迹包含于载体，三元组的传递闭包只多出有限个集合，因此整个种子也可良序。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Model.Forcing.Internal Relative
universe u
variable {M : Structure.{u}}

private theorem dj_finite_cover_l (Z : M.Models ZF) {X μ : M.Domain} (oμ : M.IsOrdinal μ)
    (size : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) X μ) (xs : List M.Domain) :
    ∃ Y ν, M.IsOrdinal ν ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) Y ν ∧
      ∀ x, M.mem x Y ↔ M.mem x X ∨ x ∈ xs := by
  let k := ZF.modelsKP Z
  induction xs with
  | nil => exact ⟨X, μ, oμ, size, fun _ => (or_iff_left List.not_mem_nil).symm⟩
  | cons a xs ih =>
    obtain_dep ⟨Y, ν, oν, small, read⟩ := ih
    obtain_dep ⟨T, ins⟩ := KP.exists_insert k Y a
    obtain_dep ⟨β, ob, suc⟩ := KP.ordinal_successor_l k oν
    refine ⟨T, β, ob, ZF.insert_bound_l (kp_pair_l k) Z suc small ins, fun x => ?_⟩
    rw [ins, read, List.mem_cons]
    exact ⟨fun h => h.elim (Or.imp_right Or.inr) (fun eq => .inr (.inl eq)),
      fun h => h.elim (fun h => .inl (.inl h)) (fun h => h.elim Or.inr (fun h => .inl (.inr h)))⟩

private theorem dj_stage_seed_bound_l (Z : M.Models ZF) {s T D X U : M.Domain}
    (stage : Dj_stage_d D X U) (uX : M.MemberSubset U X)
    (code : Rd_triple_d s D X U) (tc : Tc_d s T) :
    ∃ μ f, M.IsOrdinal μ ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f T μ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨p, ⟨a, b, ha, hb, hp⟩, ⟨c, d, hc, hd, hs⟩⟩ := code
  obtain_dep ⟨β, ob, level⟩ := stage.level
  have trX := ja_value_trans_l (ZF.models_kpi_l Z) level
  obtain_dep ⟨α, R, oa, rep⟩ := ja_order_rep_l Z ob level
  have order := (ra_order_coherence_l (ZF.models_kpi_l Z) oa rep).2.1
  obtain_dep ⟨ν, type, _⟩ := ZF.wellOrderType_existsUnique Z I order
  have oν := type.isOrdinal Z I order
  obtain_dep ⟨j, hj⟩ := type.equinumerous Z I order
  have small : M.CardinalLessOrEqual I X ν := ⟨j, hj.1⟩
  obtain_dep ⟨Y, μ, oμ, bound, read⟩ := dj_finite_cover_l Z oν small [X, U, a, b, p, c, d, s]
  have take {y} (hy : M.mem y X) := (read y).mpr (.inl hy)
  have extra {y} (hy : y ∈ [X, U, a, b, p, c, d, s]) := (read y).mpr (.inr hy)
  have trY : M.TransitiveSet Y := by
    intro y hy z hz
    rcases (read y).mp hy with yX | hy
    · exact take (trX y yX z hz)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact take hz
      · exact take (uX z hz)
      · exact ((ha z).mp hz).symm ▸ extra (by simp)
      · exact ((hb z).mp hz).elim (fun eq => eq.symm ▸ extra (by simp)) (fun eq => eq.symm ▸ extra (by simp))
      · exact ((hp z).mp hz).elim (fun eq => eq.symm ▸ extra (by simp)) (fun eq => eq.symm ▸ extra (by simp))
      · exact ((hc z).mp hz).symm ▸ take stage.index
      · exact ((hd z).mp hz).elim (fun eq => eq.symm ▸ take stage.index) (fun eq => eq.symm ▸ extra (by simp))
      · exact ((hs z).mp hz).elim (fun eq => eq.symm ▸ extra (by simp)) (fun eq => eq.symm ▸ extra (by simp))
  obtain_dep ⟨i, inj⟩ := ZF.exists_inclusionInjection Z I (tc.2.2 Y trY (extra (by simp)))
  obtain_dep ⟨f, fn⟩ := bound
  obtain_dep ⟨g, hg⟩ := ZF.exists_compositionInjection Z I inj fn
  exact ⟨μ, g, oμ, hg⟩

/-- 只用测度是载体上的实际迹，不要求可迭代性或生成条件。 -/
theorem Dj_stage_d.la_zfc_l (Z : M.Models ZF) {s T D X U : M.Domain}
    (stage : Dj_stage_d D X U) (sub : M.MemberSubset U X) (code : Rd_triple_d s D X U) (tc : Tc_d s T) :
    (la_model_l T (ZF.models_kpi_l Z)).Models ZFC := by
  let K := ZF.models_kpi_l Z
  let N := la_model_l T K
  let W := la_model_zf_l T Z tc.1
  let L := ZF.models_kpi_l W
  let l := ZF.modelsKP W
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have full := la_full_l T K tc.1
  let t : N.Domain := ⟨T, la_seed_l T K⟩
  let s₀ : N.Domain := ⟨s, la_transitive_l T K tc.1 t.property tc.2.1⟩
  obtain_dep ⟨P, hp, hs⟩ := code
  obtain_dep ⟨d, p, hs₀, rfl, rfl⟩ := image_kpair_pull_l l (ZF.modelsKP Z).1 e ei full
    (show KPair_d M (e s₀) D P from hs)
  obtain_dep ⟨x, u, hp₀, rfl, rfl⟩ := image_kpair_pull_l l (ZF.modelsKP Z).1 e ei full hp
  have st₀ : Dj_stage_d d x u := (la_inner_l Z tc.1).dj_stage_l L K stage
  have sub₀ : N.MemberSubset u x := fun y hy => sub (e y) hy
  obtain_dep ⟨B, hB⟩ := ZF.tc_exists_l (kp_pair_l l) W s₀
  have bt : B = t := ei (tc_unique_l Z.1 (hB.image_l L K e ei full) tc)
  obtain_dep ⟨μ, f, oμ, inj⟩ := dj_stage_seed_bound_l W st₀ sub₀ ⟨p, hp₀, hs₀⟩ hB
  have ac := la_wellordered_seed_choice_l W (S := t) (bt ▸ hB.1) oμ (bt ▸ inj) (la_model_all_l Z tc.1)
  exact ⟨W.1, fun _ ax => by cases ax with | zf h => exact W.2 _ h | choice => exact ac⟩

/-- 选择集可在包含原集合族的一个相对模型中直接构造。 -/
theorem dj_choice_set_l (Z : M.Models ZF) {ω A : M.Domain}
    (hA : Dj_constructible_d (ZF.modelsKP Z) ω A)
    (hn : ∀ a, M.mem a A → ∃ x, M.mem x a)
    (hd : ∀ a, M.mem a A → ∀ b, M.mem b A → a ≠ b → ¬ ∃ x, M.mem x a ∧ M.mem x b) :
    ∃ C, Dj_constructible_d (ZF.modelsKP Z) ω C ∧ ∀ a, M.mem a A → ∃ x,
      (M.mem x C ∧ M.mem x a) ∧ ∀ y, (M.mem y C ∧ M.mem y a) → y = x := by
  let K := ZF.models_kpi_l Z
  have select {N : Structure.{u}} (W : N.Models ZFC) (e : N.Domain → M.Domain) (ei : Function.Injective e)
      (full : ∀ b y, M.mem y (e b) ↔ ∃ x, N.mem x b ∧ e x = y)
      (a : N.Domain) (eq : e a = A) (keep : ∀ c, Dj_constructible_d (ZF.modelsKP Z) ω (e c)) :
      ∃ C, Dj_constructible_d (ZF.modelsKP Z) ω C ∧ ∀ b, M.mem b A → ∃ x,
        (M.mem x C ∧ M.mem x b) ∧ ∀ y, (M.mem y C ∧ M.mem y b) → y = x := by
    have mem {x y : N.Domain} := image_member_l e ei full (a := x) (b := y)
    obtain_dep ⟨c, choose⟩ := ZFC.choice_set_l W a (fun b hb => by
      obtain_dep ⟨y, hy⟩ := hn (e b) (eq ▸ mem.mpr hb)
      exact ((full b y).mp hy).imp fun _ h => h.1) (by
      intro b hb d hd₀ ne ⟨x, xb, xd⟩
      exact hd (e b) (eq ▸ mem.mpr hb) (e d) (eq ▸ mem.mpr hd₀) (fun h => ne (ei h)) ⟨e x, mem.mpr xb, mem.mpr xd⟩)
    refine ⟨e c, keep c, fun b hb => ?_⟩
    obtain_dep ⟨b₀, hb₀, rfl⟩ := (full a b).mp (eq.symm ▸ hb)
    obtain_dep ⟨x, ⟨xc, xb⟩, unique⟩ := choose b₀ hb₀
    refine ⟨e x, ⟨mem.mpr xc, mem.mpr xb⟩, ?_⟩
    rintro y ⟨yc, yb⟩
    obtain_dep ⟨y₀, hy₀, rfl⟩ := (full b₀ y).mp yb
    exact congrArg e (unique y₀ ⟨mem.mp yc, hy₀⟩)
  rcases hA with hL | ⟨s, m, T, tc, hT⟩
  · let a : (l_model_l K).Domain := ⟨A, hL⟩
    exact select (l_model_zfc_l Z) Subtype.val (fun _ _ eq => Subtype.ext eq)
      (fun b y => ⟨fun h => ⟨⟨y, l_transitive_l K b.property h⟩, h, rfl⟩, fun ⟨_, h, eq⟩ => eq ▸ h⟩)
      a rfl (fun c => .inl c.property)
  · let a : (la_model_l T K).Domain := ⟨A, hT⟩
    obtain_dep ⟨D, X, U, code, mouse⟩ := m
    have base := (dj_stage0_iff_l.mp mouse.1).la_zfc_l Z mouse.2.2.1 code tc
    exact select base Subtype.val (fun _ _ eq => Subtype.ext eq)
      (la_full_l T K tc.1) a rfl (fun c => .inr ⟨s, ⟨D, X, U, code, mouse⟩, T, tc, c.property⟩)

def dj_model_l (Z : M.Models ZF) (ω : M.Domain) : Structure.{u} :=
  rc_model_l Z (Dj_constructible_d (ZF.modelsKP Z) ω) (fun _ => dj_constructible_ordinal_l Z)

/-- 候选并类的实际隶属结构满足原选择公理。 -/
theorem dj_model_choice_l (Z : M.Models ZF) (ω : M.Domain) :
    (dj_model_l Z ω).SatisfiesSentence Axioms.choice :=
  rc_model_choice_l (Z := Z) (P := Dj_constructible_d (ZF.modelsKP Z) ω)
    (ord := fun _ => dj_constructible_ordinal_l Z)
    (fun hx => hx.transitive_l Z) (fun _ => dj_choice_set_l Z)

end YesMetaZFC.SetTheory.InnerModel

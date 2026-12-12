import YesMetaZFC.SetTheory.InnerModel.RankModel

/-! # 集合谓词生成的 Jensen 并类满足 ZFC

秩切片、传递性和基本运算闭性给出全部 ZF 公理。
选择函数直接从容纳原集合族的层中取出。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF) (F : M.Domain)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "N" => ja_model_l Z F

theorem ja_full_l (a : N.Domain) (y : M.Domain) :
    M.mem y a.val ↔ ∃ b : N.Domain, N.mem b a ∧ b.val = y :=
  ⟨fun h => ⟨⟨y, a.property.transitive_l Z h⟩, h, rfl⟩, fun ⟨_, h, eq⟩ => eq ▸ h⟩

theorem ja_model_zf_l : N.Models ZF := by
  obtain_dep ⟨_, rc⟩ := ja_rank_class_l Z F
  apply Rc_def_d.zf_l (P := Ja_member_d F) (ord := fun _ => ja_member_ordinal_l Z F) rc
  intro g a b c ha hb hc y val
  obtain_dep ⟨α, X, oa, lev, all⟩ := ja_member_finite_l Z (F := F) (n := 3)
    (Fin.cases a (Fin.cases b (fun _ => c))) (Fin.cases ha (Fin.cases hb (fun _ => hc)))
  exact ⟨α, X, oa, lev, (ja_value_closed_l K oa lev).1 g a b c (all 0) (all 1) (all 2) y val⟩

include Z in
/-- 选择集包含在原集合族的并中，因而也能用于只保留低秩对象的类。 -/
theorem ja_choice_set_l {a T A : M.Domain} (oa : M.IsOrdinal a) (lev : Ja_value_d F a T)
    (at' : M.mem A T) (hn : ∀ b, M.mem b A → ∃ x, M.mem x b)
    (hd : ∀ b, M.mem b A → ∀ c, M.mem c A → b ≠ c → ¬ ∃ x, M.mem x b ∧ M.mem x c) :
    ∃ C, M.mem C T ∧ (∀ x, M.mem x C → ∃ b, M.mem b A ∧ M.mem x b) ∧
      ∀ b, M.mem b A → ∃ x, (M.mem x C ∧ M.mem x b) ∧ ∀ y, (M.mem y C ∧ M.mem y b) → y = x := by
  have cl := (ja_value_closed_l K oa lev).1
  obtain_dep ⟨E, et, un⟩ := cl.exists_l k .union at' at' at'
  let φ : Delta0BinarySchema 0 := {code := closedₛ .mem (.bound 1) .newest, delta0 := deltaₛ .mem ..}
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => F⟩
  obtain_dep ⟨g, gt, fn, read⟩ := ja_uniform_l Z oa lev at' et φ ρ (fun i => i.elim0) (by
    intro b hb
    obtain_dep ⟨x, hx⟩ := hn b hb
    exact ⟨x, (un x).mpr ⟨b, hb, hx⟩, hx⟩)
  obtain_dep ⟨C, ct, ran⟩ := cl.exists_l k .range gt gt gt
  refine ⟨C, ct, ?_, fun b hb => ?_⟩
  · intro x hx
    obtain_dep ⟨b, bx⟩ := (ran x).mp hx
    exact (un x).mp (fn.bound_l bx).2
  · obtain_dep ⟨x, _, bx⟩ := fn.2.1 b hb
    refine ⟨x, ⟨(ran x).mpr ⟨b, bx⟩, read b x bx⟩, fun y hy => ?_⟩
    obtain_dep ⟨u, uy⟩ := (ran y).mp hy.1
    have eq : u = b := Classical.byContradiction fun ne =>
      hd u (fn.bound_l uy).1 b hb ne ⟨y, read u y uy, hy.2⟩
    exact (fn0_function_l k fn).1.2 b y x (eq ▸ uy) bx

theorem ja_model_zfc_l : N.Models ZFC := by
  have base := ja_model_zf_l Z F
  refine ⟨base.1, fun s hs => ?_⟩
  cases hs with
  | zf h => exact base.2 _ h
  | choice =>
    apply rc_model_choice_l (Z := Z) (P := Ja_member_d F) (ord := fun _ => ja_member_ordinal_l Z F)
      (fun hx => hx.transitive_l Z)
    rintro A ⟨a, T, oa, lev, at'⟩ hn hd
    obtain_dep ⟨C, ct, _, pick⟩ := ja_choice_set_l Z F oa lev at' hn hd
    exact ⟨C, ⟨a, T, oa, lev, ct⟩, pick⟩

end YesMetaZFC.SetTheory.InnerModel
